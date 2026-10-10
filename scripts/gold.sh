#!/usr/bin/env bash
# Role: the gold standard on this repository's own theorems: exports the challenges from an isolated copy, then runs lake comparator --challenge-from-export --paranoid against the closed library.
# Gold standard on this repository's own theorems (TRUSTED-BASE.md, TB-PIPELINE, TB-COMPARATOR).
#
# The challenge is built where the solution cannot reach it: challenges/ alone is copied into an
# empty directory, built there with its own .lake, and exported with leanexport. lake comparator
# then judges the real project against that export (--challenge-from-export), so the project's
# lakefile, sources and .lake never choose the statement (audit B1, B2). Configs are read from the
# clean copy too. Two negative controls, challenges stronger than what is proved, must be rejected
# through the same path.
#
# Usage:
#   scripts/gold.sh [workdir]          export, then judge (local; challenges from git HEAD)
#   scripts/gold.sh export <outdir>    build and export the challenges from ./challenges (CI job
#                                      "challenge", whose checkout holds only challenges/)
#   scripts/gold.sh judge <outdir>     judge the project in the current directory against the
#                                      exports in <outdir> (CI job "gold"; nothing is built
#                                      outside the sandbox first)
# Env: GOLD_REV=<rev> (local mode; default HEAD; WORKTREE copies the working tree's challenges/),
#      GOLD_FLAGS (default --paranoid, for the real challenge; the negatives run without it).
# Needs elan's lake on PATH and bubblewrap.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FLAGS=${GOLD_FLAGS---paranoid}
CHALLENGES=(Challenges Negative.Complete Negative.Redefined)
CONFIG_Challenges=comparator.json
CONFIG_Negative_Complete=comparator.negative-complete.json
CONFIG_Negative_Redefined=comparator.negative-redefined.json
cfg() { local v="CONFIG_${1//./_}"; echo "${!v}"; }

# Kernel constants comparator adds to every export (Lake/CLI/Check.lean, builtinTargets and
# primitiveTargets, at 470d5ce). Exporting them from the challenge binds them to core's.
EXTRA="Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul
Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam
autoParam semiOutParam outParam"

# export <challenge-source-dir> <outdir>
do_export() {
  local src=$1 out=$2 pkg
  mkdir -p "$out"; out=$(cd "$out" && pwd); pkg="$out/pkg"
  rm -rf "$pkg"; mkdir -p "$pkg"
  # Copy the challenge package alone, without any build state.
  (cd "$src" && tar --exclude=./.lake -cf - .) | (cd "$pkg" && tar -xf -)
  if [ -e "$pkg/.lake" ]; then echo "export: .lake leaked into the challenge package"; return 1; fi
  if ! cmp -s "$pkg/lean-toolchain" "$src/../lean-toolchain"; then
    echo "export: challenges/lean-toolchain differs from the project's"; return 1; fi
  local t0=$SECONDS
  (cd "$pkg" && lake build Challenges Negative) > "$out/build.log" 2>&1 || {
    echo "export: challenge build failed"; tail -20 "$out/build.log"; return 1; }
  echo "challenge build: $((SECONDS - t0)) s"
  local c targets
  for c in "${CHALLENGES[@]}"; do
    t0=$SECONDS
    targets=$(python3 -c 'import json,sys; print(" ".join(json.load(open(sys.argv[1]))["theorem_names"]))' "$pkg/$(cfg "$c")")
    # shellcheck disable=SC2086
    (cd "$pkg" && lake env leanexport "$c" -- $targets $EXTRA) > "$out/$c.ndjson" 2> "$out/$c.export.err" || {
      echo "export: leanexport $c failed"; tail -5 "$out/$c.export.err"; return 1; }
    cp "$pkg/$(cfg "$c")" "$out/"
    echo "export $c: $((SECONDS - t0)) s, $(wc -l < "$out/$c.ndjson") lines"
  done
  (cd "$out" && sha256sum ./*.ndjson ./*.json > SHA256SUMS)
}

# judge <outdir>: run from the solution project.
do_judge() {
  local out; out=$(cd "$1" && pwd)
  (cd "$out" && sha256sum -c --quiet SHA256SUMS) || { echo "judge: export checksums differ"; return 1; }
  local fail=0 t0 rc
  judge1() {  # judge1 name challenge want(accept|reject) regex flags...
    local name=$1 c=$2 want=$3 re=$4; shift 4
    t0=$SECONDS
    (cd "$ROOT" && timeout 3600 lake comparator --config "$out/$(cfg "$c")" \
        --challenge-from-export "$out/$c.ndjson" "$@") > "$out/$name.log" 2>&1
    rc=$?
    local ok=1
    if [ "$want" = accept ] && [ $rc -ne 0 ]; then ok=0; fi
    if [ "$want" = reject ] && [ $rc -ne 1 ]; then ok=0; fi
    grep -Eq "$re" "$out/$name.log" || ok=0
    if [ $ok = 1 ]; then echo "PASS $name: expected $want, exit $rc, $((SECONDS - t0)) s"
    else echo "FAIL $name: expected $want, exit $rc, $((SECONDS - t0)) s"; tail -20 "$out/$name.log"; fail=1; fi
  }
  # shellcheck disable=SC2086
  judge1 gold Challenges accept "Your solution is okay" $FLAGS
  judge1 negative-stronger-statement Negative.Complete reject \
    "statement do not match: 'Formalization.Kernel.LevelNormalize.isEquivalentK_sound'"
  judge1 negative-redefined-definition Negative.Redefined reject \
    "Const does not match between challenge and target 'Formalization.Kernel.Level.normalizesToZero(\._f)?'"
  return $fail
}

case "${1:-}" in
  export) do_export "$ROOT/challenges" "$2" ;;
  judge) do_judge "$2" ;;
  *)
    WORK=${1:-$(mktemp -d)}; mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd)
    REV=${GOLD_REV:-HEAD}
    rm -rf "$WORK/src"; mkdir -p "$WORK/src"
    if [ "$REV" = WORKTREE ]; then
      (cd "$ROOT" && tar --exclude=challenges/.lake -cf - challenges lean-toolchain) | (cd "$WORK/src" && tar -xf -)
    else
      (cd "$ROOT" && git archive "$REV" challenges lean-toolchain) | (cd "$WORK/src" && tar -xf -)
    fi
    T0=$SECONDS
    do_export "$WORK/src/challenges" "$WORK/out" || exit 1
    T1=$SECONDS
    do_judge "$WORK/out"; rc=$?
    echo "export total $((T1 - T0)) s, judge total $((SECONDS - T1)) s"
    exit $rc ;;
esac
