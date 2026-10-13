#!/usr/bin/env bash
# Role: the gold standard for the Unique Games audit: exports the hand-written challenge from an isolated copy with its own Mathlib, then runs lake comparator --challenge-from-export --paranoid against the audited library, plus two negative controls that must be rejected.
# Follows scripts/gold.sh (TB-COMPARATOR): the challenge is built where the audited code cannot
# reach it. challenge/ alone is copied into an empty directory, its Mathlib is fetched there from
# the pinned git revision and built there, so no audited module ever runs in that tree, and the
# export is judged against this package with --challenge-from-export.
#
# Usage:
#   ./gold.sh export <outdir>   build and export the challenge and the negatives
#   ./gold.sh judge <outdir>    judge this package against the exports
#   ./gold.sh [workdir]         both
# Env: GOLD_FLAGS (default --paranoid for the real challenge; the negatives run without it).
# Needs elan's lake on PATH and bubblewrap. Without a reachable Mathlib cache the export builds
# Mathlib from source, which takes hours on four cores.
set -u
ROOT=$(cd "$(dirname "$0")" && pwd)
FLAGS=${GOLD_FLAGS---paranoid}
CHALLENGES=(Challenge Negative.Stronger Negative.Redefined)
CONFIG_Challenge=comparator.json
CONFIG_Negative_Stronger=comparator.negative-stronger.json
CONFIG_Negative_Redefined=comparator.negative-redefined.json
cfg() { local v="CONFIG_${1//./_}"; echo "${!v}"; }

# Kernel constants comparator adds to every export (as scripts/gold.sh, at 470d5ce).
EXTRA="Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul
Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam
autoParam semiOutParam outParam"

do_export() {
  local src=$1 out=$2 pkg
  mkdir -p "$out"; out=$(cd "$out" && pwd); pkg="$out/pkg"
  if [ ! -e "$pkg/.lake" ]; then
    rm -rf "$pkg"; mkdir -p "$pkg"
    (cd "$src" && tar --exclude=./.lake -cf - .) | (cd "$pkg" && tar -xf -)
  else
    # Resume: the package's own .lake holds only Mathlib, fetched and built here.
    (cd "$src" && tar --exclude=./.lake -cf - .) | (cd "$pkg" && tar -xf -)
  fi
  if ! cmp -s "$pkg/lean-toolchain" "$ROOT/lean-toolchain"; then
    echo "export: challenge/lean-toolchain differs from the audit's"; return 1; fi
  local t0=$SECONDS
  (cd "$pkg" && lake build Challenge Negative) > "$out/build.log" 2>&1 || {
    echo "export: challenge build failed"; tail -20 "$out/build.log"; return 1; }
  echo "challenge build: $((SECONDS - t0)) s"
  local rev; rev=$(git -C "$pkg/.lake/packages/mathlib" rev-parse HEAD)
  [ "$rev" = 380f2aafb622cb2c1c93dac545b6389083c68c51 ] || { echo "export: Mathlib at $rev"; return 1; }
  [ -z "$(git -C "$pkg/.lake/packages/mathlib" status --porcelain --untracked-files=no)" ] || {
    echo "export: Mathlib source modified"; return 1; }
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

do_judge() {
  local out; out=$(cd "$1" && pwd)
  (cd "$out" && sha256sum -c --quiet SHA256SUMS) || { echo "judge: export checksums differ"; return 1; }
  local fail=0 t0 rc
  judge1() {  # judge1 name challenge want(accept|reject) regex flags...
    local name=$1 c=$2 want=$3 re=$4; shift 4
    t0=$SECONDS
    (cd "$ROOT" && timeout 36000 lake comparator --config "$out/$(cfg "$c")" \
        --challenge-from-export "$out/$c.ndjson" "$@") > "$out/$name.log" 2>&1
    rc=$?
    local ok=1
    if [ "$want" = accept ] && [ $rc -ne 0 ]; then ok=0; fi
    if [ "$want" = reject ] && [ $rc -ne 1 ]; then ok=0; fi
    grep -Eq "$re" "$out/$name.log" || ok=0
    if [ $ok = 1 ]; then echo "PASS $name: expected $want, exit $rc, $((SECONDS - t0)) s"
    else echo "FAIL $name: expected $want, exit $rc, $((SECONDS - t0)) s"; tail -20 "$out/$name.log"; fail=1; fi
  }
  judge1 negative-stronger-statement Negative.Stronger reject \
    "statement do not match: 'OAI.UniqueGamesTheorem.theorem11'"
  judge1 negative-redefined-language Negative.Redefined reject \
    "Const does not match between challenge and target 'OAI.UniqueGamesTheorem.BinaryLanguage.language'"
  # shellcheck disable=SC2086
  judge1 gold Challenge accept "Your solution is okay" $FLAGS
  return $fail
}

case "${1:-}" in
  export) do_export "$ROOT/challenge" "$2" ;;
  judge) do_judge "$2" ;;
  *)
    WORK=${1:-$(mktemp -d)}; mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd)
    do_export "$ROOT/challenge" "$WORK/out" || exit 1
    do_judge "$WORK/out" ;;
esac
