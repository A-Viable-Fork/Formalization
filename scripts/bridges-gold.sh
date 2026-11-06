#!/usr/bin/env bash
# Role: the gold standard on the Bridges library: exports the challenges of Bridges/challenges from an
#   isolated copy, then runs lake comparator --challenge-from-export --paranoid against Bridges, with
#   two negative controls that must be rejected.
# Contract: scripts/bridges-gold.sh [workdir]. Needs elan's lake on PATH, bubblewrap, and Mathlib's
#   packages in Bridges/.lake/packages (cd Bridges && lake exe cache get). Exit 0 only when the gold
#   challenge is accepted and both negatives are rejected for the expected reason.
# Invariant: the challenge is built from a copy of Bridges/challenges alone (git HEAD, or the working
#   tree with GOLD_REV=WORKTREE), so the solution's sources and build never choose a statement. The one
#   thing the two sides share is Mathlib's packages at the common pin: the challenge build reads them
#   through a symlink, so their oleans are trusted on both sides alike. That is the olean-provenance
#   assumption the layer 2 scoping lists as step 2 (reports/2026-10-03-layer2-scoping.md), not a new one.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SOL="$ROOT/Bridges"
FLAGS=${GOLD_FLAGS---paranoid}
CHALLENGES=(BridgesChallenges BridgesNegative.Stronger BridgesNegative.Redefined)
CONFIG_BridgesChallenges=comparator.json
CONFIG_BridgesNegative_Stronger=comparator.negative-stronger.json
CONFIG_BridgesNegative_Redefined=comparator.negative-redefined.json
cfg() { local v="CONFIG_${1//./_}"; echo "${!v}"; }

# Kernel constants comparator adds to every export, as in scripts/gold.sh.
EXTRA="Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul
Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam
autoParam semiOutParam outParam"

[ -d "$SOL/.lake/packages/mathlib" ] || { echo "bridges-gold: no Mathlib in Bridges/.lake/packages (run lake exe cache get there)"; exit 1; }

WORK=${1:-$(mktemp -d)}; mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd)
REV=${GOLD_REV:-HEAD}
rm -rf "$WORK/src" "$WORK/out"; mkdir -p "$WORK/src" "$WORK/out"
if [ "$REV" = WORKTREE ]; then
  (cd "$ROOT" && tar --exclude=Bridges/challenges/.lake -cf - Bridges/challenges Bridges/lean-toolchain) | (cd "$WORK/src" && tar -xf -)
else
  (cd "$ROOT" && git archive "$REV" Bridges/challenges Bridges/lean-toolchain) | (cd "$WORK/src" && tar -xf -)
fi
SRC="$WORK/src/Bridges/challenges"; OUT="$WORK/out"; PKG="$OUT/pkg"
if ! cmp -s "$SRC/lean-toolchain" "$WORK/src/Bridges/lean-toolchain"; then
  echo "export: Bridges/challenges/lean-toolchain differs from Bridges'"; exit 1; fi
mkdir -p "$PKG"; (cd "$SRC" && tar --exclude=./.lake -cf - .) | (cd "$PKG" && tar -xf -)
mkdir -p "$PKG/.lake"; ln -s "$SOL/.lake/packages" "$PKG/.lake/packages"

T0=$SECONDS
(cd "$PKG" && lake build BridgesChallenges BridgesNegative) > "$OUT/build.log" 2>&1 || {
  echo "export: challenge build failed"; tail -20 "$OUT/build.log"; exit 1; }
echo "challenge build: $((SECONDS - T0)) s"
for c in "${CHALLENGES[@]}"; do
  t0=$SECONDS
  targets=$(python3 -c 'import json,sys; print(" ".join(json.load(open(sys.argv[1]))["theorem_names"]))' "$PKG/$(cfg "$c")")
  # shellcheck disable=SC2086
  (cd "$PKG" && lake env leanexport "$c" -- $targets $EXTRA) > "$OUT/$c.ndjson" 2> "$OUT/$c.export.err" || {
    echo "export: leanexport $c failed"; tail -5 "$OUT/$c.export.err"; exit 1; }
  cp "$PKG/$(cfg "$c")" "$OUT/"
  echo "export $c: $((SECONDS - t0)) s, $(wc -l < "$OUT/$c.ndjson") lines"
done

fail=0
judge1() {  # judge1 name challenge want(accept|reject) regex flags...
  local name=$1 c=$2 want=$3 re=$4; shift 4
  local t0=$SECONDS rc ok=1
  (cd "$SOL" && timeout 3600 lake comparator --config "$OUT/$(cfg "$c")" \
      --challenge-from-export "$OUT/$c.ndjson" "$@") > "$OUT/$name.log" 2>&1
  rc=$?
  if [ "$want" = accept ] && [ $rc -ne 0 ]; then ok=0; fi
  if [ "$want" = reject ] && [ $rc -ne 1 ]; then ok=0; fi
  grep -Eq "$re" "$OUT/$name.log" || ok=0
  if [ $ok = 1 ]; then echo "PASS $name: expected $want, exit $rc, $((SECONDS - t0)) s"
  else echo "FAIL $name: expected $want, exit $rc, $((SECONDS - t0)) s"; tail -20 "$OUT/$name.log"; fail=1; fi
}
# shellcheck disable=SC2086
judge1 gold BridgesChallenges accept "Your solution is okay" $FLAGS
judge1 negative-stronger-statement BridgesNegative.Stronger reject \
  "statement do not match: 'Bridges.Laplace.laplace_cexp_neg_mul'"
judge1 negative-redefined-definition BridgesNegative.Redefined reject \
  "Const does not match between challenge and target 'Bridges.Laplace.laplace(\._f)?'"
echo "work: $WORK"
exit $fail
