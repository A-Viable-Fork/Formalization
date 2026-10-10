#!/usr/bin/env bash
# Role: negative controls for the checking pipeline: the gold-standard commands must accept a correct proof and reject each bad case.
# Negative controls for the checking pipeline (CONTRACT.md; TRUSTED-BASE.md, TB-PIPELINE).
# Each case builds a throwaway package and asserts that `lake check` or `lake comparator`
# gives the expected verdict with the expected message. A pipeline that accepts any of the
# bad cases is broken, whatever it says about our own library.
# Usage: tests/negative/run.sh [workdir]   (needs elan's lake on PATH and bubblewrap)
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
WORK=${1:-$(mktemp -d)}
fail=0

mkpkg() {  # mkpkg dir solution-body challenge-body
  rm -rf "$1"; mkdir -p "$1"; cp "$ROOT/lean-toolchain" "$1/"
  cat > "$1/lakefile.toml" <<'T'
name = "neg"
defaultTargets = ["Solution"]
[[lean_lib]]
name = "Solution"
[[lean_lib]]
name = "Challenge"
T
  printf '%s\n' "$2" > "$1/Solution.lean"
  printf '%s\n' "$3" > "$1/Challenge.lean"
  cat > "$1/comparator.json" <<'T'
{"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["t"],"definition_names":[],
 "permitted_axioms":["propext","Quot.sound","Classical.choice"]}
T
  (cd "$1" && lake build Solution Challenge >/dev/null 2>&1)
}

expect() {  # expect name command want-exit-zero(0|1) message-regex dir
  local name=$1 cmd=$2 want=$3 re=$4 dir=$5
  (cd "$dir" && timeout 1800 lake $cmd > out.log 2>&1); local rc=$?
  local ok=1
  if [ "$want" = 0 ] && [ $rc -ne 0 ]; then ok=0; fi
  if [ "$want" = 1 ] && [ $rc -eq 0 ]; then ok=0; fi
  if ! grep -Eq "$re" "$dir/out.log"; then ok=0; fi
  if [ $ok = 1 ]; then echo "PASS $name (exit $rc)"; else echo "FAIL $name (exit $rc)"; tail -5 "$dir/out.log"; fail=1; fi
}

CH='theorem t (a b : Nat) : a + b = b + a := sorry'
GOOD='theorem t (a b : Nat) : a + b = b + a := Nat.add_comm a b'

mkpkg "$WORK/good" "$GOOD" "$CH"
expect positive-check "check --paranoid" 0 "Uses axioms" "$WORK/good"
expect positive-comparator "comparator --paranoid" 0 "Your solution is okay" "$WORK/good"

mkpkg "$WORK/sorry" "$GOOD
theorem u : 1 = 2 := sorry" "$CH"
expect sorry-rejected "check" 1 "sorryAx' is not permitted" "$WORK/sorry"

mkpkg "$WORK/axiom" "axiom cheat : 1 = 2
theorem t (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem u : 1 = 2 := cheat" "$CH"
expect custom-axiom-rejected "check" 1 "cheat' is not permitted" "$WORK/axiom"

mkpkg "$WORK/native" "$GOOD
theorem u : 2 ^ 10 = 1024 := by native_decide" "$CH"
expect native-rejected "check" 1 "is not permitted" "$WORK/native"

mkpkg "$WORK/mismatch" "theorem t (a b : Nat) : a + b = a + b := rfl" "$CH"
expect statement-mismatch-rejected "comparator" 1 "statement do not match" "$WORK/mismatch"

mkpkg "$WORK/comp-sorry" "theorem t (a b : Nat) : a + b = b + a := sorry" "$CH"
expect comparator-sorry-rejected "comparator" 1 "sorryAx" "$WORK/comp-sorry"

exit $fail
