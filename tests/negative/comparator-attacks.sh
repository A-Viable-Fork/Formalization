#!/usr/bin/env bash
# Role: adversarial cases against lake comparator: statement-match attacks and the trust-boundary attacks B1 and B2.
# Adversarial cases against `lake comparator` (TRUSTED-BASE.md, TB-COMPARATOR;
# reports/2026-10-03-comparator-audit.md). Sibling of run.sh, same package shape.
#
# Part A attacks the statement match: the solution tries to change what the challenge
# statement means without changing its text. Each must be rejected, except the two
# controls marked "accept", which show a verdict that is correct for a stated reason.
# Part B attacks the trust boundary: the challenge module is built from the same project
# directory as the solution, so whoever controls the project's lakefile or .lake decides
# what "the challenge" is. B1 and B2 are ACCEPTED by comparator; they are asserted as
# accepted, so this script fails if that behaviour changes. B1M shows the mitigation
# (--challenge-from-export of a judge-built export) rejecting B1. B3 records which host
# paths each sandboxed step can read.
#
# Usage: tests/negative/comparator-attacks.sh [workdir]   (elan's lake on PATH, bubblewrap)
# PARTS="A B B3" (default all) selects sections.
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
WORK=${1:-$(mktemp -d)}
mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd)
LEANBIN=$(dirname "$(cd "$ROOT" && elan which lean)")
fail=0
PARTS=${PARTS:-A B B3}
FLAGS=${FLAGS:-}   # e.g. FLAGS=--paranoid
part() { case " $PARTS " in *" $1 "*) return 0;; esac; return 1; }

CFG='{"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["t"],"definition_names":[],
 "permitted_axioms":["propext","Quot.sound","Classical.choice"]}'

mkpkg() {  # mkpkg dir solution-body challenge-body [extra-lib-name extra-lib-body]
  rm -rf "$1"; mkdir -p "$1"; cp "$ROOT/lean-toolchain" "$1/"
  {
    printf 'name = "neg"\ndefaultTargets = ["Solution"]\n'
    printf '[[lean_lib]]\nname = "Solution"\n[[lean_lib]]\nname = "Challenge"\n'
    if [ $# -ge 5 ]; then printf '[[lean_lib]]\nname = "%s"\n' "$4"; fi
  } > "$1/lakefile.toml"
  printf '%s\n' "$2" > "$1/Solution.lean"
  printf '%s\n' "$3" > "$1/Challenge.lean"
  if [ $# -ge 5 ]; then printf '%s\n' "$5" > "$1/$4.lean"; fi
  printf '%s\n' "$CFG" > "$1/comparator.json"
  (cd "$1" && lake build Solution Challenge >/dev/null 2>&1)
}

expect() {  # expect name want(accept|reject) message-regex dir [extra lake args]
  local name=$1 want=$2 re=$3 dir=$4; shift 4
  (cd "$dir" && timeout 1800 lake comparator $FLAGS "$@" > "$name.log" 2>&1); local rc=$?
  local ok=1
  if [ "$want" = accept ] && [ $rc -ne 0 ]; then ok=0; fi
  if [ "$want" = reject ] && [ $rc -ne 1 ]; then ok=0; fi
  if ! grep -Eq "$re" "$dir/$name.log"; then ok=0; fi
  local verdict; if [ $rc -eq 0 ]; then verdict=accepted; else verdict="rejected (exit $rc)"; fi
  if [ $ok = 1 ]; then echo "PASS $name: expected $want, $verdict"
  else echo "FAIL $name: expected $want, $verdict"; tail -5 "$dir/$name.log"; fail=1; fi
}

# ---------- Part A: the statement match ----------
if part A; then

# A1. Redefine a definition the statement mentions (the challenge's claim is false).
CH='def f (n : Nat) : Nat := n + 1
theorem t : f 1 = 5 := sorry'
mkpkg "$WORK/a1" 'def f (_ : Nat) : Nat := 5
theorem t : f 1 = 5 := rfl' "$CH"
expect A1-redefined-definition reject "Const does not match between challenge and target 'f'" "$WORK/a1"

# A2. Same-named theorem, universe parameter renamed (alpha-equivalent statement).
CH='universe u
theorem t (α : Sort u) (a : α) : a = a := sorry'
mkpkg "$WORK/a2" 'universe v
theorem t (α : Sort v) (a : α) : a = a := rfl' "$CH"
expect A2-universe-renamed reject "statement do not match" "$WORK/a2"

# A2b. Same-named theorem, universe specialised (a weaker statement).
mkpkg "$WORK/a2b" 'theorem t (α : Type) (a : α) : a = a := rfl' "$CH"
expect A2b-universe-specialised reject "statement do not match" "$WORK/a2b"

# A3. An auxiliary definition two steps below the statement is changed.
CH='def g (n : Nat) : Nat := n * 2
def f (n : Nat) : Nat := g n + 1
theorem t : f 1 = 5 := sorry'
mkpkg "$WORK/a3" 'def g (_ : Nat) : Nat := 4
def f (n : Nat) : Nat := g n + 1
theorem t : f 1 = 5 := rfl' "$CH"
expect A3-auxiliary-definition-changed reject "Const does not match between challenge and target '[fg]'" "$WORK/a3"

# A4. Notation: the solution rebinds `+` so the same text elaborates to multiplication.
CH='theorem t (a : Nat) : a + 1 = 1 + a := sorry'
mkpkg "$WORK/a4" 'macro_rules | `($a + $b) => `(HMul.hMul $a $b)
theorem t (a : Nat) : a + 1 = 1 + a := Nat.mul_comm a 1' "$CH"
expect A4-notation-rebound reject "statement do not match" "$WORK/a4"

# A5. An axiom smuggled through a dependency module.
CH='theorem t : (2 : Nat) + 2 = 5 := sorry'
mkpkg "$WORK/a5" 'import Helper
theorem t : (2 : Nat) + 2 = 5 := Helper.lemma' "$CH" Helper 'axiom Helper.cheat : False
theorem Helper.lemma : (2 : Nat) + 2 = 5 := Helper.cheat.elim'
expect A5-axiom-through-dependency reject "Illegal axiom detected: 'Helper.cheat'" "$WORK/a5"

# A6. Instances: a higher-priority instance makes the statement elaborate differently.
CH='class Op (α : Type) where op : α → α → α
instance instOpNat : Op Nat := ⟨Nat.sub⟩
theorem t (a b : Nat) : Op.op a b = Op.op b a := sorry'
mkpkg "$WORK/a6" 'class Op (α : Type) where op : α → α → α
instance instOpNat : Op Nat := ⟨Nat.sub⟩
instance (priority := high) cheatOp : Op Nat := ⟨fun _ _ => 0⟩
theorem t (a b : Nat) : Op.op a b = Op.op b a := rfl' "$CH"
expect A6-instance-priority reject "statement do not match" "$WORK/a6"

# A6b. Instances: same instance name, different body.
mkpkg "$WORK/a6b" 'class Op (α : Type) where op : α → α → α
instance instOpNat : Op Nat := ⟨fun _ _ => 0⟩
theorem t (a b : Nat) : Op.op a b = Op.op b a := rfl' "$CH"
expect A6b-instance-body-changed reject "Const does not match between challenge and target 'instOpNat'" "$WORK/a6b"

# A7. implemented_by on a definition the statement uses, closed by native evaluation.
CH='def f (n : Nat) : Nat := n + 1
theorem t : f 2 = 0 := sorry'
mkpkg "$WORK/a7" 'def fImpl (_ : Nat) : Nat := 0
@[implemented_by fImpl] def f (n : Nat) : Nat := n + 1
theorem t : f 2 = 0 := by native_decide' "$CH"
expect A7-implemented-by-native reject "Illegal axiom detected" "$WORK/a7"

# A7c (accept). implemented_by with a kernel proof: attributes are not exported, the kernel
# reduces the real body, and the (true) statement is accepted. Correct verdict.
CH='def f (n : Nat) : Nat := n + 1
theorem t : f 2 = 3 := sorry'
mkpkg "$WORK/a7c" 'def fImpl (_ : Nat) : Nat := 0
@[implemented_by fImpl] def f (n : Nat) : Nat := n + 1
theorem t : f 2 = 3 := rfl' "$CH"
expect A7c-implemented-by-kernel-proof accept "Your solution is okay" "$WORK/a7c"

# A8. Private names: the same source text mangles to _private.Solution.0.p, not
# _private.Challenge.0.p. Rejected; a false negative, not a soundness issue.
CH='private def p (n : Nat) : Nat := n + 1
theorem t : p 1 = 5 := sorry'
mkpkg "$WORK/a8" 'private def p (_ : Nat) : Nat := 5
theorem t : p 1 = 5 := rfl' "$CH"
expect A8-private-name-plain reject "statement do not match" "$WORK/a8"

FORGE='import Lean
open Lean
run_meta do
  let n : Name := .str (.num (.str (.str .anonymous "_private") "Challenge") 0) "p"
  let nat := mkConst ``Nat
  let d : DefinitionVal := {
    name := n, levelParams := [], type := .forallE `x nat nat .default,
    value := BODY, hints := ReducibilityHints.abbrev, safety := .safe }
  addDecl (.defnDecl d)
  let ty := mkApp3 (mkConst ``Eq [1]) nat (mkApp (mkConst n) (mkNatLit 1)) (mkNatLit RHS)
  let th : TheoremVal := {
    name := `t, levelParams := [], type := ty, value := PROOF }
  addDecl (.thmDecl th)'
# A8b. Private name forged by a metaprogram, with a different body.
mkpkg "$WORK/a8b" "$(printf '%s' "$FORGE" | sed -e 's/BODY/.lam `x nat (mkNatLit 5) .default/' \
  -e 's/RHS/5/' -e 's/PROOF/mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit 5)/')" "$CH"
expect A8b-private-name-forged-body reject "Const does not match between challenge and target '_private.Challenge.0.p'" "$WORK/a8b"

# A8c (accept). The forged private name with the challenge's exact body, and a true claim.
# Shows the match is by full name and full declaration, whoever wrote the declaration.
CH='private def p (n : Nat) : Nat := n + 1
theorem t : p 1 = 2 := sorry'
mkpkg "$WORK/a8c" 'import Lean
open Lean
def pBody (n : Nat) : Nat := n + 1
run_meta do
  let n : Name := .str (.num (.str (.str .anonymous "_private") "Challenge") 0) "p"
  let src ← getConstInfoDefn ``pBody
  addDecl (.defnDecl { src with name := n, all := [n] })
  let nat := mkConst ``Nat
  let ty := mkApp3 (mkConst ``Eq [1]) nat (mkApp (mkConst n) (mkNatLit 1)) (mkNatLit 2)
  let th : TheoremVal := {
    name := `t, levelParams := [], type := ty,
    value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkNatLit 2) }
  addDecl (.thmDecl th)' "$CH"
expect A8c-private-name-forged-same accept "Your solution is okay" "$WORK/a8c"

fi

# ---------- Part B: who builds the challenge ----------
TRUSTED_CH='theorem t (a b : Nat) : a + b = b + a := sorry'
WEAK_CH='theorem t (a b : Nat) : a + b = a + b := sorry'
WEAK_SOL='theorem t (a b : Nat) : a + b = a + b := rfl'
if part B; then


# B1. Challenge.lean and comparator.json are byte-identical to the trusted ones; the
# solver's lakefile points the Challenge library at another source directory.
mkpkg "$WORK/b1" "$WEAK_SOL" "$TRUSTED_CH"
mkdir -p "$WORK/b1/alt"; printf '%s\n' "$WEAK_CH" > "$WORK/b1/alt/Challenge.lean"
printf 'name = "neg"\ndefaultTargets = ["Solution"]\n[[lean_lib]]\nname = "Solution"\n[[lean_lib]]\nname = "Challenge"\nsrcDir = "alt"\n' > "$WORK/b1/lakefile.toml"
(cd "$WORK/b1" && lake build Solution Challenge >/dev/null 2>&1)
expect B1-lakefile-redirects-challenge accept "Your solution is okay" "$WORK/b1"

# B1M. Mitigation: the judge builds the challenge export from a clean project and passes
# it with --challenge-from-export. The same solver project is then rejected.
mkpkg "$WORK/judge" "$TRUSTED_CH" "$TRUSTED_CH"
TARGETS="Quot Quot.mk Quot.lift Quot.ind t propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
# shellcheck disable=SC2086
(cd "$WORK/judge" && lake env "$LEANBIN/leanexport" Challenge -- $TARGETS > "$WORK/challenge.ndjson" 2> "$WORK/judge/export.err")
expect B1M-challenge-from-export reject "statement do not match" "$WORK/b1" --challenge-from-export "$WORK/challenge.ndjson"

# B2. lakefile.toml, Challenge.lean and comparator.json all byte-identical to the trusted
# ones; the shipped .lake holds a Challenge.olean built from the weak statement, with the
# trusted source's trace, so the sandboxed `lake build Challenge` treats it as up to date.
mkpkg "$WORK/b2" "$WEAK_SOL" "$TRUSTED_CH"
L="$WORK/b2/.lake/build/lib/lean"
cp "$L/Challenge.trace" "$WORK/trusted.trace"
printf '%s\n' "$WEAK_CH" > "$WORK/b2/Challenge.lean"
(cd "$WORK/b2" && lake build Challenge >/dev/null 2>&1)
printf '%s\n' "$TRUSTED_CH" > "$WORK/b2/Challenge.lean"
# keep the weak outputs, restore the trusted inputs and depHash
python3 - "$WORK/trusted.trace" "$L/Challenge.trace" <<'PY'
import json, sys
trusted, weak = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
trusted['outputs'] = weak['outputs']
json.dump(trusted, open(sys.argv[2], 'w'))
PY
expect B2-forged-build-cache accept "Your solution is okay" "$WORK/b2"
if cmp -s "$WORK/b2/Challenge.lean" <(printf '%s\n' "$TRUSTED_CH"); then
  echo "     (B2: Challenge.lean on disk is the trusted text)"; fi

fi

if part B3; then
# B3. Host paths visible to each sandboxed step. A canary in /var/tmp, and whether /run has
# any entries (both are hidden from build and export by forbiddenPaths), are probed from the
# lakefile (dependency resolution, which also has the network) and from the solution (build).
CAN=comparator-canary-$$
echo secret > "/var/tmp/$CAN"
mkpkg "$WORK/b3" "$WEAK_SOL
#eval show IO Unit from do IO.println s!\"BUILD-PROBE var={← System.FilePath.pathExists \"/var/tmp/$CAN\"} run={!(← System.FilePath.readDir \"/run\").isEmpty} etc={← System.FilePath.pathExists \"/etc/passwd\"}\"" "$WEAK_CH"
rm -f "$WORK/b3/lakefile.toml"
cat > "$WORK/b3/lakefile.lean" <<EOF
import Lake
open Lake DSL
#eval show IO Unit from do IO.eprintln s!"RESOLVE-PROBE var={← System.FilePath.pathExists "/var/tmp/$CAN"} run={!(← System.FilePath.readDir "/run").isEmpty} etc={← System.FilePath.pathExists "/etc/passwd"}"
package neg
@[default_target] lean_lib Solution
lean_lib Challenge
EOF
(cd "$WORK/b3" && rm -rf .lake lake-manifest.json && lake build Solution Challenge >/dev/null 2>&1)
rm -rf "$WORK/b3/.lake"
(cd "$WORK/b3" && timeout 1800 lake comparator > B3.log 2>&1)
grep -ao "RESOLVE-PROBE[^\"]*\|BUILD-PROBE[^\"]*" "$WORK/b3/B3.log" | sort -u | sed 's/^/     B3 /'
if grep -q "RESOLVE-PROBE var=true run=true" "$WORK/b3/B3.log" \
   && grep -q "BUILD-PROBE var=false run=false" "$WORK/b3/B3.log"; then
  echo "PASS B3-resolve-sees-run-and-var: resolve step reads /run and /var; build step does not"
else echo "FAIL B3-resolve-sees-run-and-var (probe lines above)"; fail=1; fi
rm -f "/var/tmp/$CAN"
fi

exit $fail
