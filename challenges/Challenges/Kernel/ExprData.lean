/-
Challenge for Formalization/Kernel/ExprData.lean (cached term data, `expr_eq_fn`, and the closure
check of the CVE-2026-72711 fix, at 470d5ce; drafted for TB-K-EXPRDATA).

Generated from the solution's source and then read by hand: every definition is copied verbatim
and in the solution's order (matchers are shared by shape, so the order fixes their names), the
lemmas the termination proof of `eqApply` cites are copied with their proofs, and every claimed
theorem keeps its statement with a `sorry` proof. The claims: the packers are read back exactly by
the accessors; the four cached flags are exact occurrence tests (the two level flags through the
cached level flags of TB-K-LEVELDATA); the cached range is exactly the loose bound-variable range
below the panic bound, and the panic happens exactly at index 1048575; the depth is the clamped
structural depth; `is_equal` and `is_bi_equal` decide their equalities for every admissible
pointer test, cache and hash, and the real hash is admissible; the closure check passes exactly on
terms with no free variable or metavariable, so after opening binders the checker meets only its
own free variables; the C++ range early exits are identities. Non-degeneracy: the depth clamp is
reached, binder names separate the two equalities, and an unsound cache breaks equality. No
definition holes.
-/
import Challenges.Kernel.Expr
import Challenges.Kernel.LevelData

namespace Formalization.Kernel.ExprData

open Formalization.Kernel.Expr (Name)

/-! ## Bits -/

/-- The field of width `2 ^ w` at bit `k`: `(c >> k) & (2^w - 1)`. -/
def fld (k w c : Nat) : Nat := c / 2 ^ k % 2 ^ w

/-! ## The packed word -/

/-- The word with hash `h`, depth `d`, flag bits `f0..f3` (bits 40 to 43) and range `r`. -/
def pack (h d f0 f1 f2 f3 r : Nat) : Nat :=
  h + 2 ^ 32 * (d + 2 ^ 8 * (f0 + 2 * (f1 + 2 * (f2 + 2 * (f3 + 2 * r)))))

section Pack
variable {h d f0 f1 f2 f3 : Nat} (r : Nat)

end Pack

/-! ## `lean_expr_mk_data`, `lean_expr_mk_app_data` and the `Expr.Data` accessors -/

/-- `Expr.Data.hash`: `c.toUInt32.toUInt64`. -/
def dHash (c : Nat) : Nat := fld 0 32 c
/-- `Expr.Data.approxDepth`: `((c.shiftRight 32).land 255).toUInt8`. -/
def dDepth (c : Nat) : Nat := fld 32 8 c
/-- `Expr.Data.hasFVar`: `((c.shiftRight 40).land 1) == 1`; the C++ `has_fvar` reads the same bit. -/
def dHasFVar (c : Nat) : Bool := fld 40 1 c == 1
/-- `Expr.Data.hasExprMVar`, bit 41 (`has_expr_mvar`). -/
def dHasExprMVar (c : Nat) : Bool := fld 41 1 c == 1
/-- `Expr.Data.hasLevelMVar`, bit 42 (`has_univ_mvar`). -/
def dHasLevelMVar (c : Nat) : Bool := fld 42 1 c == 1
/-- `Expr.Data.hasLevelParam`, bit 43 (`has_univ_param`). -/
def dHasLevelParam (c : Nat) : Bool := fld 43 1 c == 1
/-- `Expr.Data.looseBVarRange`: `(c.shiftRight 44).toUInt32`; the C++ `get_bvar_range` is the same
`uint32_t` of `data >> 44`. -/
def dRange (c : Nat) : Nat := fld 44 32 c

/-- `if (approxDepth > 255) approxDepth = 255;` -/
def clamp (d : Nat) : Nat := if 255 < d then 255 else d

/-- The largest range `lean_expr_mk_data` accepts (`range > 1048575` panics). -/
def maxRange : Nat := 1048575

/-- `lean_expr_mk_data(hash, bvarRange, approxDepth, hasFVar, hasExprMVar, hasLevelMVar,
hasLevelParam)` once its range checks have passed: `(uint32_t) hash + (approxDepth << 32) +
(hasFVar << 40) + (hasExprMVar << 41) + (hasLevelMVar << 42) + (hasLevelParam << 43) +
(range << 44)`, with the depth clamped to 255. -/
def mkData (h r d : Nat) (fv em lm lp : Bool) : Nat :=
  h % 2 ^ 32 + clamp d * 2 ^ 32 + fv.toNat * 2 ^ 40 + em.toNat * 2 ^ 41 + lm.toNat * 2 ^ 42 +
    lp.toNat * 2 ^ 43 + r * 2 ^ 44

/-- `lean_expr_mk_app_data(fData, aData)`: depth `max + 1` clamped to 255, range the maximum,
hash `(uint32_t) hash(fData, aData)` of the two whole words, and the four flags or-ed in place:
`((fData | aData) & (15 << 40)) | h | (depth << 32) | (range << 44)`. -/
def mkAppData (mix : Nat → Nat → Nat) (x y : Nat) : Nat :=
  ((x ||| y) &&& 15 * 2 ^ 40) ||| mix x y % 2 ^ 32 ||| clamp (max (dDepth x) (dDepth y) + 1) * 2 ^ 32 |||
    max (dRange x) (dRange y) * 2 ^ 44

section MkData
variable (h r d : Nat) (fv em lm lp : Bool)

theorem dHash_mkData : dHash (mkData h r d fv em lm lp) = h % 2 ^ 32 := sorry
theorem dDepth_mkData : dDepth (mkData h r d fv em lm lp) = clamp d := sorry
theorem dHasFVar_mkData : dHasFVar (mkData h r d fv em lm lp) = fv := sorry
theorem dHasExprMVar_mkData : dHasExprMVar (mkData h r d fv em lm lp) = em := sorry
theorem dHasLevelMVar_mkData : dHasLevelMVar (mkData h r d fv em lm lp) = lm := sorry
theorem dHasLevelParam_mkData : dHasLevelParam (mkData h r d fv em lm lp) = lp := sorry
theorem dRange_mkData {r : Nat} (hr : r ≤ maxRange) : dRange (mkData h r d fv em lm lp) = r := sorry
end MkData

/-! ### The application case: accessors distribute over `|` and `&` -/

section MkAppData
variable (mix : Nat → Nat → Nat) (x y : Nat)

theorem dHash_mkAppData : dHash (mkAppData mix x y) = mix x y % 2 ^ 32 := sorry
theorem dDepth_mkAppData :
    dDepth (mkAppData mix x y) = clamp (max (dDepth x) (dDepth y) + 1) := sorry
theorem dRange_mkAppData : dRange (mkAppData mix x y) = max (dRange x) (dRange y) := sorry
theorem dHasFVar_mkAppData : dHasFVar (mkAppData mix x y) = (dHasFVar x || dHasFVar y) := sorry
theorem dHasExprMVar_mkAppData :
    dHasExprMVar (mkAppData mix x y) = (dHasExprMVar x || dHasExprMVar y) := sorry
theorem dHasLevelMVar_mkAppData :
    dHasLevelMVar (mkAppData mix x y) = (dHasLevelMVar x || dHasLevelMVar y) := sorry
theorem dHasLevelParam_mkAppData :
    dHasLevelParam (mkAppData mix x y) = (dHasLevelParam x || dHasLevelParam y) := sorry
end MkAppData

/-! ## Terms with every constructor -/

/-- `BinderInfo` (src/Lean/Expr.lean). -/
inductive BinderInfo where
  | default | implicit | strictImplicit | instImplicit

/-- `Literal`: a natural number or a string. -/
inductive Literal where
  | natVal (n : Nat)
  | strVal (s : String)

/-- `MData`, a key-value map; values are modelled as strings. -/
abbrev MData := List (Name × String)

/-- `Expr` of src/Lean/Expr.lean, constructors in the `expr_kind` order of src/kernel/expr.h
(`BVar, FVar, MVar, Sort, Const, App, Lambda, Pi, Let, Lit, MData, Proj`). Levels are any type
`L`; free-variable and metavariable ids are `Nat`. -/
inductive ExprM (L : Type) where
  | bvar (i : Nat)
  | fvar (x : Nat)
  | mvar (x : Nat)
  | sort (l : L)
  | const (n : Name) (ls : List L)
  | app (f a : ExprM L)
  | lam (n : Name) (t b : ExprM L) (bi : BinderInfo)
  | forallE (n : Name) (t b : ExprM L) (bi : BinderInfo)
  | letE (n : Name) (t v b : ExprM L) (nondep : Bool)
  | lit (v : Literal)
  | mdata (m : MData) (e : ExprM L)
  | proj (s : Name) (i : Nat) (e : ExprM L)

namespace ExprM
variable {L : Type}

/-- `kind()`, the constructor tag. -/
def kind : ExprM L → Nat
  | .bvar _ => 0 | .fvar _ => 1 | .mvar _ => 2 | .sort _ => 3 | .const .. => 4 | .app .. => 5
  | .lam .. => 6 | .forallE .. => 7 | .letE .. => 8 | .lit _ => 9 | .mdata .. => 10 | .proj .. => 11

/-- Number of nodes. -/
def size : ExprM L → Nat
  | .app f a => size f + size a + 1
  | .lam _ t b _ | .forallE _ t b _ => size t + size b + 1
  | .letE _ t v b _ => size t + size v + size b + 1
  | .mdata _ e | .proj _ _ e => size e + 1
  | _ => 1

end ExprM

/-! ## The computed field `data` -/

/-- What the computed field reads besides the children: `mixHash`, the hashes of names, levels,
level lists, natural numbers, free and metavariable ids and literals (`Hashable` instances), and
the cached level flags `Level.hasMVar` and `Level.hasParam`. -/
structure Ctx (L : Type) where
  mix : Nat → Nat → Nat
  hName : Name → Nat
  hLevel : L → Nat
  hLevels : List L → Nat
  hNat : Nat → Nat
  hFVar : Nat → Nat
  hMVar : Nat → Nat
  hLit : Literal → Nat
  lvlMVar : L → Bool
  lvlParam : L → Bool

section Data
variable {L : Type} (C : Ctx L)

/-- The computed field `Expr.data` (src/Lean/Expr.lean, `@[computed_field] data`), with the C++
packers. -/
def data : ExprM L → Nat
  | .const n ls => mkData (C.mix 5 (C.mix (C.hName n) (C.hLevels ls))) 0 0 false false
      (ls.any C.lvlMVar) (ls.any C.lvlParam)
  | .bvar i => mkData (C.mix 7 (C.hNat i)) (i + 1) 0 false false false false
  | .sort l => mkData (C.mix 11 (C.hLevel l)) 0 0 false false (C.lvlMVar l) (C.lvlParam l)
  | .fvar x => mkData (C.mix 13 (C.hFVar x)) 0 0 true false false false
  | .mvar x => mkData (C.mix 17 (C.hMVar x)) 0 0 false true false false
  | .mdata _ e => mkData (C.mix (dDepth (data e) + 1) (dHash (data e))) (dRange (data e))
      (dDepth (data e) + 1) (dHasFVar (data e)) (dHasExprMVar (data e)) (dHasLevelMVar (data e))
      (dHasLevelParam (data e))
  | .proj s i e => mkData (C.mix (dDepth (data e) + 1) (C.mix (C.hName s) (C.mix (C.hNat i)
      (dHash (data e))))) (dRange (data e)) (dDepth (data e) + 1) (dHasFVar (data e))
      (dHasExprMVar (data e)) (dHasLevelMVar (data e)) (dHasLevelParam (data e))
  | .app f a => mkAppData C.mix (data f) (data a)
  | .lam _ t b _ => mkData (C.mix (max (dDepth (data t)) (dDepth (data b)) + 1)
      (C.mix (dHash (data t)) (dHash (data b))))
      (max (dRange (data t)) (dRange (data b) - 1)) (max (dDepth (data t)) (dDepth (data b)) + 1)
      (dHasFVar (data t) || dHasFVar (data b)) (dHasExprMVar (data t) || dHasExprMVar (data b))
      (dHasLevelMVar (data t) || dHasLevelMVar (data b))
      (dHasLevelParam (data t) || dHasLevelParam (data b))
  | .forallE _ t b _ => mkData (C.mix (max (dDepth (data t)) (dDepth (data b)) + 1)
      (C.mix (dHash (data t)) (dHash (data b))))
      (max (dRange (data t)) (dRange (data b) - 1)) (max (dDepth (data t)) (dDepth (data b)) + 1)
      (dHasFVar (data t) || dHasFVar (data b)) (dHasExprMVar (data t) || dHasExprMVar (data b))
      (dHasLevelMVar (data t) || dHasLevelMVar (data b))
      (dHasLevelParam (data t) || dHasLevelParam (data b))
  | .letE _ t v b _ => mkData
      (C.mix (max (max (dDepth (data t)) (dDepth (data v))) (dDepth (data b)) + 1)
        (C.mix (dHash (data t)) (C.mix (dHash (data v)) (dHash (data b)))))
      (max (max (dRange (data t)) (dRange (data v))) (dRange (data b) - 1))
      (max (max (dDepth (data t)) (dDepth (data v))) (dDepth (data b)) + 1)
      (dHasFVar (data t) || dHasFVar (data v) || dHasFVar (data b))
      (dHasExprMVar (data t) || dHasExprMVar (data v) || dHasExprMVar (data b))
      (dHasLevelMVar (data t) || dHasLevelMVar (data v) || dHasLevelMVar (data b))
      (dHasLevelParam (data t) || dHasLevelParam (data v) || dHasLevelParam (data b))
  | .lit l => mkData (C.mix 3 (C.hLit l)) 0 0 false false false false

/-- The range argument each `mkData` call receives exceeds `maxRange`, or the index of a bound
variable is not a scalar: `lean_internal_panic("too many bound variables")`. Only a bound
variable can trigger it: every other range is at most a child's. -/
def Panics : ExprM L → Prop
  | .bvar i => maxRange < i + 1
  | .app f a | .lam _ f a _ | .forallE _ f a _ => Panics f ∨ Panics a
  | .letE _ t v b _ => Panics t ∨ Panics v ∨ Panics b
  | .mdata _ e | .proj _ _ e => Panics e
  | _ => False

end Data

/-! ## The specification: occurrences, loose bound variables, depth -/

section Spec
variable {L : Type}

/-- A free variable occurs. -/
def occFVar : ExprM L → Bool
  | .fvar _ => true
  | .app f a | .lam _ f a _ | .forallE _ f a _ => occFVar f || occFVar a
  | .letE _ t v b _ => occFVar t || occFVar v || occFVar b
  | .mdata _ e | .proj _ _ e => occFVar e
  | _ => false

/-- An expression metavariable occurs. -/
def occMVar : ExprM L → Bool
  | .mvar _ => true
  | .app f a | .lam _ f a _ | .forallE _ f a _ => occMVar f || occMVar a
  | .letE _ t v b _ => occMVar t || occMVar v || occMVar b
  | .mdata _ e | .proj _ _ e => occMVar e
  | _ => false

/-- Some level occurring in a sort or a constant satisfies `p`. -/
def anyLevel (p : L → Bool) : ExprM L → Bool
  | .sort l => p l
  | .const _ ls => ls.any p
  | .app f a | .lam _ f a _ | .forallE _ f a _ => anyLevel p f || anyLevel p a
  | .letE _ t v b _ => anyLevel p t || anyLevel p v || anyLevel p b
  | .mdata _ e | .proj _ _ e => anyLevel p e
  | _ => false

/-- One more than the largest loose de Bruijn index, 0 if there is none. -/
def lbr : ExprM L → Nat
  | .bvar i => i + 1
  | .app f a => max (lbr f) (lbr a)
  | .lam _ t b _ | .forallE _ t b _ => max (lbr t) (lbr b - 1)
  | .letE _ t v b _ => max (max (lbr t) (lbr v)) (lbr b - 1)
  | .mdata _ e | .proj _ _ e => lbr e
  | _ => 0

/-- Structural depth: leaves 0. -/
def sdepth : ExprM L → Nat
  | .app f a | .lam _ f a _ | .forallE _ f a _ => max (sdepth f) (sdepth a) + 1
  | .letE _ t v b _ => max (max (sdepth t) (sdepth v)) (sdepth b) + 1
  | .mdata _ e | .proj _ _ e => sdepth e + 1
  | _ => 0

/-- Some bound variable has index at least `maxRange`. -/
def bigBVar : ExprM L → Bool
  | .bvar i => maxRange ≤ i
  | .app f a | .lam _ f a _ | .forallE _ f a _ => bigBVar f || bigBVar a
  | .letE _ t v b _ => bigBVar t || bigBVar v || bigBVar b
  | .mdata _ e | .proj _ _ e => bigBVar e
  | _ => false

/-- Immediate and transitive subterms, written out independently of the traversals above. -/
inductive Subterm : ExprM L → ExprM L → Prop
  | refl (e : ExprM L) : Subterm e e
  | appF {a f x : ExprM L} : Subterm a f → Subterm a (.app f x)
  | appA {a f x : ExprM L} : Subterm a x → Subterm a (.app f x)
  | lamT {a t b : ExprM L} {n bi} : Subterm a t → Subterm a (.lam n t b bi)
  | lamB {a t b : ExprM L} {n bi} : Subterm a b → Subterm a (.lam n t b bi)
  | piT {a t b : ExprM L} {n bi} : Subterm a t → Subterm a (.forallE n t b bi)
  | piB {a t b : ExprM L} {n bi} : Subterm a b → Subterm a (.forallE n t b bi)
  | letT {a t v b : ExprM L} {n nd} : Subterm a t → Subterm a (.letE n t v b nd)
  | letV {a t v b : ExprM L} {n nd} : Subterm a v → Subterm a (.letE n t v b nd)
  | letB {a t v b : ExprM L} {n nd} : Subterm a b → Subterm a (.letE n t v b nd)
  | mdata {a e : ExprM L} {m} : Subterm a e → Subterm a (.mdata m e)
  | proj {a e : ExprM L} {s i} : Subterm a e → Subterm a (.proj s i e)

/-- The bound variable with index `i` (counted at the root) occurs loose: under `k` binders it
appears as `bvar (i + k)`. -/
inductive LooseIn : Nat → ExprM L → Prop
  | bvar (i : Nat) : LooseIn i (.bvar i)
  | appF {i f a} : LooseIn i f → LooseIn i (.app f a)
  | appA {i f a} : LooseIn i a → LooseIn i (.app f a)
  | lamT {i n t b bi} : LooseIn i t → LooseIn i (.lam n t b bi)
  | lamB {i n t b bi} : LooseIn (i + 1) b → LooseIn i (.lam n t b bi)
  | piT {i n t b bi} : LooseIn i t → LooseIn i (.forallE n t b bi)
  | piB {i n t b bi} : LooseIn (i + 1) b → LooseIn i (.forallE n t b bi)
  | letT {i n t v b nd} : LooseIn i t → LooseIn i (.letE n t v b nd)
  | letV {i n t v b nd} : LooseIn i v → LooseIn i (.letE n t v b nd)
  | letB {i n t v b nd} : LooseIn (i + 1) b → LooseIn i (.letE n t v b nd)
  | mdata {i m e} : LooseIn i e → LooseIn i (.mdata m e)
  | proj {i s j e} : LooseIn i e → LooseIn i (.proj s j e)

end Spec

/-! ## Exactness of the cached word -/

section Exact
variable {L : Type} (C : Ctx L)

/-- The cached `has_fvar` is true iff a free variable occurs, for every term and every hash. -/
theorem hasFVar_data : ∀ e : ExprM L, dHasFVar (data C e) = occFVar e := sorry
/-- The cached `has_expr_mvar` is true iff an expression metavariable occurs. -/
theorem hasExprMVar_data : ∀ e : ExprM L, dHasExprMVar (data C e) = occMVar e := sorry
/-- The cached `has_univ_mvar` is the or of the level flag `Level.hasMVar` over the levels that
occur. -/
theorem hasLevelMVar_data : ∀ e : ExprM L, dHasLevelMVar (data C e) = anyLevel C.lvlMVar e := sorry
/-- The cached `has_univ_param` is the or of the level flag `Level.hasParam` over the levels that
occur. -/
theorem hasLevelParam_data : ∀ e : ExprM L, dHasLevelParam (data C e) = anyLevel C.lvlParam e := sorry
/-- Below the panic bound, the cached loose bound-variable range is `lbr`. -/
theorem range_data {e : ExprM L} (hp : ¬ Panics e) : dRange (data C e) = lbr e := sorry
/-- Construction panics iff some bound variable has index at least 1048575. -/
theorem panics_iff : ∀ e : ExprM L, Panics e ↔ bigBVar e = true := sorry
/-! ### The approximate depth -/

/-- The cached approximate depth is the structural depth clamped to 255. -/
theorem depth_data : ∀ e : ExprM L, dDepth (data C e) = clamp (sdepth e) := sorry
end Exact

/-! ### The specifications, read back -/

section SpecIff
variable {L : Type}

theorem occFVar_iff : ∀ e : ExprM L, occFVar e = true ↔ ∃ x, Subterm (.fvar x) e := sorry
theorem occMVar_iff : ∀ e : ExprM L, occMVar e = true ↔ ∃ x, Subterm (.mvar x) e := sorry
/-- `lbr` is exactly the loose bound-variable range: some loose index is at least `k` iff
`k < lbr e`. So `has_loose_bvars` (range `> 0`) is "some bound variable is loose", and the C++
test `s >= get_loose_bvar_range(e)` is "no loose index at or above `s`". -/
theorem lbr_spec (e : ExprM L) (k : Nat) : (∃ i, k ≤ i ∧ LooseIn i e) ↔ k < lbr e := sorry
end SpecIff

/-! ### Termination measures for `eqApply` and `eqLoop` -/

theorem two_pos : 0 < 2 := Nat.zero_lt_succ 1
theorem dec_one (a : Nat) : 2 * a < 2 * (a + 1) :=
  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self a) two_pos
theorem dec_l (a b : Nat) : 2 * a < 2 * (a + b + 1) :=
  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Nat.le_add_right a b)) two_pos
theorem dec_r (a b : Nat) : 2 * b < 2 * (a + b + 1) :=
  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Nat.le_add_left b a)) two_pos
theorem dec_loop (a b : Nat) : 2 * a + 1 < 2 * (a + b + 1) := by
  rw [Nat.mul_succ, Nat.mul_add]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
    (Nat.le_add_left 2 (2 * b))) (2 * a)
theorem dec_t3 (a b c : Nat) : 2 * a < 2 * (a + b + c + 1) :=
  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le
    (Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c))) two_pos
theorem dec_v3 (a b c : Nat) : 2 * b < 2 * (a + b + c + 1) :=
  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le
    (Nat.le_trans (Nat.le_add_left b a) (Nat.le_add_right _ c))) two_pos
theorem dec_b3 (a b c : Nat) : 2 * c < 2 * (a + b + c + 1) :=
  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Nat.le_add_left c _)) two_pos
theorem dec_lr (a b : Nat) : 2 * b < 2 * (a + b + 1) + 1 := Nat.lt_succ_of_lt (dec_r a b)
theorem dec_ll (a b : Nat) : 2 * a + 1 < 2 * (a + b + 1) + 1 := Nat.lt_succ_of_lt (dec_loop a b)
theorem dec_self (a : Nat) : 2 * a < 2 * a + 1 := Nat.lt_succ_self _

/-! ## Structural equality: `expr_eq_fn` -/

section Equality
variable {L : Type} [DecidableEq L]
-- The order lemmas below do not need decidable levels; the section shares one variable list.
set_option linter.unusedSectionVars false

/-- `BinderInfo` as its `uint8`. -/
def BinderInfo.toNat : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

/-- `binding_info(a) == binding_info(b)`. -/
def biEq (a b : BinderInfo) : Bool := a.toNat == b.toNat

/-- `lit_value(a) == lit_value(b)`. -/
def litEq : Literal → Literal → Bool
  | .natVal a, .natVal b => a == b
  | .strVal a, .strVal b => a == b
  | _, _ => false

/-- The atomic kinds, which `apply` compares without the cache: `BVar, FVar, MVar, Sort, Lit`. -/
def isAtom : ExprM L → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => true
  | _ => false

/-- The comparison of two atoms of the same kind. -/
def atomEq : ExprM L → ExprM L → Bool
  | .bvar i, .bvar j => i == j
  | .lit u, .lit v => litEq u v
  | .mvar x, .mvar y => x == y
  | .fvar x, .fvar y => x == y
  | .sort l, .sort l' => decide (l = l')
  | _, _ => false

/-- The pointer-pair cache of `expr_eq_fn`, as the pairs of terms it holds. -/
abbrev Cache (L : Type) := List (ExprM L × ExprM L)

/-- What `expr_eq_fn` reads besides the terms: the cached hash, pointer equality, `is_shared`
on both sides, and the cache lookup (`m_cache->find(key) != m_cache->end()`). -/
structure EqOracles (L : Type) where
  hs : ExprM L → Nat
  eqp : ExprM L → ExprM L → Bool
  shared : ExprM L → ExprM L → Bool
  hit : Cache L → ExprM L → ExprM L → Bool

mutual
/-- `expr_eq_fn<CompareBinderInfo>::apply(a, b, root)`, with the cache threaded through. -/
def eqApply (useBi : Bool) (O : EqOracles L) (c : Cache L) (root : Bool) (a b : ExprM L) :
    Bool × Cache L :=
  if O.eqp a b then (true, c)
  else if O.hs a != O.hs b then (false, c)
  else if a.kind != b.kind then (false, c)
  else if isAtom a then (atomEq a b, c)
  else if !root && O.shared a b && O.hit c a b then (true, c)
  else
    let c := if !root && O.shared a b then (a, b) :: c else c
    match a, b with
    | .mdata m e, .mdata m' e' =>
      let p := eqApply useBi O c false e e'
      (p.1 && decide (m = m'), p.2)
    | .proj s i e, .proj s' i' e' =>
      let p := eqApply useBi O c false e e'
      (p.1 && decide (s = s') && i == i', p.2)
    | .const n ls, .const n' ls' => (decide (n = n') && decide (ls = ls'), c)
    | .app f x, .app g y =>
      let p := eqApply useBi O c false x y
      if p.1 then eqLoop useBi O p.2 f g else (false, p.2)
    | .lam n t b bi, .lam n' t' b' bi' =>
      let p := eqApply useBi O c false t t'
      if p.1 then
        let q := eqApply useBi O p.2 false b b'
        (q.1 && (!useBi || decide (n = n')) && (!useBi || biEq bi bi'), q.2)
      else (false, p.2)
    | .forallE n t b bi, .forallE n' t' b' bi' =>
      let p := eqApply useBi O c false t t'
      if p.1 then
        let q := eqApply useBi O p.2 false b b'
        (q.1 && (!useBi || decide (n = n')) && (!useBi || biEq bi bi'), q.2)
      else (false, p.2)
    | .letE n t v b nd, .letE n' t' v' b' nd' =>
      let p := eqApply useBi O c false t t'
      if p.1 then
        let q := eqApply useBi O p.2 false v v'
        if q.1 then
          let r := eqApply useBi O q.2 false b b'
          (r.1 && nd == nd' && (!useBi || decide (n = n')), r.2)
        else (false, q.2)
      else (false, p.2)
    | _, _ => (false, c)
termination_by 2 * a.size
decreasing_by
  all_goals (try simp only [ExprM.size])
  all_goals first
    | exact dec_one _ | exact dec_l _ _ | exact dec_r _ _ | exact dec_loop _ _
    | exact dec_t3 _ _ _ | exact dec_v3 _ _ _ | exact dec_b3 _ _ _

/-- The loop of the `App` case: compare the remaining arguments right to left, then the heads. -/
def eqLoop (useBi : Bool) (O : EqOracles L) (c : Cache L) (f g : ExprM L) : Bool × Cache L :=
  match f with
  | .app f' x' =>
    match g with
    | .app g' y' =>
      let p := eqApply useBi O c false x' y'
      if p.1 then eqLoop useBi O p.2 f' g' else (false, p.2)
    | _ => (false, c)
  | f0 => eqApply useBi O c false f0 g
termination_by 2 * f.size + 1
decreasing_by
  all_goals (try simp only [ExprM.size])
  all_goals first | exact dec_lr _ _ | exact dec_ll _ _ | exact dec_self _
end

/-- The body of `apply` after its shortcuts, as a separate function to unfold case by case. -/
def eqStep (useBi : Bool) (O : EqOracles L) (c : Cache L) (a b : ExprM L) : Bool × Cache L :=
  match a, b with
  | .mdata m e, .mdata m' e' =>
    let p := eqApply useBi O c false e e'
    (p.1 && decide (m = m'), p.2)
  | .proj s i e, .proj s' i' e' =>
    let p := eqApply useBi O c false e e'
    (p.1 && decide (s = s') && i == i', p.2)
  | .const n ls, .const n' ls' => (decide (n = n') && decide (ls = ls'), c)
  | .app f x, .app g y =>
    let p := eqApply useBi O c false x y
    if p.1 then eqLoop useBi O p.2 f g else (false, p.2)
  | .lam n t b bi, .lam n' t' b' bi' =>
    let p := eqApply useBi O c false t t'
    if p.1 then
      let q := eqApply useBi O p.2 false b b'
      (q.1 && (!useBi || decide (n = n')) && (!useBi || biEq bi bi'), q.2)
    else (false, p.2)
  | .forallE n t b bi, .forallE n' t' b' bi' =>
    let p := eqApply useBi O c false t t'
    if p.1 then
      let q := eqApply useBi O p.2 false b b'
      (q.1 && (!useBi || decide (n = n')) && (!useBi || biEq bi bi'), q.2)
    else (false, p.2)
  | .letE n t v b nd, .letE n' t' v' b' nd' =>
    let p := eqApply useBi O c false t t'
    if p.1 then
      let q := eqApply useBi O p.2 false v v'
      if q.1 then
        let r := eqApply useBi O q.2 false b b'
        (r.1 && nd == nd' && (!useBi || decide (n = n')), r.2)
      else (false, q.2)
    else (false, p.2)
  | _, _ => (false, c)

/-! ### The specification: structural equality, with or without binder names and information -/

/-- `useBi = true`: every field equal (`is_bi_equal`). `useBi = false`: binder names, binder
information and `let` names ignored (`is_equal`); `let`'s `nondep` flag is still compared. -/
def Same (useBi : Bool) : ExprM L → ExprM L → Prop
  | .bvar i, .bvar j => i = j
  | .fvar x, .fvar y => x = y
  | .mvar x, .mvar y => x = y
  | .sort l, .sort l' => l = l'
  | .const n ls, .const n' ls' => n = n' ∧ ls = ls'
  | .app f x, .app g y => Same useBi f g ∧ Same useBi x y
  | .lam n t b bi, .lam n' t' b' bi' =>
      Same useBi t t' ∧ Same useBi b b' ∧ (useBi = true → n = n' ∧ bi = bi')
  | .forallE n t b bi, .forallE n' t' b' bi' =>
      Same useBi t t' ∧ Same useBi b b' ∧ (useBi = true → n = n' ∧ bi = bi')
  | .letE n t v b nd, .letE n' t' v' b' nd' =>
      Same useBi t t' ∧ Same useBi v v' ∧ Same useBi b b' ∧ nd = nd' ∧ (useBi = true → n = n')
  | .lit u, .lit v => u = v
  | .mdata m e, .mdata m' e' => Same useBi e e' ∧ m = m'
  | .proj s i e, .proj s' i' e' => Same useBi e e' ∧ s = s' ∧ i = i'
  | _, _ => False

/-- Forget binder names, binder information and `let` names. -/
def erase : ExprM L → ExprM L
  | .app f a => .app (erase f) (erase a)
  | .lam _ t b _ => .lam [] (erase t) (erase b) .default
  | .forallE _ t b _ => .forallE [] (erase t) (erase b) .default
  | .letE _ t v b nd => .letE [] (erase t) (erase v) (erase b) nd
  | .mdata m e => .mdata m (erase e)
  | .proj s i e => .proj s i (erase e)
  | e => e

/-- The hash never reads binder names, binder information, `let` names or `nondep`. -/
theorem data_erase (C : Ctx L) : ∀ e : ExprM L, data C (erase e) = data C e := sorry
/-! ### Soundness and completeness of `apply` -/

/-- Pointer equality answers true only on equal terms. -/
def EqpSound (eqp : ExprM L → ExprM L → Bool) : Prop := ∀ a b, eqp a b = true → a = b

/-- The cache answers true only on a pair it was given. -/
def HitSound (hit : Cache L → ExprM L → ExprM L → Bool) : Prop :=
  ∀ c a b, hit c a b = true → (a, b) ∈ c

/-- The hash respects the equality being decided. -/
def HashSound (u : Bool) (hs : ExprM L → Nat) : Prop := ∀ a b, Same u a b → hs a = hs b

/-- Every cached pair is equal, or larger than the pair being compared (still running). -/
def Inv (u : Bool) (c : Cache L) (a : ExprM L) : Prop :=
  ∀ p ∈ c, Same u p.1 p.2 ∨ a.size < p.1.size

/-- What a successful comparison adds to the cache is equal pairs. -/
def Grow (u : Bool) (c c' : Cache L) : Prop := ∀ p ∈ c', p ∈ c ∨ Same u p.1 p.2

section Spec
variable (u : Bool) (O : EqOracles L)

/-- `apply` decides `Same` and caches only equal pairs, from any cache satisfying `Inv`. -/
def ApplySpec (a : ExprM L) : Prop :=
  ∀ b c root, Inv u c a →
    ((eqApply u O c root a b).1 = true ↔ Same u a b) ∧
    ((eqApply u O c root a b).1 = true → Grow u c (eqApply u O c root a b).2)

/-- The application loop decides `Same` on the heads it is given. -/
def LoopSpec (f : ExprM L) : Prop :=
  ∀ g c, Inv u c f →
    ((eqLoop u O c f g).1 = true ↔ Same u f g) ∧
    ((eqLoop u O c f g).1 = true → Grow u c (eqLoop u O c f g).2)

end Spec

section Main
variable (u : Bool) (O : EqOracles L) (he : EqpSound O.eqp) (hh : HashSound u O.hs)
  (hc : HitSound O.hit)
include he hh hc

end Main

/-- `is_equal` (`operator==` on terms, `lean_expr_eqv`) is equality up to binder names, binder
information and `let` names. -/
theorem isEqual_iff (O : EqOracles L) (he : EqpSound O.eqp) (hh : HashSound false O.hs)
    (hc : HitSound O.hit) (a b : ExprM L) :
    (eqApply false O [] true a b).1 = true ↔ erase a = erase b := sorry
/-- `is_bi_equal` (`lean_expr_equal`) is equality. -/
theorem isBiEqual_iff (O : EqOracles L) (he : EqpSound O.eqp) (hh : HashSound true O.hs)
    (hc : HitSound O.hit) (a b : ExprM L) :
    (eqApply true O [] true a b).1 = true ↔ a = b := sorry
/-- The cached hash respects both equalities, for every `mixHash` and leaf hash: the hash
shortcut of `expr_eq_fn` only ever answers false on unequal terms. -/
theorem hashSound_data (C : Ctx L) (u : Bool) : HashSound u (fun e : ExprM L => dHash (data C e)) := sorry
end Equality

/-! ## The closure check of the CVE-2026-72711 fix -/

section Closure
variable {L : Type} (C : Ctx L)

/-- `check_no_metavar_no_fvar(env, n, e)` (environment.cpp) on the cached word: `true` when
neither `check_no_metavar` (`has_metavar`, that is `has_expr_mvar || has_univ_mvar`) nor
`check_no_fvar` (`has_fvar`) throws. The fix for CVE-2026-72711 added this call to
`add_opaque`; every other declaration path already made it. -/
def checkNoMVarNoFVar (w : Nat) : Bool := !(dHasExprMVar w || dHasLevelMVar w) && !dHasFVar w

/-- The closure check passes exactly on terms with no free variable, no expression metavariable,
and no level for which the cached level flag `hasMVar` is set. -/
theorem checkNoMVarNoFVar_iff (e : ExprM L) :
    checkNoMVarNoFVar (data C e) = true ↔
      occFVar e = false ∧ occMVar e = false ∧ anyLevel C.lvlMVar e = false := sorry
/-- What the fix buys: no subterm of a term that passed the check is, or contains, a free
variable, and the cached flag of every subterm says so. So no step of checking the value
before a binder is opened can reach an inference-cache entry keyed on a free variable, which
is how the CVE-2026-72711 exploit was seeded. -/
theorem check_subterm {e s : ExprM L} (h : checkNoMVarNoFVar (data C e) = true)
    (hs : Subterm s e) : occFVar s = false ∧ dHasFVar (data C s) = false := sorry
end Closure

/-! ## Back on the term mirror of Formalization/Kernel/Expr.lean -/

section OnExpr
open Formalization.Kernel.Expr (Expr)
open Formalization.Kernel.Expr.Expr (hasLooseBVarGE liftLoose instantiate1 instantiateRevFV anyFVar)

/-- The terms of Formalization/Kernel/Expr.lean, which drop binder names, binder information,
metavariables and metadata maps. -/
def ofExpr : Expr → ExprM Formalization.Kernel.Level.Level
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .sort l => .sort l
  | .const n ls => .const n ls
  | .app f a => .app (ofExpr f) (ofExpr a)
  | .lam t b => .lam [] (ofExpr t) (ofExpr b) .default
  | .pi t b => .forallE [] (ofExpr t) (ofExpr b) .default
  | .letE t v b => .letE [] (ofExpr t) (ofExpr v) (ofExpr b) false
  | .lit v => .lit (.natVal v)
  | .mdata e => .mdata [] (ofExpr e)
  | .proj s i e => .proj s i (ofExpr e)

/-- The mirror's `has_loose_bvars` above `k` is the C++ range test `k < get_loose_bvar_range`. -/
theorem hasLooseBVarGE_eq : ∀ (e : Expr) (k : Nat),
    hasLooseBVarGE e k = decide (k < lbr (ofExpr e)) := sorry
/-- `lift_loose_bvars(e, s, d)` returns `e` when `s >= get_loose_bvar_range(e)`: the early exit
does not change the result. -/
theorem liftLoose_of_lbr (d : Nat) : ∀ (e : Expr) (s : Nat), lbr (ofExpr e) ≤ s →
    liftLoose d e s = e := sorry
/-- `instantiate(e, s, v)` returns `e` when `s >= get_loose_bvar_range(e)`. -/
theorem instantiate1_of_lbr (v : Expr) : ∀ (e : Expr) (k : Nat), lbr (ofExpr e) ≤ k →
    instantiate1 v e k = e := sorry
/-- `instantiate_rev` returns its argument when the offset reaches the range. -/
theorem instantiateRevFV_of_lbr (ps : List Nat) : ∀ (e : Expr) (k : Nat), lbr (ofExpr e) ≤ k →
    instantiateRevFV ps e k = e := sorry
/-- The consequence the CVE-2026-72711 fix relies on. If the closure check passes on a value,
then after the checker opens any binders with its own free variables `ps`
(`instantiate_rev`, as `infer_lambda`, `infer_pi` and `infer_let` do), every free variable in
the opened body is one of `ps`. So the inference cache can be consulted on a free variable
only if the checker introduced it; a cache entry seeded earlier for another free variable is
unreachable, provided fresh names are fresh (TB-K-DEFEQ). The flag being exact is what makes
the check sound. -/
theorem check_instantiateRevFV (C : Ctx Formalization.Kernel.Level.Level) {e : Expr}
    (h : checkNoMVarNoFVar (data C (ofExpr e)) = true) (ps : List Nat) (k : Nat) :
    anyFVar (fun x => !ps.contains x) (instantiateRevFV ps e k) = false := sorry
end OnExpr

/-! ## With the cached level flags of TB-K-LEVELDATA -/

section WithLevels
open Formalization.Kernel.LevelData (LevelM occParam)

/-- With the real level flags (Formalization/Kernel/LevelData.lean), the expression flag
`has_univ_param` is true iff a universe parameter occurs in some level of the term. -/
theorem hasLevelParam_exact (C : Ctx LevelM) (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)
    (hp : C.lvlParam = fun l => LevelData.dHasParam (LevelData.data mix hn hm l)) (e : ExprM LevelM) :
    dHasLevelParam (data C e) = anyLevel occParam e := sorry
/-- With the real level flags, `has_univ_mvar` is true iff a universe metavariable occurs. -/
theorem hasLevelMVar_exact (C : Ctx LevelM) (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)
    (hp : C.lvlMVar = fun l => LevelData.dHasMVar (LevelData.data mix hn hm l)) (e : ExprM LevelM) :
    dHasLevelMVar (data C e) = anyLevel LevelData.occMVar e := sorry
end WithLevels

/-! ## Non-degeneracy -/

section Examples

/-- A chain of `n` metadata nodes. -/
def chain : Nat → ExprM Nat
  | 0 => .bvar 0
  | n + 1 => .mdata [] (chain n)

/-- The depth is approximate: at 256 nested nodes the cached depth stops at 255. -/
theorem depth_clamped (C : Ctx Nat) : dDepth (data C (chain 256)) = 255 ∧ sdepth (chain 256) = 256 := sorry
/-- Two lambdas that differ only in binder name and binder information. -/
def lamX : ExprM Nat := .lam ["x"] (.sort 0) (.bvar 0) .default
def lamY : ExprM Nat := .lam ["y"] (.sort 0) (.bvar 0) .implicit

/-- `is_equal` identifies them and `is_bi_equal` does not, for every admissible oracle. -/
theorem binder_examples (O : EqOracles Nat) (he : EqpSound O.eqp) (hc : HitSound O.hit)
    (h0 : HashSound false O.hs) (h1 : HashSound true O.hs) :
    (eqApply false O [] true lamX lamY).1 = true ∧ (eqApply true O [] true lamX lamY).1 = false := sorry
/-- The cache hypothesis is needed: a cache that hits on a pair it never held makes `apply`
answer true on different terms. -/
theorem badCache :
    let O : EqOracles Nat := ⟨fun _ => 0, fun _ _ => false, fun _ _ => true, fun _ _ _ => true⟩
    (eqApply true O [] true (.mdata [] (.mdata [] (.bvar 0))) (.mdata [] (.mdata [] (.bvar 1)))).1
      = true := sorry
end Examples

end Formalization.Kernel.ExprData
