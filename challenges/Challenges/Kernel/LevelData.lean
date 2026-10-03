/-
Challenge for Formalization/Kernel/LevelData.lean (draft node for the cached level data, level
equality and the level order).

Written by hand: the mirrors of `lean_level_mk_data` and the `Level.Data` accessors, the computed
field `data` (src/Lean/Level.lean at 470d5ce), `operator==`, `is_lt` and its list version,
`mk_max` and `mk_imax` as the C++ reads them (src/kernel/level.cpp at 470d5ce), and the claims.
All definitions are compared in full by comparator, none is a hole (see
Challenges/Kernel/Level.lean). The derived `DecidableEq` instance of `LevelM` is derived here as
in the solution.
-/
import Challenges.Kernel.LevelInst

namespace Formalization.Kernel.LevelData

open Formalization.Kernel.Level (Level eval isNotZero)
open Formalization.Kernel.LevelGeq (isExplicit toOffset mkMax2 mkImax kindIdx)
open Formalization.Kernel.LevelInst (hasParam instantiate HpSound EqpSound substAssign)

/-- `Level` of src/Lean/Level.lean, constructors in the `level_kind` order; names are `Nat`. -/
inductive LevelM where
  | zero
  | succ (l : LevelM)
  | max (a b : LevelM)
  | imax (a b : LevelM)
  | param (n : Nat)
  | mvar (n : Nat)
  deriving DecidableEq, Repr

/-- `kind()`: the constructor tag, `level_kind { Zero, Succ, Max, IMax, Param, MVar }`. -/
def kindM : LevelM → Nat
  | .zero => 0
  | .succ _ => 1
  | .max .. => 2
  | .imax .. => 3
  | .param _ => 4
  | .mvar _ => 5

/-- The metavariable-free levels of the earlier files. -/
def ofLevel : Level → LevelM
  | .zero => .zero
  | .succ l => .succ (ofLevel l)
  | .max a b => .max (ofLevel a) (ofLevel b)
  | .imax a b => .imax (ofLevel a) (ofLevel b)
  | .param n => .param n

/-- `1 << 32`. -/
def b32 : Nat := 4294967296
/-- `1 << 33`. -/
def b33 : Nat := 8589934592
/-- `1 << 40`. -/
def b40 : Nat := 1099511627776
/-- The largest depth `lean_level_mk_data` accepts. -/
def maxDepth : Nat := 16777215

/-- `1 << 33`. -/
def b33 : Nat := 8589934592
/-- `1 << 40`. -/
def b40 : Nat := 1099511627776
/-- The largest depth `lean_level_mk_data` accepts. -/
def maxDepth : Nat := 16777215

/-- `1 << 40`. -/
def b40 : Nat := 1099511627776
/-- The largest depth `lean_level_mk_data` accepts. -/
def maxDepth : Nat := 16777215

/-- The largest depth `lean_level_mk_data` accepts. -/
def maxDepth : Nat := 16777215

/-- `lean_level_mk_data(h, depth, hasMVar, hasParam)` once its depth check has passed:
`(uint32_t) h + (hasMVar << 32) + (hasParam << 33) + (depth << 40)`. -/
def mkData (h d : Nat) (m p : Bool) : Nat :=
  h % b32 + m.toNat * b32 + p.toNat * b33 + d * b40

/-- `Level.Data.hash`: `c.toUInt32.toUInt64`. -/
def dHash (c : Nat) : Nat := c % b32
/-- `Level.Data.depth`: `(c.shiftRight 40).toUInt32`. -/
def dDepth (c : Nat) : Nat := c / b40 % b32
/-- `Level.Data.hasMVar`: `((c.shiftRight 32).land 1) == 1`. -/
def dHasMVar (c : Nat) : Bool := c / b32 % 2 == 1
/-- `Level.Data.hasParam`: `((c.shiftRight 33).land 1) == 1`. -/
def dHasParam (c : Nat) : Bool := c / b33 % 2 == 1

/-- `Level.Data.depth`: `(c.shiftRight 40).toUInt32`. -/
def dDepth (c : Nat) : Nat := c / b40 % b32
/-- `Level.Data.hasMVar`: `((c.shiftRight 32).land 1) == 1`. -/
def dHasMVar (c : Nat) : Bool := c / b32 % 2 == 1
/-- `Level.Data.hasParam`: `((c.shiftRight 33).land 1) == 1`. -/
def dHasParam (c : Nat) : Bool := c / b33 % 2 == 1

/-- `Level.Data.hasMVar`: `((c.shiftRight 32).land 1) == 1`. -/
def dHasMVar (c : Nat) : Bool := c / b32 % 2 == 1
/-- `Level.Data.hasParam`: `((c.shiftRight 33).land 1) == 1`. -/
def dHasParam (c : Nat) : Bool := c / b33 % 2 == 1

/-- `Level.Data.hasParam`: `((c.shiftRight 33).land 1) == 1`. -/
def dHasParam (c : Nat) : Bool := c / b33 % 2 == 1

section Data
variable (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)

/-- The computed field `Level.data` (src/Lean/Level.lean). `mix` is `mixHash`, `hn` the hash of a
parameter name, `hm` the hash of a metavariable id. -/
def data : LevelM → Nat
  | .zero => mkData 2221 0 false false
  | .mvar n => mkData (mix 2237 (hm n)) 0 true false
  | .param n => mkData (mix 2239 (hn n)) 0 false true
  | .succ u => mkData (mix 2243 (dHash (data u))) (dDepth (data u) + 1) (dHasMVar (data u))
      (dHasParam (data u))
  | .max u v => mkData (mix 2251 (mix (dHash (data u)) (dHash (data v))))
      (Nat.max (dDepth (data u)) (dDepth (data v)) + 1)
      (dHasMVar (data u) || dHasMVar (data v)) (dHasParam (data u) || dHasParam (data v))
  | .imax u v => mkData (mix 2267 (mix (dHash (data u)) (dHash (data v))))
      (Nat.max (dDepth (data u)) (dDepth (data v)) + 1)
      (dHasMVar (data u) || dHasMVar (data v)) (dHasParam (data u) || dHasParam (data v))

/-- The `depth` argument each constructor passes to `lean_level_mk_data`. -/
def depthArg : LevelM → Nat
  | .zero | .param _ | .mvar _ => 0
  | .succ u => dDepth (data mix hn hm u) + 1
  | .max u v | .imax u v => Nat.max (dDepth (data mix hn hm u)) (dDepth (data mix hn hm v)) + 1

/-- Building the level aborts: some constructor's depth argument exceeds `maxDepth`. -/
def Panics : LevelM → Prop
  | .zero | .param _ | .mvar _ => False
  | .succ u => Panics u ∨ maxDepth < depthArg mix hn hm (.succ u)
  | .max u v => Panics u ∨ Panics v ∨ maxDepth < depthArg mix hn hm (.max u v)
  | .imax u v => Panics u ∨ Panics v ∨ maxDepth < depthArg mix hn hm (.imax u v)

end Data

/-- Structural depth. -/
def sdepth : LevelM → Nat
  | .zero | .param _ | .mvar _ => 0
  | .succ u => sdepth u + 1
  | .max u v | .imax u v => Nat.max (sdepth u) (sdepth v) + 1

/-- A parameter occurs. -/
def occParam : LevelM → Bool
  | .zero | .mvar _ => false
  | .param _ => true
  | .succ u => occParam u
  | .max u v | .imax u v => occParam u || occParam v

/-- A metavariable occurs. -/
def occMVar : LevelM → Bool
  | .zero | .param _ => false
  | .mvar _ => true
  | .succ u => occMVar u
  | .max u v | .imax u v => occMVar u || occMVar v

/-- The parameter names of a level. -/
def params : LevelM → List Nat
  | .zero | .mvar _ => []
  | .param n => [n]
  | .succ u => params u
  | .max u v | .imax u v => params u ++ params v

section Eq
variable (hs ds : LevelM → Nat) (eqp : LevelM → LevelM → Bool)

/-- `operator==(l1, l2)`: different kinds, then different hashes, answer false; pointer equality
answers true; then `zero` is equal, names are compared, and for the other kinds different depths
answer false before the children are compared. `hs` is the cached hash, `ds` the cached depth
(`get_depth`), `eqp` is `is_eqp`. -/
def levelEq (a b : LevelM) : Bool :=
  if kindM a != kindM b then false
  else if hs a != hs b then false
  else if eqp a b then true
  else
    match a, b with
    | .zero, .zero => true
    | .param n, .param m => n == m
    | .mvar n, .mvar m => n == m
    | .succ x, .succ y => if ds (.succ x) != ds (.succ y) then false else levelEq x y
    | .max x1 x2, .max y1 y2 =>
      if ds (.max x1 x2) != ds (.max y1 y2) then false else levelEq x1 y1 && levelEq x2 y2
    | .imax x1 x2, .imax y1 y2 =>
      if ds (.imax x1 x2) != ds (.imax y1 y2) then false else levelEq x1 y1 && levelEq x2 y2
    | _, _ => false
termination_by structural a

end Eq

/-- Pointer equality implies structural equality. -/
def EqpSoundM (eqp : LevelM → LevelM → Bool) : Prop := ∀ a b, eqp a b = true → a = b

section Kernel
variable (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)

/-- `hash(l)`: the cached hash. -/
def hashK (l : LevelM) : Nat := dHash (data mix hn hm l)

/-- `get_depth(l)`: the cached depth. -/
def depthK (l : LevelM) : Nat := dDepth (data mix hn hm l)

/-- `operator==` on the cached data. -/
def eqK (eqp : LevelM → LevelM → Bool) : LevelM → LevelM → Bool :=
  levelEq (hashK mix hn hm) (depthK mix hn hm) eqp

/-- The kernel's `has_param` on the levels of the earlier files. -/
def hpK (l : Level) : Bool := dHasParam (data mix hn hm (ofLevel l))

end Kernel

/-- `is_max(l) && (max_lhs(l) == m || max_rhs(l) == m)`. -/
def isMaxWithC (eq : Level → Level → Bool) (l m : Level) : Bool :=
  match l with
  | .max a b => eq a m || eq b m
  | _ => false

/-- `mk_max(l1, l2)` as written: `get_depth` on two explicit levels, `operator==`, and `is_zero`
as a kind test. `mkMax2` (LevelGeq.lean) reads the offset where this reads the depth. -/
def mkMaxC (dep : Level → Nat) (eq : Level → Level → Bool) (l1 l2 : Level) : Level :=
  if isExplicit l1 && isExplicit l2 then
    if dep l1 ≥ dep l2 then l1 else l2
  else if eq l1 l2 then l1
  else if kindIdx l1 == 0 then l2
  else if kindIdx l2 == 0 then l1
  else if isMaxWithC eq l2 l1 then l2
  else if isMaxWithC eq l1 l2 then l1
  else if eq (toOffset l1).1 (toOffset l2).1 then
    if (toOffset l1).2 > (toOffset l2).2 then l1 else l2
  else .max l1 l2

/-- `mk_imax(l1, l2)` as written; `is_one(l1)` is `l1 == mk_level_one()`. -/
def mkImaxC (dep : Level → Nat) (eq : Level → Level → Bool) (l1 l2 : Level) : Level :=
  if isNotZero l2 then mkMaxC dep eq l1 l2
  else if kindIdx l2 == 0 then l2
  else if kindIdx l1 == 0 || eq l1 (.succ .zero) then l2
  else if eq l1 l2 then l1
  else .imax l1 l2

section Lt
variable (useHash : Bool) (hs ds : LevelM → Nat) (eqp eq : LevelM → LevelM → Bool)

/-- `is_lt(a, b, use_hash)`: pointer equality answers false; then depth, kind and (with
`use_hash`) hash decide; equal levels answer false; then names, or the children left to right.
`eq` is `operator==`. -/
def isLt (a b : LevelM) : Bool :=
  if eqp a b then false
  else if ds a < ds b then true
  else if ds b < ds a then false
  else if kindM a != kindM b then decide (kindM a < kindM b)
  else if useHash && decide (hs a < hs b) then true
  else if useHash && decide (hs b < hs a) then false
  else if eq a b then false
  else
    match a, b with
    | .param n, .param m => decide (n < m)
    | .mvar n, .mvar m => decide (n < m)
    | .max a1 a2, .max b1 b2 => if !eq a1 b1 then isLt a1 b1 else isLt a2 b2
    | .imax a1 a2, .imax b1 b2 => if !eq a1 b1 then isLt a1 b1 else isLt a2 b2
    | .succ x, .succ y => isLt x y
    | _, _ => false
termination_by structural a

/-- `is_lt(as, bs, use_hash)` on lists of levels. -/
def isLtList (as bs : List LevelM) : Bool :=
  match as, bs with
  | [], bs => !bs.isEmpty
  | _ :: _, [] => false
  | a :: as, b :: bs => if eq a b then isLtList as bs else isLt useHash hs ds eqp eq a b

end Lt

/-! The claims. -/

theorem dHash_mkData (h d : Nat) (m p : Bool) : dHash (mkData h d m p) = h % b32 := sorry

theorem dHasMVar_mkData (h d : Nat) (m p : Bool) : dHasMVar (mkData h d m p) = m := sorry

theorem dHasParam_mkData (h d : Nat) (m p : Bool) : dHasParam (mkData h d m p) = p := sorry

theorem dDepth_mkData (h : Nat) {d : Nat} (m p : Bool) (hd : d < b32) :
    dDepth (mkData h d m p) = d := sorry

theorem mkData_lt (h : Nat) {d : Nat} (m p : Bool) (hd : d ≤ maxDepth) :
    mkData h d m p < b40 * 16777216 := sorry

section Exact
variable (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)

theorem hasParam_data : ∀ l, dHasParam (data mix hn hm l) = occParam l := sorry

theorem hasMVar_data : ∀ l, dHasMVar (data mix hn hm l) = occMVar l := sorry

theorem occParam_iff : ∀ l, occParam l = true ↔ ∃ n, n ∈ params l := sorry

theorem depth_data : ∀ l, sdepth l ≤ maxDepth → dDepth (data mix hn hm l) = sdepth l := sorry

theorem panics_iff (l : LevelM) : ¬ Panics mix hn hm l ↔ sdepth l ≤ maxDepth := sorry

theorem ne_of_hash_ne {a b : LevelM} (h : dHash (data mix hn hm a) ≠ dHash (data mix hn hm b)) :
    a ≠ b := sorry

theorem ne_of_depth_ne {a b : LevelM}
    (h : dDepth (data mix hn hm a) ≠ dDepth (data mix hn hm b)) : a ≠ b := sorry

end Exact

theorem levelEq_iff {hs ds : LevelM → Nat} {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp)
    (a b : LevelM) : levelEq hs ds eqp a b = true ↔ a = b := sorry

section Kernel
variable (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)

theorem hpK_eq : hpK mix hn hm = hasParam := sorry

theorem hpK_sound : HpSound (hpK mix hn hm) := sorry

theorem eval_instantiate_data {eqp : Level → Level → Bool} (he : EqpSound eqp) (σ : Nat → Nat)
    (ps : List Nat) (ls : List Level) (l : Level) :
    eval σ (instantiate (hpK mix hn hm) eqp ps ls l) = eval (substAssign σ ps ls) l := sorry

theorem eqK_iff {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) (a b : LevelM) :
    eqK mix hn hm eqp a b = true ↔ a = b := sorry

theorem eqK_ofLevel {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) (a b : Level) :
    eqK mix hn hm eqp (ofLevel a) (ofLevel b) = (a == b) := sorry

end Kernel

section Kernel
variable (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)

theorem mkMaxC_kernel {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) {l1 l2 : Level}
    (h1 : sdepth (ofLevel l1) ≤ maxDepth) (h2 : sdepth (ofLevel l2) ≤ maxDepth) :
    mkMaxC (fun l => depthK mix hn hm (ofLevel l))
      (fun a b => eqK mix hn hm eqp (ofLevel a) (ofLevel b)) l1 l2 = mkMax2 l1 l2 := sorry

theorem mkImaxC_kernel {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) {l1 l2 : Level}
    (h1 : sdepth (ofLevel l1) ≤ maxDepth) (h2 : sdepth (ofLevel l2) ≤ maxDepth) :
    mkImaxC (fun l => depthK mix hn hm (ofLevel l))
      (fun a b => eqK mix hn hm eqp (ofLevel a) (ofLevel b)) l1 l2 = mkImax l1 l2 := sorry

end Kernel

section LtProofs
variable {useHash : Bool} {hs ds : LevelM → Nat} {eqp eq : LevelM → LevelM → Bool}

theorem isLt_irrefl (heq : ∀ a b, eq a b = true ↔ a = b) (a : LevelM) :
    isLt useHash hs ds eqp eq a a = false := sorry

theorem isLt_trans (he : EqpSoundM eqp) (heq : ∀ a b, eq a b = true ↔ a = b) {a b c : LevelM} :
    isLt useHash hs ds eqp eq a b = true → isLt useHash hs ds eqp eq b c = true →
      isLt useHash hs ds eqp eq a c = true := sorry

theorem isLt_total (he : EqpSoundM eqp) (heq : ∀ a b, eq a b = true ↔ a = b) {a b : LevelM} :
    isLt useHash hs ds eqp eq a b = false → isLt useHash hs ds eqp eq b a = false → a = b := sorry

theorem isLtList_irrefl (he : EqpSoundM eqp) (heq : ∀ a b, eq a b = true ↔ a = b)
    (as : List LevelM) : isLtList useHash hs ds eqp eq as as = false := sorry

theorem isLtList_trans (he : EqpSoundM eqp) (heq : ∀ a b, eq a b = true ↔ a = b)
    {as bs cs : List LevelM} :
    isLtList useHash hs ds eqp eq as bs = true → isLtList useHash hs ds eqp eq bs cs = true →
      isLtList useHash hs ds eqp eq as cs = true := sorry

theorem isLtList_total (he : EqpSoundM eqp) (heq : ∀ a b, eq a b = true ↔ a = b)
    {as bs : List LevelM} :
    isLtList useHash hs ds eqp eq as bs = false → isLtList useHash hs ds eqp eq bs as = false →
      as = bs := sorry

end LtProofs

section Kernel
variable (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)

theorem isLtK_strictTotal (useHash : Bool) {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) :
    let lt := isLt useHash (hashK mix hn hm) (depthK mix hn hm) eqp (eqK mix hn hm eqp)
    (∀ a, lt a a = false) ∧
    (∀ a b c, lt a b = true → lt b c = true → lt a c = true) ∧
    (∀ a b, lt a b = false → lt b a = false → a = b) := sorry

end Kernel

end Formalization.Kernel.LevelData
