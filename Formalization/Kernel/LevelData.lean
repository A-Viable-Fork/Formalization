/-
Cached level data, level equality and the level order of the Lean 4 kernel, at 470d5ce.

The kernel reads four cached fields of a level: its hash, its depth, and the `has_param` and
`has_mvar` flags (src/kernel/level.cpp, `lean_level_hash`, `lean_level_depth`,
`lean_level_has_param`, `lean_level_has_mvar`). They are not computed by the C++. `Level` is the
Lean inductive of src/Lean/Level.lean, whose computed field `data` is set by every constructor,
and the C++ builds levels only through the exported constructors (`lean_level_mk_succ` and the
rest). The field is one 64-bit word packed by the C++ function `lean_level_mk_data`: the low 32
bits of the hash, `hasMVar` at bit 32, `hasParam` at bit 33, the depth from bit 40, and a panic
when the depth exceeds 16777215. The mirror:

* `mkData` and the accessors `dHash`, `dDepth`, `dHasMVar`, `dHasParam` (shifts as products by
  the literals `b32 = 2^32`, `b33 = 2^33`, `b40 = 2^40`); `data`, the computed field, with the
  name hashes and `mixHash` as parameters.
* `levelEq`: `operator==` with its kind, hash, pointer and depth shortcuts.
* `isLt`: `is_lt(l1, l2, use_hash)`, and `isLtList` for `is_lt` on lists of levels.

What is proved:

1. The packing is lossless (`dHash_mkData`, `dHasMVar_mkData`, `dHasParam_mkData`,
   `dDepth_mkData`) and fits in 64 bits (`mkData_lt`).
2. The flags are exact for every level (`hasParam_data`, `hasMVar_data`): the cached `has_param`
   is true iff a parameter occurs (`occParam_iff`). The depth is exact below the panic bound
   (`depth_data`), and the construction panics iff the structural depth exceeds it
   (`panics_iff`).
3. `operator==` is structural equality for every hash and depth function and every sound pointer
   test (`levelEq_iff`); unequal cached hashes or depths imply unequal levels (`ne_of_hash_ne`,
   `ne_of_depth_ne`).
4. `is_lt` is a strict total order for both values of `use_hash`, for every hash and depth
   function (`isLt_irrefl`, `isLt_trans`, `isLt_total`), and so is its list version
   (`isLtList_irrefl`, `isLtList_trans`, `isLtList_total`). No function in src/kernel calls
   `is_lt` at the pin.
5. Where earlier files assumed these facts: the real flag satisfies `HpSound`
   (`hpK_sound`), so `eval_instantiate` holds with no flag hypothesis (`eval_instantiate_data`);
   every `==` on levels in the mirrors is `operator==` (`eqK_ofLevel`); and `mk_max`, which reads
   `get_depth` where the mirror `mkMax2` reads the offset, is `mkMax2` (`mkMaxC_kernel`), as is
   `mk_imax` (`mkImaxC_kernel`).

Scope. Parameter and metavariable names are `Nat`, with `==` and `<` on them exact and a strict
total order (the C++ uses `name::operator==` and `name::operator<`). `mixHash` and the name
hashes are arbitrary functions: no claim depends on them. Pointer equality is an oracle that only
says true on equal levels. What is proved is the mirror; its faithfulness rests on reading the
receipted source and on tests/LevelDataDiff.lean, which compares the packed word and
`operator==` of the compiled code with the mirror.

Crux record (CONTRACT.md). Hard step: transitivity of `is_lt`, a recursive comparison that mixes
depth, kind, hash, names and structure. Disposition: bypassed, as for `is_norm_lt` in
LevelGeq.lean: `isLt` is shown equal to lexicographic order on a prefix-free code (`isLt_iff`),
and the laws are inherited. Second hard step: the shortcuts of `operator==`. Disposition:
pre-empted by choice of object; the hash and depth are functions of the level (the computed
field), so a shortcut can only answer false on unequal levels, whatever the hash function is.
That they are functions of the level, and not stale words in a mutated object, is the modelling
assumption: Lean objects are immutable and the field is written only by the constructor.
-/
import Formalization.Kernel.LevelInst

namespace Formalization.Kernel.LevelData

open Formalization.Kernel.Level (Level eval isNotZero le_nmax_left le_nmax_right)
open Formalization.Kernel.LevelGeq (NLex nlex_cons_iff nlex_irrefl nlex_trans nlex_append_left
  nlex_append_of_incomparable nlex_trichotomy nlex_singleton not_nlex_nil nlex_nil_cons
  isExplicit toOffset mkMax2 mkImax isMaxWith kindIdx)
open Formalization.Kernel.LevelInst (hasParam instantiate HpSound EqpSound substAssign
  eval_instantiate)

/-! ## Levels with metavariables -/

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

theorem ofLevel_inj : ∀ {a b : Level}, ofLevel a = ofLevel b → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => by
      simp only [ofLevel, LevelM.succ.injEq] at h; rw [ofLevel_inj h]
  | .max a1 a2, .max b1 b2, h => by
      simp only [ofLevel, LevelM.max.injEq] at h; rw [ofLevel_inj h.1, ofLevel_inj h.2]
  | .imax a1 a2, .imax b1 b2, h => by
      simp only [ofLevel, LevelM.imax.injEq] at h; rw [ofLevel_inj h.1, ofLevel_inj h.2]
  | .param n, .param m, h => by simp only [ofLevel, LevelM.param.injEq] at h; rw [h]
  | .zero, .succ _, h | .zero, .max .., h | .zero, .imax .., h | .zero, .param _, h
  | .succ _, .zero, h | .succ _, .max .., h | .succ _, .imax .., h | .succ _, .param _, h
  | .max .., .zero, h | .max .., .succ _, h | .max .., .imax .., h | .max .., .param _, h
  | .imax .., .zero, h | .imax .., .succ _, h | .imax .., .max .., h | .imax .., .param _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max .., h | .param _, .imax .., h => by
      simp [ofLevel] at h

/-! ## The packed word: `lean_level_mk_data` and the `Level.Data` accessors -/

/-- `1 << 32`. -/
def b32 : Nat := 4294967296
/-- `1 << 33`. -/
def b33 : Nat := 8589934592
/-- `1 << 40`. -/
def b40 : Nat := 1099511627776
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

theorem b32_pos : 0 < b32 := Nat.zero_lt_succ _
theorem b33_eq : b33 = b32 * 2 := rfl
theorem b40_eq : b40 = b32 * 256 := rfl
theorem maxDepth_lt_b32 : maxDepth < b32 := Nat.lt_of_sub_eq_succ rfl

theorem divmod_low {a W : Nat} (r : Nat) (hW : 0 < W) (ha : a < W) :
    (a + W * r) % W = a ∧ (a + W * r) / W = r := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem toNat_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem toNat_beq_one (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl

theorem mkData_eq (h d : Nat) (m p : Bool) :
    mkData h d m p = h % b32 + b32 * (m.toNat + 2 * (p.toNat + 128 * d)) := by
  unfold mkData
  rw [b33_eq, b40_eq]
  simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem mkData_div (h d : Nat) (m p : Bool) :
    mkData h d m p / b32 = m.toNat + 2 * (p.toNat + 128 * d) := by
  rw [mkData_eq]; exact (divmod_low _ b32_pos (Nat.mod_lt _ b32_pos)).2

theorem dHash_mkData (h d : Nat) (m p : Bool) : dHash (mkData h d m p) = h % b32 := by
  unfold dHash; rw [mkData_eq]; exact (divmod_low _ b32_pos (Nat.mod_lt _ b32_pos)).1

theorem dHasMVar_mkData (h d : Nat) (m p : Bool) : dHasMVar (mkData h d m p) = m := by
  unfold dHasMVar
  rw [mkData_div, (divmod_low _ (Nat.zero_lt_succ 1) (toNat_lt_two m)).1, toNat_beq_one]

theorem dHasParam_mkData (h d : Nat) (m p : Bool) : dHasParam (mkData h d m p) = p := by
  unfold dHasParam
  rw [b33_eq, ← Nat.div_div_eq_div_mul, mkData_div,
    (divmod_low _ (Nat.zero_lt_succ 1) (toNat_lt_two m)).2,
    show 128 * d = 2 * (64 * d) from Nat.mul_assoc 2 64 d,
    (divmod_low _ (Nat.zero_lt_succ 1) (toNat_lt_two p)).1, toNat_beq_one]

theorem small_lt_256 (m p : Bool) : m.toNat + 2 * p.toNat < 256 := by
  cases m <;> cases p <;> decide

theorem dDepth_mkData (h : Nat) {d : Nat} (m p : Bool) (hd : d < b32) :
    dDepth (mkData h d m p) = d := by
  unfold dDepth
  rw [b40_eq, ← Nat.div_div_eq_div_mul, mkData_div,
    show m.toNat + 2 * (p.toNat + 128 * d) = (m.toNat + 2 * p.toNat) + 256 * d by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc],
    (divmod_low _ (Nat.zero_lt_succ 255) (small_lt_256 m p)).2, Nat.mod_eq_of_lt hd]

/-- With the depth check passed, the word fits in 64 bits (`b40 * 16777216 = 2^64`), so the
C++ additions do not wrap. -/
theorem mkData_lt (h : Nat) {d : Nat} (m p : Bool) (hd : d ≤ maxDepth) :
    mkData h d m p < b40 * 16777216 := by
  have e : mkData h d m p = (h % b32 + b32 * (m.toNat + 2 * p.toNat)) + b40 * d := by
    rw [mkData_eq, b40_eq, Nat.mul_assoc]
    simp only [Nat.mul_add, Nat.add_assoc]
    rw [← Nat.mul_assoc 2 128 d]
  have low : h % b32 + b32 * (m.toNat + 2 * p.toNat) < b40 := by
    have h1 : m.toNat + 2 * p.toNat + 1 ≤ 256 := small_lt_256 m p
    calc h % b32 + b32 * (m.toNat + 2 * p.toNat) < b32 + b32 * (m.toNat + 2 * p.toNat) :=
          Nat.add_lt_add_right (Nat.mod_lt _ b32_pos) _
      _ = b32 * (m.toNat + 2 * p.toNat) + b32 * 1 := by rw [Nat.mul_one, Nat.add_comm]
      _ = b32 * (m.toNat + 2 * p.toNat + 1) := (Nat.mul_add _ _ _).symm
      _ ≤ b32 * 256 := Nat.mul_le_mul_left _ h1
      _ = b40 := rfl
  rw [e]
  calc (h % b32 + b32 * (m.toNat + 2 * p.toNat)) + b40 * d < b40 + b40 * d :=
        Nat.add_lt_add_right low _
    _ = b40 * d + b40 * 1 := by rw [Nat.mul_one, Nat.add_comm]
    _ = b40 * (d + 1) := (Nat.mul_add _ _ _).symm
    _ ≤ b40 * 16777216 := Nat.mul_le_mul_left _ (Nat.succ_le_succ hd)

/-! ## The computed field `data` -/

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

section Exact
variable (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)

/-- The cached `has_param` flag is exact, for every level and every hash function. -/
theorem hasParam_data : ∀ l, dHasParam (data mix hn hm l) = occParam l
  | .zero | .param _ | .mvar _ => by simp only [data, dHasParam_mkData, occParam]
  | .succ u => by simp only [data, dHasParam_mkData, occParam, hasParam_data u]
  | .max u v | .imax u v => by
      simp only [data, dHasParam_mkData, occParam, hasParam_data u, hasParam_data v]

/-- The cached `has_mvar` flag is exact. -/
theorem hasMVar_data : ∀ l, dHasMVar (data mix hn hm l) = occMVar l
  | .zero | .param _ | .mvar _ => by simp only [data, dHasMVar_mkData, occMVar]
  | .succ u => by simp only [data, dHasMVar_mkData, occMVar, hasMVar_data u]
  | .max u v | .imax u v => by
      simp only [data, dHasMVar_mkData, occMVar, hasMVar_data u, hasMVar_data v]

/-- `has_param` is true iff a parameter occurs. -/
theorem occParam_iff : ∀ l, occParam l = true ↔ ∃ n, n ∈ params l
  | .zero | .mvar _ => by simp [occParam, params]
  | .param _ => by simp [occParam, params]
  | .succ u => by simp only [occParam, params, occParam_iff u]
  | .max u v | .imax u v => by
      simp only [occParam, params, Bool.or_eq_true, occParam_iff u, occParam_iff v,
        List.mem_append, exists_or]

theorem le_maxDepth_of_max {a b : Nat} (h : Nat.max a b + 1 ≤ maxDepth) :
    a ≤ maxDepth ∧ b ≤ maxDepth :=
  ⟨Nat.le_trans (le_nmax_left a b) (Nat.le_of_succ_le h),
   Nat.le_trans (le_nmax_right a b) (Nat.le_of_succ_le h)⟩

/-- Below the panic bound the cached depth is the structural depth. -/
theorem depth_data : ∀ l, sdepth l ≤ maxDepth → dDepth (data mix hn hm l) = sdepth l
  | .zero, _ | .param _, _ | .mvar _, _ => by
      simp only [data, sdepth]; exact dDepth_mkData _ _ _ b32_pos
  | .succ u, h => by
      have hu := depth_data u (Nat.le_of_succ_le h)
      simp only [data, sdepth] at h ⊢
      rw [hu]; exact dDepth_mkData _ _ _ (Nat.lt_of_le_of_lt h maxDepth_lt_b32)
  | .max u v, h | .imax u v, h => by
      simp only [sdepth] at h
      have ⟨h1, h2⟩ := le_maxDepth_of_max h
      simp only [data, sdepth]
      rw [depth_data u h1, depth_data v h2]
      exact dDepth_mkData _ _ _ (Nat.lt_of_le_of_lt h maxDepth_lt_b32)

theorem sdepth_le_of_not_panics : ∀ l, ¬ Panics mix hn hm l → sdepth l ≤ maxDepth
  | .zero, _ | .param _, _ | .mvar _, _ => Nat.zero_le _
  | .succ u, h => by
      simp only [Panics, not_or, Nat.not_lt] at h
      have hu := sdepth_le_of_not_panics u h.1
      simp only [depthArg, depth_data mix hn hm u hu] at h
      exact h.2
  | .max u v, h | .imax u v, h => by
      simp only [Panics, not_or, Nat.not_lt] at h
      have hu := sdepth_le_of_not_panics u h.1
      have hv := sdepth_le_of_not_panics v h.2.1
      simp only [depthArg, depth_data mix hn hm u hu, depth_data mix hn hm v hv] at h
      exact h.2.2

theorem not_panics_of_sdepth_le : ∀ l, sdepth l ≤ maxDepth → ¬ Panics mix hn hm l
  | .zero, _ | .param _, _ | .mvar _, _ => fun h => h
  | .succ u, h => by
      simp only [sdepth] at h
      have hu : sdepth u ≤ maxDepth := Nat.le_of_succ_le h
      simp only [Panics, not_or, Nat.not_lt, depthArg, depth_data mix hn hm u hu]
      exact ⟨not_panics_of_sdepth_le u hu, h⟩
  | .max u v, h | .imax u v, h => by
      simp only [sdepth] at h
      have ⟨hu, hv⟩ := le_maxDepth_of_max h
      simp only [Panics, not_or, Nat.not_lt, depthArg, depth_data mix hn hm u hu,
        depth_data mix hn hm v hv]
      exact ⟨not_panics_of_sdepth_le u hu, not_panics_of_sdepth_le v hv, h⟩

/-- A level can be built without aborting iff its structural depth is at most 16777215. -/
theorem panics_iff (l : LevelM) : ¬ Panics mix hn hm l ↔ sdepth l ≤ maxDepth :=
  ⟨sdepth_le_of_not_panics mix hn hm l, not_panics_of_sdepth_le mix hn hm l⟩

/-- The hash shortcut: levels with different cached hashes are different. -/
theorem ne_of_hash_ne {a b : LevelM} (h : dHash (data mix hn hm a) ≠ dHash (data mix hn hm b)) :
    a ≠ b := fun e => h (e ▸ rfl)

/-- The depth shortcut. -/
theorem ne_of_depth_ne {a b : LevelM}
    (h : dDepth (data mix hn hm a) ≠ dDepth (data mix hn hm b)) : a ≠ b := fun e => h (e ▸ rfl)

end Exact


/-! ## `operator==` -/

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

theorem levelEq_eq {hs ds : LevelM → Nat} {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) :
    ∀ a b, levelEq hs ds eqp a b = decide (a = b) := by
  have ne : ∀ {a b}, a ≠ b → eqp a b = false := fun hab =>
    Bool.eq_false_iff.2 (fun h => hab (he _ _ h))
  intro a
  induction a with
  | zero => intro b; cases b <;> simp [levelEq, kindM]
  | param n =>
    intro b; by_cases hab : LevelM.param n = b
    · subst hab; simp [levelEq]
    · cases b <;> simp_all [levelEq, kindM, ne hab]
  | mvar n =>
    intro b; by_cases hab : LevelM.mvar n = b
    · subst hab; simp [levelEq]
    · cases b <;> simp_all [levelEq, kindM, ne hab]
  | succ x ih =>
    intro b; by_cases hab : LevelM.succ x = b
    · subst hab; simp [levelEq, ih]
    · cases b <;> simp_all [levelEq, kindM, ne hab]
  | max x1 x2 ih1 ih2 =>
    intro b; by_cases hab : LevelM.max x1 x2 = b
    · subst hab; simp [levelEq, ih1, ih2]
    · cases b <;> simp_all [levelEq, kindM, ne hab]
      rename_i a _; by_cases h1 : x1 = a <;> simp_all
  | imax x1 x2 ih1 ih2 =>
    intro b; by_cases hab : LevelM.imax x1 x2 = b
    · subst hab; simp [levelEq, ih1, ih2]
    · cases b <;> simp_all [levelEq, kindM, ne hab]
      rename_i a _; by_cases h1 : x1 = a <;> simp_all

/-- `operator==` is structural equality, for every hash and depth function and every sound
pointer test. -/
theorem levelEq_iff {hs ds : LevelM → Nat} {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp)
    (a b : LevelM) : levelEq hs ds eqp a b = true ↔ a = b := by
  rw [levelEq_eq he]; exact decide_eq_true_iff

/-! ## The kernel's instances, and where the earlier files assumed them -/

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

theorem occParam_ofLevel : ∀ l, occParam (ofLevel l) = hasParam l
  | .zero | .param _ => rfl
  | .succ l => by simp only [ofLevel, occParam, hasParam, occParam_ofLevel l]
  | .max a b | .imax a b => by
      simp only [ofLevel, occParam, hasParam, occParam_ofLevel a, occParam_ofLevel b]

/-- The cached flag is the exact `hasParam` of LevelInst.lean. -/
theorem hpK_eq : hpK mix hn hm = hasParam :=
  funext fun l => by rw [hpK, hasParam_data, occParam_ofLevel]

/-- The flag oracle of LevelInst.lean is discharged for the real flag. -/
theorem hpK_sound : HpSound (hpK mix hn hm) := by
  rw [hpK_eq]; exact fun _ h => h

/-- The substitution lemma with the kernel's `has_param`: no flag hypothesis. -/
theorem eval_instantiate_data {eqp : Level → Level → Bool} (he : EqpSound eqp) (σ : Nat → Nat)
    (ps : List Nat) (ls : List Level) (l : Level) :
    eval σ (instantiate (hpK mix hn hm) eqp ps ls l) = eval (substAssign σ ps ls) l :=
  eval_instantiate (hpK_sound mix hn hm) he σ ps ls l

/-- With the kernel's flag, `instantiate` is the mirror with the exact flag. -/
theorem instantiate_hpK (eqp : Level → Level → Bool) (ps : List Nat) (ls : List Level) :
    instantiate (hpK mix hn hm) eqp ps ls = instantiate hasParam eqp ps ls := by
  rw [hpK_eq]

/-- `operator==` with the cached data is structural equality. -/
theorem eqK_iff {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) (a b : LevelM) :
    eqK mix hn hm eqp a b = true ↔ a = b :=
  levelEq_iff he a b

/-- Every `==` on levels in the mirrors of Level.lean, LevelGeq.lean, LevelNormalize.lean and
LevelInst.lean is the kernel's `operator==`. -/
theorem eqK_ofLevel {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) (a b : Level) :
    eqK mix hn hm eqp (ofLevel a) (ofLevel b) = (a == b) := by
  rw [eqK, levelEq_eq he]
  by_cases h : a = b
  · subst h; simp
  · have h' : ofLevel a ≠ ofLevel b := fun e => h (ofLevel_inj e)
    simp [h, h']

end Kernel

/-! ## `mk_max` and `mk_imax` as the C++ reads them -/

theorem sdepth_explicit : ∀ l : Level, isExplicit l = true → sdepth (ofLevel l) = (toOffset l).2
  | .zero, _ => rfl
  | .succ l, h => by
      simp only [isExplicit] at h
      simp only [ofLevel, sdepth, toOffset, sdepth_explicit l h]
  | .param _, h | .max .., h | .imax .., h => by simp [isExplicit] at h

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

theorem kindIdx_zero (l : Level) : (kindIdx l == 0) = (l == .zero) := by cases l <;> rfl

theorem isMaxWithC_eq {eq : Level → Level → Bool} (heq : ∀ a b, eq a b = (a == b)) (l m : Level) :
    isMaxWithC eq l m = isMaxWith l m := by
  cases l <;> simp only [isMaxWithC, isMaxWith, heq]

theorem mkMaxC_eq {dep : Level → Nat} {eq : Level → Level → Bool}
    (heq : ∀ a b, eq a b = (a == b)) {l1 l2 : Level}
    (h1 : isExplicit l1 = true → dep l1 = (toOffset l1).2)
    (h2 : isExplicit l2 = true → dep l2 = (toOffset l2).2) :
    mkMaxC dep eq l1 l2 = mkMax2 l1 l2 := by
  unfold mkMaxC mkMax2
  simp only [isMaxWithC_eq heq, kindIdx_zero, heq]
  by_cases hx : (isExplicit l1 && isExplicit l2) = true
  · simp only [hx, ↓reduceIte]
    rw [Bool.and_eq_true] at hx
    rw [h1 hx.1, h2 hx.2]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte]

theorem mkImaxC_eq {dep : Level → Nat} {eq : Level → Level → Bool}
    (heq : ∀ a b, eq a b = (a == b)) {l1 l2 : Level}
    (h1 : isExplicit l1 = true → dep l1 = (toOffset l1).2)
    (h2 : isExplicit l2 = true → dep l2 = (toOffset l2).2) :
    mkImaxC dep eq l1 l2 = mkImax l1 l2 := by
  unfold mkImaxC mkImax
  rw [mkMaxC_eq heq h1 h2]
  simp only [kindIdx_zero, heq]

section Kernel
variable (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)

theorem depthK_explicit {l : Level} (hd : sdepth (ofLevel l) ≤ maxDepth)
    (hx : isExplicit l = true) : depthK mix hn hm (ofLevel l) = (toOffset l).2 := by
  rw [depthK, depth_data mix hn hm _ hd, sdepth_explicit l hx]

/-- The kernel's `mk_max`, on its cached depth and `operator==`, is `mkMax2`. -/
theorem mkMaxC_kernel {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) {l1 l2 : Level}
    (h1 : sdepth (ofLevel l1) ≤ maxDepth) (h2 : sdepth (ofLevel l2) ≤ maxDepth) :
    mkMaxC (fun l => depthK mix hn hm (ofLevel l))
      (fun a b => eqK mix hn hm eqp (ofLevel a) (ofLevel b)) l1 l2 = mkMax2 l1 l2 :=
  mkMaxC_eq (eqK_ofLevel mix hn hm he) (depthK_explicit mix hn hm h1)
    (depthK_explicit mix hn hm h2)

/-- The kernel's `mk_imax` is `mkImax`. -/
theorem mkImaxC_kernel {eqp : LevelM → LevelM → Bool} (he : EqpSoundM eqp) {l1 l2 : Level}
    (h1 : sdepth (ofLevel l1) ≤ maxDepth) (h2 : sdepth (ofLevel l2) ≤ maxDepth) :
    mkImaxC (fun l => depthK mix hn hm (ofLevel l))
      (fun a b => eqK mix hn hm eqp (ofLevel a) (ofLevel b)) l1 l2 = mkImax l1 l2 :=
  mkImaxC_eq (eqK_ofLevel mix hn hm he) (depthK_explicit mix hn hm h1)
    (depthK_explicit mix hn hm h2)

end Kernel

end Formalization.Kernel.LevelData
