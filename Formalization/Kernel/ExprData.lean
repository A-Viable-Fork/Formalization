/-
Cached term data of the Lean 4 kernel at 470d5ce: the hash, the four occurrence flags, the
loose bound-variable range and the approximate depth, and the structural equality that reads them.

What the kernel reads. Every `expr` carries one 64-bit word, `Expr.data`, read by `get_data`
(src/kernel/expr.h): the low 32 bits are the hash, bits 32 to 39 the approximate depth, bit 40
`has_fvar`, bit 41 `has_expr_mvar`, bit 42 `has_univ_mvar`, bit 43 `has_univ_param`, and bits 44
up the loose bound-variable range. The C++ does not compute the word. `Expr` is the Lean
inductive of src/Lean/Expr.lean, whose computed field `data` is set by every constructor; the
C++ builds terms only through the exported constructors (`lean_expr_mk_bvar` and the rest), and
the word is packed by the C++ functions `lean_expr_mk_data` and `lean_expr_mk_app_data`
(src/kernel/expr.cpp). The mirror:

* `mkData` and `mkAppData`, the two packers, with the clamp of the depth to 255 and the
  bit-level `|` and `&` of the application case; the accessors `dHash`, `dDepth`, `dHasFVar`,
  `dHasExprMVar`, `dHasLevelMVar`, `dHasLevelParam`, `dRange` (src/Lean/Expr.lean, `Expr.Data.*`).
* `ExprM`, the term type with every constructor of `Expr` (metavariables, literals, metadata,
  projections, binder names and binder information), and `data`, the computed field, with
  `mixHash`, the leaf hashes and the two cached level flags as parameters (`Ctx`).
* `eqApply`, `expr_eq_fn::apply` of src/kernel/expr_eq_fn.cpp, with its pointer, hash, kind
  and cache shortcuts and its application-spine loop.
* `checkNoMVarNoFVar`, the closure check `check_no_metavar_no_fvar` of src/kernel/environment.cpp,
  which the CVE-2026-72711 fix added to `add_opaque`.

What is proved:

1. The packing is lossless: each accessor reads back what `mkData` packed (`dHash_mkData` and the
   rest), and what `mkAppData` combined (`dHash_mkAppData` and the rest).
2. The flags are exact for every term: the cached `has_fvar` is true iff a free variable occurs
   (`hasFVar_data`, `occFVar_iff`), and likewise for expression metavariables, and for the level
   flags given the level flags (`hasLevelMVar_data`, `hasLevelParam_data`).
3. The loose bound-variable range is exact below the panic bound: it is one more than the largest
   loose de Bruijn index, and 0 for a closed term (`range_data`, `lbr_spec`). Construction panics
   iff some bound variable has index at least 1048575 (`panics_iff`). The approximate depth is the
   structural depth clamped to 255 (`depth_data`), and the clamp is reached (`depth_clamped`).
4. Structural equality: `is_equal` (binder names and binder information ignored) and
   `is_bi_equal` decide equality for every sound pointer test, every cache oracle that only hits
   on pairs it was given, and every hash that respects the equality (`isEqual_iff`,
   `isBiEqual_iff`); the real hash respects both (`data_erase`).
5. The CVE-2026-72711 consequence: `check_no_metavar_no_fvar` passes exactly on terms with no
   free variable, metavariable or universe metavariable (`checkNoMVarNoFVar_iff`); so no subterm
   of an accepted value is a free variable (`check_subterm`), and after the checker opens binders
   with its own free variables, every free variable it meets is one of them
   (`check_instantiateRevFV`).
6. The C++ early exits on the range (`instantiate`, `lift_loose_bvars`, `instantiate_rev`) do not
   change results, on the term mirror of Formalization/Kernel/Expr.lean (`instantiate1_of_lbr`,
   `liftLoose_of_lbr`, `instantiateRevFV_of_lbr`), whose `hasLooseBVarGE` is the range test
   (`hasLooseBVarGE_eq`).

Scope. Names are lists of strings, free and metavariable ids are `Nat`, a metadata map is a list
of pairs, and levels are any type `L` with decidable equality; their hashes and the two level
flags are parameters, so nothing here depends on them. The level flags are exact by
TB-K-LEVELDATA (Formalization/Kernel/LevelData.lean, `hasParam_data`, `hasMVar_data`), proved on
a separate branch; combined, the expression level flags are exact occurrence tests. Pointer
equality and the pointer-keyed cache of `expr_eq_fn` are oracles constrained only by soundness.
What is proved is the mirror; its faithfulness rests on reading the source and on
tests/ExprDataDiff.lean, which compares the packed word, the accessors, `Expr.eqv`,
`Expr.equal` and the kernel's closure check with the mirror.

Crux record (CONTRACT.md). Hard step: the application case, where the word is combined by bit
operations on the children's whole words, not repacked. Disposition: proved, by distributing each
accessor over `|` and `&` (`fld_or`, `fld_and`, through `Nat.testBit`) and reading the four
operands as packed words. Second hard step: the cache of `expr_eq_fn`, which answers true for a
pair it has seen before, including a pair whose comparison is still running. Disposition: proved,
by an invariant: every cached pair is equal or strictly larger than the pair being compared, so a
hit on a running comparison is impossible. Third: the hash shortcut under `is_equal`, which
ignores binder names. Disposition: pre-empted by choice of object; the hash is a function of the
term that never reads binder names or binder information (`data_erase`).
-/
import Formalization.Kernel.Expr

namespace Formalization.Kernel.ExprData

open Formalization.Kernel.Expr (Name)

/-! ## Bits -/

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

theorem div_or (a b n : Nat) : (a ||| b) / 2 ^ n = a / 2 ^ n ||| b / 2 ^ n :=
  Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two_pow, Nat.testBit_or]

theorem mod_or (a b n : Nat) : (a ||| b) % 2 ^ n = a % 2 ^ n ||| b % 2 ^ n :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Bool.and_or_distrib_left]

theorem div_and (a b n : Nat) : (a &&& b) / 2 ^ n = a / 2 ^ n &&& b / 2 ^ n :=
  Nat.eq_of_testBit_eq fun i => by simp only [Nat.testBit_div_two_pow, Nat.testBit_and]

theorem mod_and (a b n : Nat) : (a &&& b) % 2 ^ n = a % 2 ^ n &&& b % 2 ^ n :=
  Nat.eq_of_testBit_eq fun i => by
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
    cases decide (i < n) <;> simp

/-- The field of width `2 ^ w` at bit `k`: `(c >> k) & (2^w - 1)`. -/
def fld (k w c : Nat) : Nat := c / 2 ^ k % 2 ^ w

theorem fld_or (k w a b : Nat) : fld k w (a ||| b) = fld k w a ||| fld k w b := by
  unfold fld; rw [div_or, mod_or]

theorem fld_and (k w a b : Nat) : fld k w (a &&& b) = fld k w a &&& fld k w b := by
  unfold fld; rw [div_and, mod_and]

/-! ## The packed word -/

/-- The word with hash `h`, depth `d`, flag bits `f0..f3` (bits 40 to 43) and range `r`. -/
def pack (h d f0 f1 f2 f3 r : Nat) : Nat :=
  h + 2 ^ 32 * (d + 2 ^ 8 * (f0 + 2 * (f1 + 2 * (f2 + 2 * (f3 + 2 * r)))))

theorem divmod_low {a W : Nat} (r : Nat) (hW : 0 < W) (ha : a < W) :
    (a + W * r) % W = a ∧ (a + W * r) / W = r := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem pow40 : (2 : Nat) ^ 40 = 2 ^ 32 * 2 ^ 8 := Nat.pow_add 2 32 8
theorem pow41 : (2 : Nat) ^ 41 = 2 ^ 40 * 2 := Nat.pow_succ 2 _
theorem pow42 : (2 : Nat) ^ 42 = 2 ^ 41 * 2 := Nat.pow_succ 2 _
theorem pow43 : (2 : Nat) ^ 43 = 2 ^ 42 * 2 := Nat.pow_succ 2 _
theorem pow44 : (2 : Nat) ^ 44 = 2 ^ 43 * 2 := Nat.pow_succ 2 _

section Pack
variable {h d f0 f1 f2 f3 : Nat} (r : Nat)

theorem pack_div32 (hh : h < 2 ^ 32) :
    pack h d f0 f1 f2 f3 r / 2 ^ 32 = d + 2 ^ 8 * (f0 + 2 * (f1 + 2 * (f2 + 2 * (f3 + 2 * r)))) :=
  (divmod_low _ (two_pow_pos 32) hh).2

theorem pack_div40 (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) :
    pack h d f0 f1 f2 f3 r / 2 ^ 40 = f0 + 2 * (f1 + 2 * (f2 + 2 * (f3 + 2 * r))) := by
  rw [pow40, ← Nat.div_div_eq_div_mul, pack_div32 r hh]
  exact (divmod_low _ (two_pow_pos 8) hd).2

theorem pack_div41 (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) (h0 : f0 < 2) :
    pack h d f0 f1 f2 f3 r / 2 ^ 41 = f1 + 2 * (f2 + 2 * (f3 + 2 * r)) := by
  rw [pow41, ← Nat.div_div_eq_div_mul, pack_div40 r hh hd]
  exact (divmod_low _ (Nat.zero_lt_succ 1) h0).2

theorem pack_div42 (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) (h0 : f0 < 2) (h1 : f1 < 2) :
    pack h d f0 f1 f2 f3 r / 2 ^ 42 = f2 + 2 * (f3 + 2 * r) := by
  rw [pow42, ← Nat.div_div_eq_div_mul, pack_div41 r hh hd h0]
  exact (divmod_low _ (Nat.zero_lt_succ 1) h1).2

theorem pack_div43 (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) (h0 : f0 < 2) (h1 : f1 < 2) (h2 : f2 < 2) :
    pack h d f0 f1 f2 f3 r / 2 ^ 43 = f3 + 2 * r := by
  rw [pow43, ← Nat.div_div_eq_div_mul, pack_div42 r hh hd h0 h1]
  exact (divmod_low _ (Nat.zero_lt_succ 1) h2).2

theorem pack_div44 (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) (h0 : f0 < 2) (h1 : f1 < 2) (h2 : f2 < 2)
    (h3 : f3 < 2) : pack h d f0 f1 f2 f3 r / 2 ^ 44 = r := by
  rw [pow44, ← Nat.div_div_eq_div_mul, pack_div43 r hh hd h0 h1 h2]
  exact (divmod_low _ (Nat.zero_lt_succ 1) h3).2

theorem fld0_pack (hh : h < 2 ^ 32) : fld 0 32 (pack h d f0 f1 f2 f3 r) = h := by
  unfold fld pack
  rw [Nat.pow_zero, Nat.div_one]
  exact (divmod_low _ (two_pow_pos 32) hh).1

theorem fld32_pack (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) : fld 32 8 (pack h d f0 f1 f2 f3 r) = d := by
  unfold fld; rw [pack_div32 r hh]; exact (divmod_low _ (two_pow_pos 8) hd).1

theorem fld40_pack (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) (h0 : f0 < 2) :
    fld 40 1 (pack h d f0 f1 f2 f3 r) = f0 := by
  unfold fld; rw [pack_div40 r hh hd]; exact (divmod_low _ (Nat.zero_lt_succ 1) h0).1

theorem fld41_pack (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) (h0 : f0 < 2) (h1 : f1 < 2) :
    fld 41 1 (pack h d f0 f1 f2 f3 r) = f1 := by
  unfold fld; rw [pack_div41 r hh hd h0]; exact (divmod_low _ (Nat.zero_lt_succ 1) h1).1

theorem fld42_pack (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) (h0 : f0 < 2) (h1 : f1 < 2) (h2 : f2 < 2) :
    fld 42 1 (pack h d f0 f1 f2 f3 r) = f2 := by
  unfold fld; rw [pack_div42 r hh hd h0 h1]; exact (divmod_low _ (Nat.zero_lt_succ 1) h2).1

theorem fld43_pack (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) (h0 : f0 < 2) (h1 : f1 < 2) (h2 : f2 < 2)
    (h3 : f3 < 2) : fld 43 1 (pack h d f0 f1 f2 f3 r) = f3 := by
  unfold fld; rw [pack_div43 r hh hd h0 h1 h2]; exact (divmod_low _ (Nat.zero_lt_succ 1) h3).1

theorem fld44_pack (hh : h < 2 ^ 32) (hd : d < 2 ^ 8) (h0 : f0 < 2) (h1 : f1 < 2) (h2 : f2 < 2)
    (h3 : f3 < 2) (hr : r < 2 ^ 32) : fld 44 32 (pack h d f0 f1 f2 f3 r) = r := by
  unfold fld; rw [pack_div44 r hh hd h0 h1 h2 h3]; exact Nat.mod_eq_of_lt hr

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

theorem clamp_lt (d : Nat) : clamp d < 2 ^ 8 := by
  unfold clamp
  split
  · exact Nat.lt_succ_self 255
  · exact Nat.lt_succ_of_le (Nat.le_of_not_lt ‹_›)

theorem toNat_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem toNat_beq (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl

theorem fld_lt (k w c : Nat) : fld k w c < 2 ^ w := Nat.mod_lt _ (two_pow_pos w)

theorem mkData_eq (h r d : Nat) (fv em lm lp : Bool) :
    mkData h r d fv em lm lp =
      pack (h % 2 ^ 32) (clamp d) fv.toNat em.toNat lm.toNat lp.toNat r := by
  unfold mkData pack
  rw [pow44, pow43, pow42, pow41, pow40]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

section MkData
variable (h r d : Nat) (fv em lm lp : Bool)

theorem dHash_mkData : dHash (mkData h r d fv em lm lp) = h % 2 ^ 32 := by
  unfold dHash; rw [mkData_eq]; exact fld0_pack r (Nat.mod_lt _ (two_pow_pos 32))

theorem dDepth_mkData : dDepth (mkData h r d fv em lm lp) = clamp d := by
  unfold dDepth; rw [mkData_eq]; exact fld32_pack r (Nat.mod_lt _ (two_pow_pos 32)) (clamp_lt d)

theorem dHasFVar_mkData : dHasFVar (mkData h r d fv em lm lp) = fv := by
  unfold dHasFVar; rw [mkData_eq, fld40_pack r (Nat.mod_lt _ (two_pow_pos 32)) (clamp_lt d)
    (toNat_lt fv), toNat_beq]

theorem dHasExprMVar_mkData : dHasExprMVar (mkData h r d fv em lm lp) = em := by
  unfold dHasExprMVar; rw [mkData_eq, fld41_pack r (Nat.mod_lt _ (two_pow_pos 32)) (clamp_lt d)
    (toNat_lt fv) (toNat_lt em), toNat_beq]

theorem dHasLevelMVar_mkData : dHasLevelMVar (mkData h r d fv em lm lp) = lm := by
  unfold dHasLevelMVar; rw [mkData_eq, fld42_pack r (Nat.mod_lt _ (two_pow_pos 32)) (clamp_lt d)
    (toNat_lt fv) (toNat_lt em) (toNat_lt lm), toNat_beq]

theorem dHasLevelParam_mkData : dHasLevelParam (mkData h r d fv em lm lp) = lp := by
  unfold dHasLevelParam; rw [mkData_eq, fld43_pack r (Nat.mod_lt _ (two_pow_pos 32)) (clamp_lt d)
    (toNat_lt fv) (toNat_lt em) (toNat_lt lm) (toNat_lt lp), toNat_beq]

theorem dRange_mkData {r : Nat} (hr : r ≤ maxRange) : dRange (mkData h r d fv em lm lp) = r := by
  unfold dRange; rw [mkData_eq]
  exact fld44_pack r (Nat.mod_lt _ (two_pow_pos 32)) (clamp_lt d) (toNat_lt fv) (toNat_lt em)
    (toNat_lt lm) (toNat_lt lp) (Nat.lt_of_le_of_lt hr (by decide))

end MkData

/-! ### The application case: accessors distribute over `|` and `&` -/

theorem mask_eq : 15 * 2 ^ 40 = pack 0 0 1 1 1 1 0 := by decide

theorem hashPart_eq (h : Nat) : h = pack h 0 0 0 0 0 0 := by
  simp only [pack, Nat.mul_zero, Nat.add_zero]

theorem depthPart_eq (d : Nat) : d * 2 ^ 32 = pack 0 d 0 0 0 0 0 := by
  simp only [pack, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  exact Nat.mul_comm _ _

theorem rangePart_eq (r : Nat) : r * 2 ^ 44 = pack 0 0 0 0 0 0 r := by
  unfold pack
  rw [pow44, pow43, pow42, pow41, pow40]
  simp only [Nat.zero_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem z32 : (0 : Nat) < 2 ^ 32 := two_pow_pos 32
theorem z8 : (0 : Nat) < 2 ^ 8 := two_pow_pos 8
theorem z2 : (0 : Nat) < 2 := Nat.zero_lt_succ 1
theorem o2 : (1 : Nat) < 2 := Nat.lt_succ_self 1

theorem bit_or_and_one {a b : Nat} (ha : a < 2) (hb : b < 2) :
    ((a ||| b) &&& 1 == 1) = (a == 1 || b == 1) := by
  match a, b, ha, hb with
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 1, 0, _, _ => rfl
  | 1, 1, _, _ => rfl

section MkAppData
variable (mix : Nat → Nat → Nat) (x y : Nat)

/-- Every field of `mkAppData`, as the or of the fields of its four operands. -/
theorem fld_mkAppData (k w : Nat) :
    fld k w (mkAppData mix x y) =
      ((fld k w x ||| fld k w y) &&& fld k w (pack 0 0 1 1 1 1 0)) |||
        fld k w (pack (mix x y % 2 ^ 32) 0 0 0 0 0 0) |||
        fld k w (pack 0 (clamp (max (dDepth x) (dDepth y) + 1)) 0 0 0 0 0) |||
        fld k w (pack 0 0 0 0 0 0 (max (dRange x) (dRange y))) := by
  unfold mkAppData
  rw [mask_eq, ← hashPart_eq, depthPart_eq, rangePart_eq]
  simp only [fld_or, fld_and]

theorem dHash_mkAppData : dHash (mkAppData mix x y) = mix x y % 2 ^ 32 := by
  unfold dHash
  rw [fld_mkAppData, fld0_pack 0 z32, fld0_pack 0 (Nat.mod_lt _ z32), fld0_pack 0 z32,
    fld0_pack _ z32]
  simp only [Nat.and_zero, Nat.zero_or, Nat.or_zero]

theorem dDepth_mkAppData :
    dDepth (mkAppData mix x y) = clamp (max (dDepth x) (dDepth y) + 1) := by
  change fld 32 8 (mkAppData mix x y) = _
  rw [fld_mkAppData, fld32_pack 0 z32 z8, fld32_pack 0 (Nat.mod_lt _ z32) z8,
    fld32_pack 0 z32 (clamp_lt _), fld32_pack _ z32 z8]
  simp only [Nat.and_zero, Nat.zero_or, Nat.or_zero]

theorem dRange_mkAppData : dRange (mkAppData mix x y) = max (dRange x) (dRange y) := by
  have hr : max (dRange x) (dRange y) < 2 ^ 32 := by
    rcases Nat.le_total (dRange x) (dRange y) with h | h
    · rw [Nat.max_eq_right h]; exact fld_lt _ _ _
    · rw [Nat.max_eq_left h]; exact fld_lt _ _ _
  change fld 44 32 (mkAppData mix x y) = _
  rw [fld_mkAppData, fld44_pack 0 z32 z8 o2 o2 o2 o2 z32,
    fld44_pack 0 (Nat.mod_lt _ z32) z8 z2 z2 z2 z2 z32,
    fld44_pack 0 z32 (clamp_lt _) z2 z2 z2 z2 z32, fld44_pack _ z32 z8 z2 z2 z2 z2 hr]
  simp only [Nat.and_zero, Nat.zero_or, Nat.or_zero]

theorem dHasFVar_mkAppData : dHasFVar (mkAppData mix x y) = (dHasFVar x || dHasFVar y) := by
  unfold dHasFVar
  rw [fld_mkAppData, fld40_pack 0 z32 z8 o2, fld40_pack 0 (Nat.mod_lt _ z32) z8 z2,
    fld40_pack 0 z32 (clamp_lt _) z2, fld40_pack _ z32 z8 z2]
  simp only [Nat.or_zero]
  exact bit_or_and_one (fld_lt _ _ _) (fld_lt _ _ _)

theorem dHasExprMVar_mkAppData :
    dHasExprMVar (mkAppData mix x y) = (dHasExprMVar x || dHasExprMVar y) := by
  unfold dHasExprMVar
  rw [fld_mkAppData, fld41_pack 0 z32 z8 o2 o2, fld41_pack 0 (Nat.mod_lt _ z32) z8 z2 z2,
    fld41_pack 0 z32 (clamp_lt _) z2 z2, fld41_pack _ z32 z8 z2 z2]
  simp only [Nat.or_zero]
  exact bit_or_and_one (fld_lt _ _ _) (fld_lt _ _ _)

theorem dHasLevelMVar_mkAppData :
    dHasLevelMVar (mkAppData mix x y) = (dHasLevelMVar x || dHasLevelMVar y) := by
  unfold dHasLevelMVar
  rw [fld_mkAppData, fld42_pack 0 z32 z8 o2 o2 o2, fld42_pack 0 (Nat.mod_lt _ z32) z8 z2 z2 z2,
    fld42_pack 0 z32 (clamp_lt _) z2 z2 z2, fld42_pack _ z32 z8 z2 z2 z2]
  simp only [Nat.or_zero]
  exact bit_or_and_one (fld_lt _ _ _) (fld_lt _ _ _)

theorem dHasLevelParam_mkAppData :
    dHasLevelParam (mkAppData mix x y) = (dHasLevelParam x || dHasLevelParam y) := by
  unfold dHasLevelParam
  rw [fld_mkAppData, fld43_pack 0 z32 z8 o2 o2 o2 o2, fld43_pack 0 (Nat.mod_lt _ z32) z8 z2 z2 z2 z2,
    fld43_pack 0 z32 (clamp_lt _) z2 z2 z2 z2, fld43_pack _ z32 z8 z2 z2 z2 z2]
  simp only [Nat.or_zero]
  exact bit_or_and_one (fld_lt _ _ _) (fld_lt _ _ _)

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
theorem hasFVar_data : ∀ e : ExprM L, dHasFVar (data C e) = occFVar e := by
  intro e
  induction e with
  | app f a ihf iha => simp only [data, occFVar, dHasFVar_mkAppData, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      simp only [data, occFVar, dHasFVar_mkData, iht, ihb]
  | letE _ t v b _ iht ihv ihb => simp only [data, occFVar, dHasFVar_mkData, iht, ihv, ihb]
  | mdata _ e ih | proj _ _ e ih => simp only [data, occFVar, dHasFVar_mkData, ih]
  | bvar | fvar | mvar | sort | const | lit => simp only [data, occFVar, dHasFVar_mkData]

/-- The cached `has_expr_mvar` is true iff an expression metavariable occurs. -/
theorem hasExprMVar_data : ∀ e : ExprM L, dHasExprMVar (data C e) = occMVar e := by
  intro e
  induction e with
  | app f a ihf iha => simp only [data, occMVar, dHasExprMVar_mkAppData, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      simp only [data, occMVar, dHasExprMVar_mkData, iht, ihb]
  | letE _ t v b _ iht ihv ihb => simp only [data, occMVar, dHasExprMVar_mkData, iht, ihv, ihb]
  | mdata _ e ih | proj _ _ e ih => simp only [data, occMVar, dHasExprMVar_mkData, ih]
  | bvar | fvar | mvar | sort | const | lit => simp only [data, occMVar, dHasExprMVar_mkData]

/-- The cached `has_univ_mvar` is the or of the level flag `Level.hasMVar` over the levels that
occur. -/
theorem hasLevelMVar_data : ∀ e : ExprM L, dHasLevelMVar (data C e) = anyLevel C.lvlMVar e := by
  intro e
  induction e with
  | app f a ihf iha => simp only [data, anyLevel, dHasLevelMVar_mkAppData, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      simp only [data, anyLevel, dHasLevelMVar_mkData, iht, ihb]
  | letE _ t v b _ iht ihv ihb => simp only [data, anyLevel, dHasLevelMVar_mkData, iht, ihv, ihb]
  | mdata _ e ih | proj _ _ e ih => simp only [data, anyLevel, dHasLevelMVar_mkData, ih]
  | bvar | fvar | mvar | sort | const | lit => simp only [data, anyLevel, dHasLevelMVar_mkData]

/-- The cached `has_univ_param` is the or of the level flag `Level.hasParam` over the levels that
occur. -/
theorem hasLevelParam_data : ∀ e : ExprM L, dHasLevelParam (data C e) = anyLevel C.lvlParam e := by
  intro e
  induction e with
  | app f a ihf iha => simp only [data, anyLevel, dHasLevelParam_mkAppData, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      simp only [data, anyLevel, dHasLevelParam_mkData, iht, ihb]
  | letE _ t v b _ iht ihv ihb =>
      simp only [data, anyLevel, dHasLevelParam_mkData, iht, ihv, ihb]
  | mdata _ e ih | proj _ _ e ih => simp only [data, anyLevel, dHasLevelParam_mkData, ih]
  | bvar | fvar | mvar | sort | const | lit => simp only [data, anyLevel, dHasLevelParam_mkData]

theorem max_le' {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h]; exact hb
  · rw [Nat.max_eq_left h]; exact ha

theorem sub_one_le' {a c : Nat} (h : a ≤ c) : a - 1 ≤ c := Nat.le_trans (Nat.sub_le a 1) h

theorem range_data_aux : ∀ e : ExprM L, ¬ Panics e →
    dRange (data C e) = lbr e ∧ lbr e ≤ maxRange := by
  intro e
  induction e with
  | bvar i =>
      intro hp
      have h : i + 1 ≤ maxRange := Nat.le_of_not_lt hp
      exact ⟨by simp only [data, lbr]; exact dRange_mkData _ _ _ _ _ _ h, h⟩
  | app f a ihf iha =>
      intro hp
      simp only [Panics, not_or] at hp
      obtain ⟨hf, hf'⟩ := ihf hp.1
      obtain ⟨ha, ha'⟩ := iha hp.2
      refine ⟨?_, max_le' hf' ha'⟩
      simp only [data, lbr, dRange_mkAppData, hf, ha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      intro hp
      simp only [Panics, not_or] at hp
      obtain ⟨ht, ht'⟩ := iht hp.1
      obtain ⟨hb, hb'⟩ := ihb hp.2
      have hm : max (lbr t) (lbr b - 1) ≤ maxRange := max_le' ht' (sub_one_le' hb')
      refine ⟨?_, hm⟩
      simp only [data, lbr, ht, hb]
      exact dRange_mkData _ _ _ _ _ _ hm
  | letE _ t v b _ iht ihv ihb =>
      intro hp
      simp only [Panics, not_or] at hp
      obtain ⟨ht, ht'⟩ := iht hp.1
      obtain ⟨hv, hv'⟩ := ihv hp.2.1
      obtain ⟨hb, hb'⟩ := ihb hp.2.2
      have hm : max (max (lbr t) (lbr v)) (lbr b - 1) ≤ maxRange :=
        max_le' (max_le' ht' hv') (sub_one_le' hb')
      refine ⟨?_, hm⟩
      simp only [data, lbr, ht, hv, hb]
      exact dRange_mkData _ _ _ _ _ _ hm
  | mdata _ e ih | proj _ _ e ih =>
      intro hp
      obtain ⟨he, he'⟩ := ih hp
      refine ⟨?_, he'⟩
      simp only [data, lbr, he]
      exact dRange_mkData _ _ _ _ _ _ he'
  | fvar | mvar | sort | const | lit =>
      intro _
      exact ⟨dRange_mkData _ _ _ _ _ _ (Nat.zero_le _), Nat.zero_le _⟩

/-- Below the panic bound, the cached loose bound-variable range is `lbr`. -/
theorem range_data {e : ExprM L} (hp : ¬ Panics e) : dRange (data C e) = lbr e :=
  (range_data_aux C e hp).1

/-- Construction panics iff some bound variable has index at least 1048575. -/
theorem panics_iff : ∀ e : ExprM L, Panics e ↔ bigBVar e = true := by
  intro e
  induction e with
  | bvar i => simp only [Panics, bigBVar, decide_eq_true_eq]; exact Nat.lt_succ_iff
  | app f a ihf iha | lam _ f a _ ihf iha | forallE _ f a _ ihf iha =>
      simp only [Panics, bigBVar, Bool.or_eq_true, ihf, iha]
  | letE _ t v b _ iht ihv ihb =>
      simp only [Panics, bigBVar, Bool.or_eq_true, iht, ihv, ihb, or_assoc]
  | mdata _ e ih | proj _ _ e ih => simp only [Panics, bigBVar, ih]
  | fvar | mvar | sort | const | lit => simp [Panics, bigBVar]

/-! ### The approximate depth -/

theorem clamp_mono {a b : Nat} (h : a ≤ b) : clamp a ≤ clamp b := by
  unfold clamp
  by_cases ha : 255 < a
  · have hb : 255 < b := Nat.lt_of_lt_of_le ha h
    simp only [ha, hb, ite_true, Nat.le_refl]
  · simp only [ha, ite_false]
    by_cases hb : 255 < b
    · simp only [hb, ite_true]; exact Nat.le_of_not_lt ha
    · simp only [hb, ite_false]; exact h

theorem clamp_max (a b : Nat) : clamp (max a b) = max (clamp a) (clamp b) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h, Nat.max_eq_right (clamp_mono h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left (clamp_mono h)]

theorem clamp_succ (a : Nat) : clamp (clamp a + 1) = clamp (a + 1) := by
  by_cases ha : 255 < a
  · have h1 : 255 < a + 1 := Nat.lt_succ_of_lt ha
    have h2 : clamp a = 255 := by simp only [clamp, ha, ite_true]
    rw [h2]
    unfold clamp
    simp only [h1, ite_true]
    rfl
  · have h2 : clamp a = a := by simp only [clamp, ha, ite_false]
    rw [h2]

/-- The cached approximate depth is the structural depth clamped to 255. -/
theorem depth_data : ∀ e : ExprM L, dDepth (data C e) = clamp (sdepth e) := by
  intro e
  induction e with
  | app f a ihf iha =>
      simp only [data, sdepth, dDepth_mkAppData, ihf, iha]
      rw [← clamp_max, clamp_succ]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      simp only [data, sdepth, dDepth_mkData, iht, ihb]
      rw [← clamp_max, clamp_succ]
  | letE _ t v b _ iht ihv ihb =>
      simp only [data, sdepth, dDepth_mkData, iht, ihv, ihb]
      rw [← clamp_max, ← clamp_max, clamp_succ]
  | mdata _ e ih | proj _ _ e ih =>
      simp only [data, sdepth, dDepth_mkData, ih]
      rw [clamp_succ]
  | bvar | fvar | mvar | sort | const | lit => simp only [data, sdepth, dDepth_mkData]

/-- The hash is a function of the term: different cached hashes, different terms. -/
theorem ne_of_hash_ne {a b : ExprM L} (h : dHash (data C a) ≠ dHash (data C b)) : a ≠ b :=
  fun e => h (e ▸ rfl)

end Exact

/-! ### The specifications, read back -/

section SpecIff
variable {L : Type}

theorem occFVar_iff : ∀ e : ExprM L, occFVar e = true ↔ ∃ x, Subterm (.fvar x) e := by
  intro e
  induction e with
  | fvar x =>
      simp only [occFVar, true_iff]; exact ⟨x, .refl _⟩
  | app f a ihf iha =>
      simp only [occFVar, Bool.or_eq_true, ihf, iha]
      constructor
      · rintro (⟨x, h⟩ | ⟨x, h⟩)
        · exact ⟨x, .appF h⟩
        · exact ⟨x, .appA h⟩
      · rintro ⟨x, h⟩
        cases h with
        | appF h => exact Or.inl ⟨x, h⟩
        | appA h => exact Or.inr ⟨x, h⟩
  | lam _ t b _ iht ihb =>
      simp only [occFVar, Bool.or_eq_true, iht, ihb]
      constructor
      · rintro (⟨x, h⟩ | ⟨x, h⟩)
        · exact ⟨x, .lamT h⟩
        · exact ⟨x, .lamB h⟩
      · rintro ⟨x, h⟩
        cases h with
        | lamT h => exact Or.inl ⟨x, h⟩
        | lamB h => exact Or.inr ⟨x, h⟩
  | forallE _ t b _ iht ihb =>
      simp only [occFVar, Bool.or_eq_true, iht, ihb]
      constructor
      · rintro (⟨x, h⟩ | ⟨x, h⟩)
        · exact ⟨x, .piT h⟩
        · exact ⟨x, .piB h⟩
      · rintro ⟨x, h⟩
        cases h with
        | piT h => exact Or.inl ⟨x, h⟩
        | piB h => exact Or.inr ⟨x, h⟩
  | letE _ t v b _ iht ihv ihb =>
      simp only [occFVar, Bool.or_eq_true, iht, ihv, ihb]
      constructor
      · rintro ((⟨x, h⟩ | ⟨x, h⟩) | ⟨x, h⟩)
        · exact ⟨x, .letT h⟩
        · exact ⟨x, .letV h⟩
        · exact ⟨x, .letB h⟩
      · rintro ⟨x, h⟩
        cases h with
        | letT h => exact Or.inl (Or.inl ⟨x, h⟩)
        | letV h => exact Or.inl (Or.inr ⟨x, h⟩)
        | letB h => exact Or.inr ⟨x, h⟩
  | mdata _ e ih =>
      simp only [occFVar, ih]
      constructor
      · rintro ⟨x, h⟩; exact ⟨x, .mdata h⟩
      · rintro ⟨x, h⟩
        cases h with
        | mdata h => exact ⟨x, h⟩
  | proj _ _ e ih =>
      simp only [occFVar, ih]
      constructor
      · rintro ⟨x, h⟩; exact ⟨x, .proj h⟩
      · rintro ⟨x, h⟩
        cases h with
        | proj h => exact ⟨x, h⟩
  | bvar | mvar | sort | const | lit =>
      simp only [occFVar, Bool.false_eq_true, false_iff, not_exists]
      intro x h
      cases h

theorem occMVar_iff : ∀ e : ExprM L, occMVar e = true ↔ ∃ x, Subterm (.mvar x) e := by
  intro e
  induction e with
  | mvar x =>
      simp only [occMVar, true_iff]; exact ⟨x, .refl _⟩
  | app f a ihf iha =>
      simp only [occMVar, Bool.or_eq_true, ihf, iha]
      constructor
      · rintro (⟨x, h⟩ | ⟨x, h⟩)
        · exact ⟨x, .appF h⟩
        · exact ⟨x, .appA h⟩
      · rintro ⟨x, h⟩
        cases h with
        | appF h => exact Or.inl ⟨x, h⟩
        | appA h => exact Or.inr ⟨x, h⟩
  | lam _ t b _ iht ihb =>
      simp only [occMVar, Bool.or_eq_true, iht, ihb]
      constructor
      · rintro (⟨x, h⟩ | ⟨x, h⟩)
        · exact ⟨x, .lamT h⟩
        · exact ⟨x, .lamB h⟩
      · rintro ⟨x, h⟩
        cases h with
        | lamT h => exact Or.inl ⟨x, h⟩
        | lamB h => exact Or.inr ⟨x, h⟩
  | forallE _ t b _ iht ihb =>
      simp only [occMVar, Bool.or_eq_true, iht, ihb]
      constructor
      · rintro (⟨x, h⟩ | ⟨x, h⟩)
        · exact ⟨x, .piT h⟩
        · exact ⟨x, .piB h⟩
      · rintro ⟨x, h⟩
        cases h with
        | piT h => exact Or.inl ⟨x, h⟩
        | piB h => exact Or.inr ⟨x, h⟩
  | letE _ t v b _ iht ihv ihb =>
      simp only [occMVar, Bool.or_eq_true, iht, ihv, ihb]
      constructor
      · rintro ((⟨x, h⟩ | ⟨x, h⟩) | ⟨x, h⟩)
        · exact ⟨x, .letT h⟩
        · exact ⟨x, .letV h⟩
        · exact ⟨x, .letB h⟩
      · rintro ⟨x, h⟩
        cases h with
        | letT h => exact Or.inl (Or.inl ⟨x, h⟩)
        | letV h => exact Or.inl (Or.inr ⟨x, h⟩)
        | letB h => exact Or.inr ⟨x, h⟩
  | mdata _ e ih =>
      simp only [occMVar, ih]
      constructor
      · rintro ⟨x, h⟩; exact ⟨x, .mdata h⟩
      · rintro ⟨x, h⟩
        cases h with
        | mdata h => exact ⟨x, h⟩
  | proj _ _ e ih =>
      simp only [occMVar, ih]
      constructor
      · rintro ⟨x, h⟩; exact ⟨x, .proj h⟩
      · rintro ⟨x, h⟩
        cases h with
        | proj h => exact ⟨x, h⟩
  | bvar | fvar | sort | const | lit =>
      simp only [occMVar, Bool.false_eq_true, false_iff, not_exists]
      intro x h
      cases h

/-- Every loose index is below the range. -/
theorem looseIn_lt {i : Nat} {e : ExprM L} (h : LooseIn i e) : i < lbr e := by
  induction h with
  | bvar i => exact Nat.lt_succ_self i
  | appF _ ih => exact Nat.lt_of_lt_of_le ih (Nat.le_max_left _ _)
  | appA _ ih => exact Nat.lt_of_lt_of_le ih (Nat.le_max_right _ _)
  | lamT _ ih | piT _ ih => exact Nat.lt_of_lt_of_le ih (Nat.le_max_left _ _)
  | lamB _ ih | piB _ ih =>
      exact Nat.lt_of_lt_of_le (Nat.lt_sub_of_add_lt ih) (Nat.le_max_right _ _)
  | letT _ ih =>
      exact Nat.lt_of_lt_of_le ih (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  | letV _ ih =>
      exact Nat.lt_of_lt_of_le ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
  | letB _ ih => exact Nat.lt_of_lt_of_le (Nat.lt_sub_of_add_lt ih) (Nat.le_max_right _ _)
  | mdata _ ih | proj _ ih => exact ih

theorem looseIn_under {b : ExprM L} (h : 0 < lbr b - 1) (hb : LooseIn (lbr b - 1) b) :
    LooseIn (lbr b - 1 - 1 + 1) b := by
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt h)]; exact hb

/-- The range is attained: a term with positive range has a loose bound variable of index one
less. -/
theorem lbr_attained : ∀ e : ExprM L, 0 < lbr e → LooseIn (lbr e - 1) e := by
  intro e
  induction e with
  | bvar i => intro _; exact .bvar i
  | app f a ihf iha =>
      intro h
      simp only [lbr] at h ⊢
      rcases Nat.le_total (lbr f) (lbr a) with hl | hl
      · rw [Nat.max_eq_right hl] at h ⊢; exact .appA (iha h)
      · rw [Nat.max_eq_left hl] at h ⊢; exact .appF (ihf h)
  | lam _ t b _ iht ihb =>
      intro h
      simp only [lbr] at h ⊢
      rcases Nat.le_total (lbr t) (lbr b - 1) with hl | hl
      · rw [Nat.max_eq_right hl] at h ⊢
        exact .lamB (looseIn_under h (ihb (Nat.lt_of_lt_of_le h (Nat.sub_le _ _))))
      · rw [Nat.max_eq_left hl] at h ⊢; exact .lamT (iht h)
  | forallE _ t b _ iht ihb =>
      intro h
      simp only [lbr] at h ⊢
      rcases Nat.le_total (lbr t) (lbr b - 1) with hl | hl
      · rw [Nat.max_eq_right hl] at h ⊢
        exact .piB (looseIn_under h (ihb (Nat.lt_of_lt_of_le h (Nat.sub_le _ _))))
      · rw [Nat.max_eq_left hl] at h ⊢; exact .piT (iht h)
  | letE _ t v b _ iht ihv ihb =>
      intro h
      simp only [lbr] at h ⊢
      rcases Nat.le_total (max (lbr t) (lbr v)) (lbr b - 1) with hl | hl
      · rw [Nat.max_eq_right hl] at h ⊢
        exact .letB (looseIn_under h (ihb (Nat.lt_of_lt_of_le h (Nat.sub_le _ _))))
      · rw [Nat.max_eq_left hl] at h ⊢
        rcases Nat.le_total (lbr t) (lbr v) with hl' | hl'
        · rw [Nat.max_eq_right hl'] at h ⊢; exact .letV (ihv h)
        · rw [Nat.max_eq_left hl'] at h ⊢; exact .letT (iht h)
  | mdata _ e ih => intro h; exact .mdata (ih h)
  | proj _ _ e ih => intro h; exact .proj (ih h)
  | fvar | mvar | sort | const | lit => intro h; exact absurd h (Nat.lt_irrefl 0)

/-- `lbr` is exactly the loose bound-variable range: some loose index is at least `k` iff
`k < lbr e`. So `has_loose_bvars` (range `> 0`) is "some bound variable is loose", and the C++
test `s >= get_loose_bvar_range(e)` is "no loose index at or above `s`". -/
theorem lbr_spec (e : ExprM L) (k : Nat) : (∃ i, k ≤ i ∧ LooseIn i e) ↔ k < lbr e := by
  constructor
  · rintro ⟨i, hk, hi⟩; exact Nat.lt_of_le_of_lt hk (looseIn_lt hi)
  · intro h
    have hp : 0 < lbr e := Nat.lt_of_le_of_lt (Nat.zero_le k) h
    exact ⟨lbr e - 1, Nat.le_sub_one_of_lt h, lbr_attained e hp⟩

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

theorem biEq_iff : ∀ a b : BinderInfo, biEq a b = true ↔ a = b := by
  intro a b; cases a <;> cases b <;> simp [biEq, BinderInfo.toNat]

theorem litEq_iff : ∀ a b : Literal, litEq a b = true ↔ a = b := by
  intro a b; cases a <;> cases b <;> simp [litEq]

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

end Equality

end Formalization.Kernel.ExprData
