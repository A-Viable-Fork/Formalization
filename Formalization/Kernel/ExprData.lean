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
TB-K-LEVELDATA (Formalization/Kernel/LevelData.lean, `hasParam_data`, `hasMVar_data`); combined,
the expression level flags are exact occurrence tests (`hasLevelParam_exact`,
`hasLevelMVar_exact`). Pointer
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
import Formalization.Kernel.LevelData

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

theorem eqApply_eq (useBi : Bool) (O : EqOracles L) (c : Cache L) (root : Bool) (a b : ExprM L) :
    eqApply useBi O c root a b =
      if O.eqp a b then (true, c)
      else if O.hs a != O.hs b then (false, c)
      else if a.kind != b.kind then (false, c)
      else if isAtom a then (atomEq a b, c)
      else if !root && O.shared a b && O.hit c a b then (true, c)
      else eqStep useBi O (if !root && O.shared a b then (a, b) :: c else c) a b := by
  rw [eqApply]; rfl

theorem eqLoop_app_app (useBi : Bool) (O : EqOracles L) (c : Cache L) (f x g y : ExprM L) :
    eqLoop useBi O c (.app f x) (.app g y) =
      let p := eqApply useBi O c false x y
      if p.1 then eqLoop useBi O p.2 f g else (false, p.2) := by
  rw [eqLoop]

theorem eqLoop_app_other (useBi : Bool) (O : EqOracles L) (c : Cache L) (f x g : ExprM L)
    (hg : ∀ g' y', g ≠ .app g' y') : eqLoop useBi O c (.app f x) g = (false, c) := by
  rw [eqLoop]
  all_goals first | rfl | exact fun a b h => hg a b h

theorem eqLoop_other (useBi : Bool) (O : EqOracles L) (c : Cache L) (f g : ExprM L)
    (hf : ∀ f' x', f ≠ .app f' x') : eqLoop useBi O c f g = eqApply useBi O c false f g := by
  rw [eqLoop]
  all_goals first | rfl | exact fun a b h => hf a b h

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

theorem same_refl (u : Bool) : ∀ a : ExprM L, Same u a a := by
  intro a
  induction a with
  | app f x ihf ihx => exact ⟨ihf, ihx⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb => exact ⟨iht, ihb, fun _ => ⟨rfl, rfl⟩⟩
  | letE _ t v b _ iht ihv ihb => exact ⟨iht, ihv, ihb, rfl, fun _ => rfl⟩
  | mdata _ e ih => exact ⟨ih, rfl⟩
  | proj _ _ e ih => exact ⟨ih, rfl, rfl⟩
  | bvar | fvar | mvar | sort | lit => exact rfl
  | const => exact ⟨rfl, rfl⟩

theorem same_kind {u : Bool} : ∀ {a b : ExprM L}, Same u a b → a.kind = b.kind := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact h.elim

theorem same_true_iff : ∀ a b : ExprM L, Same true a b ↔ a = b := by
  intro a
  induction a with
  | app f x ihf ihx =>
      intro b; cases b <;> simp [Same, ihf, ihx]
  | lam _ t b _ iht ihb =>
      intro b'; cases b' <;> simp [Same, iht, ihb, and_assoc, and_comm, and_left_comm]
  | forallE _ t b _ iht ihb =>
      intro b'; cases b' <;> simp [Same, iht, ihb, and_assoc, and_comm, and_left_comm]
  | letE _ t v b _ iht ihv ihb =>
      intro b'; cases b' <;> simp [Same, iht, ihv, ihb, and_assoc, and_comm, and_left_comm]
  | mdata _ e ih => intro b; cases b <;> simp [Same, ih, and_comm]
  | proj _ _ e ih => intro b; cases b <;> simp [Same, ih, and_assoc, and_comm, and_left_comm]
  | bvar | fvar | mvar | sort | lit | const => intro b; cases b <;> simp [Same]

theorem same_false_iff : ∀ a b : ExprM L, Same false a b ↔ erase a = erase b := by
  intro a
  induction a with
  | app f x ihf ihx =>
      intro b; cases b <;> simp [Same, erase, ihf, ihx]
  | lam _ t b _ iht ihb =>
      intro b'; cases b' <;> simp [Same, erase, iht, ihb]
  | forallE _ t b _ iht ihb =>
      intro b'; cases b' <;> simp [Same, erase, iht, ihb]
  | letE _ t v b _ iht ihv ihb =>
      intro b'; cases b' <;> simp [Same, erase, iht, ihv, ihb, and_comm, and_left_comm]
  | mdata _ e ih => intro b; cases b <;> simp [Same, erase, ih, and_comm]
  | proj _ _ e ih => intro b; cases b <;> simp [Same, erase, ih, and_assoc, and_comm, and_left_comm]
  | bvar | fvar | mvar | sort | lit | const => intro b; cases b <;> simp [Same, erase]

theorem same_false_of {u : Bool} {a b : ExprM L} (h : Same u a b) : Same false a b := by
  cases u
  · exact h
  · rw [same_true_iff] at h; rw [h]; exact same_refl false b

/-- The hash never reads binder names, binder information, `let` names or `nondep`. -/
theorem data_erase (C : Ctx L) : ∀ e : ExprM L, data C (erase e) = data C e := by
  intro e
  induction e with
  | app f x ihf ihx => simp only [erase, data, ihf, ihx]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb => simp only [erase, data, iht, ihb]
  | letE _ t v b _ iht ihv ihb => simp only [erase, data, iht, ihv, ihb]
  | mdata _ e ih | proj _ _ e ih => simp only [erase, data, ih]
  | bvar | fvar | mvar | sort | lit | const => rfl

theorem atomEq_iff (u : Bool) : ∀ {a b : ExprM L}, isAtom a = true → a.kind = b.kind →
    (atomEq a b = true ↔ Same u a b) := by
  intro a b ha hk
  cases a <;> cases b <;> simp_all [isAtom, ExprM.kind, atomEq, Same, litEq_iff]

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

theorem grow_refl (u : Bool) (c : Cache L) : Grow u c c := fun _ h => Or.inl h

theorem grow_trans {u : Bool} {c c' c'' : Cache L} (h1 : Grow u c c') (h2 : Grow u c' c'') :
    Grow u c c'' := by
  intro p hp
  rcases h2 p hp with h | h
  · exact h1 p h
  · exact Or.inr h

theorem inv_mono {u : Bool} {c : Cache L} {a a' : ExprM L} (h : Inv u c a)
    (hs : a'.size ≤ a.size) : Inv u c a' := by
  intro p hp
  exact (h p hp).imp id (Nat.lt_of_le_of_lt hs)

theorem inv_grow {u : Bool} {c c' : Cache L} {a : ExprM L} (h : Inv u c a) (hg : Grow u c c') :
    Inv u c' a := by
  intro p hp
  rcases hg p hp with h' | h'
  · exact h p h'
  · exact Or.inl h'

/-- The cache after the insertion of `apply`'s own pair, seen from a strict subterm. -/
theorem inv_ins {u : Bool} {c : Cache L} {a b a' : ExprM L} (h : Inv u c a)
    (hs : a'.size < a.size) (k : Bool) : Inv u (if k then (a, b) :: c else c) a' := by
  intro p hp
  cases k with
  | false => exact (h p hp).imp id (Nat.lt_trans hs)
  | true =>
    rcases List.mem_cons.1 hp with e | hp
    · rw [e]; exact Or.inr hs
    · exact (h p hp).imp id (Nat.lt_trans hs)

theorem grow_ins {u : Bool} {c : Cache L} {a b : ExprM L} (h : Same u a b) (k : Bool) :
    Grow u c (if k then (a, b) :: c else c) := by
  intro p hp
  cases k with
  | false => exact Or.inl hp
  | true =>
    rcases List.mem_cons.1 hp with e | hp
    · rw [e]; exact Or.inr h
    · exact Or.inl hp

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

theorem size_pos : ∀ e : ExprM L, 0 < e.size := by
  intro e; cases e <;> exact Nat.zero_lt_succ _

theorem le_of_size_l {a b n : Nat} (h : a + b + 1 ≤ n + 1) : a ≤ n :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_of_succ_le_succ h)
theorem le_of_size_r {a b n : Nat} (h : a + b + 1 ≤ n + 1) : b ≤ n :=
  Nat.le_trans (Nat.le_add_left b a) (Nat.le_of_succ_le_succ h)
theorem le_of_size_1 {a n : Nat} (h : a + 1 ≤ n + 1) : a ≤ n := Nat.le_of_succ_le_succ h
theorem le_of_size_t3 {a b c n : Nat} (h : a + b + c + 1 ≤ n + 1) : a ≤ n :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c)) (Nat.le_of_succ_le_succ h)
theorem le_of_size_v3 {a b c n : Nat} (h : a + b + c + 1 ≤ n + 1) : b ≤ n :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_left b a) (Nat.le_add_right _ c)) (Nat.le_of_succ_le_succ h)
theorem le_of_size_b3 {a b c n : Nat} (h : a + b + c + 1 ≤ n + 1) : c ≤ n :=
  Nat.le_trans (Nat.le_add_left c _) (Nat.le_of_succ_le_succ h)

theorem lt_of_size_l {a b : Nat} : a < a + b + 1 := Nat.lt_succ_of_le (Nat.le_add_right a b)
theorem lt_of_size_r {a b : Nat} : b < a + b + 1 := Nat.lt_succ_of_le (Nat.le_add_left b a)
theorem lt_of_size_t3 {a b c : Nat} : a < a + b + c + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c))
theorem lt_of_size_v3 {a b c : Nat} : b < a + b + c + 1 :=
  Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left b a) (Nat.le_add_right _ c))
theorem lt_of_size_b3 {a b c : Nat} : c < a + b + c + 1 := Nat.lt_succ_of_le (Nat.le_add_left c _)

theorem binder_bool (u : Bool) {n n' : Name} {bi bi' : BinderInfo} (q : Bool) :
    (q && (!u || decide (n = n')) && (!u || biEq bi bi')) = true ↔
      q = true ∧ (u = true → n = n' ∧ bi = bi') := by
  cases u <;> simp [biEq_iff, and_assoc]

theorem let_bool (u : Bool) {n n' : Name} {nd nd' : Bool} (q : Bool) :
    (q && nd == nd' && (!u || decide (n = n'))) = true ↔
      q = true ∧ nd = nd' ∧ (u = true → n = n') := by
  cases u <;> simp [and_assoc]

theorem bne_false {a b : Nat} (h : ¬ (a != b) = true) : a = b := by
  simpa using h

theorem inv_nil (u : Bool) (a : ExprM L) : Inv u ([] : Cache L) a := fun _ h => nomatch h

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

section Main
variable (u : Bool) (O : EqOracles L) (he : EqpSound O.eqp) (hh : HashSound u O.hs)
  (hc : HitSound O.hit)
include he hh hc

theorem spec_all : ∀ (n : Nat) (a : ExprM L), a.size ≤ n → ApplySpec u O a ∧ LoopSpec u O a := by
  intro n
  induction n with
  | zero => intro a h; exact absurd h (Nat.not_le_of_lt (size_pos a))
  | succ n ih =>
    intro a ha
    have hA : ApplySpec u O a := by
      intro b c root hinv
      rw [eqApply_eq]
      by_cases h1 : O.eqp a b = true
      · rw [ite_t h1]
        have e := he a b h1
        subst e
        exact ⟨iff_of_true rfl (same_refl u a), fun _ => grow_refl u c⟩
      rw [ite_f h1]
      by_cases h2 : (O.hs a != O.hs b) = true
      · rw [ite_t h2]
        refine ⟨iff_of_false Bool.false_ne_true (fun hs => ?_), fun h => absurd h Bool.false_ne_true⟩
        rw [hh a b hs] at h2
        simp at h2
      rw [ite_f h2]
      by_cases h3 : (a.kind != b.kind) = true
      · rw [ite_t h3]
        refine ⟨iff_of_false Bool.false_ne_true (fun hs => ?_), fun h => absurd h Bool.false_ne_true⟩
        rw [same_kind hs] at h3
        simp at h3
      rw [ite_f h3]
      have hk : a.kind = b.kind := bne_false h3
      by_cases h4 : isAtom a = true
      · rw [ite_t h4]; exact ⟨atomEq_iff u h4 hk, fun _ => grow_refl u c⟩
      rw [ite_f h4]
      by_cases h5 : (!root && O.shared a b && O.hit c a b) = true
      · rw [ite_t h5]
        have hm : (a, b) ∈ c := hc c a b (by simp only [Bool.and_eq_true] at h5; exact h5.2)
        rcases hinv _ hm with hs | hs
        · exact ⟨iff_of_true rfl hs, fun _ => grow_refl u c⟩
        · exact absurd hs (Nat.lt_irrefl _)
      rw [ite_f h5]
      generalize (!root && O.shared a b) = k
      cases a <;> cases b <;> (try simp [ExprM.kind] at hk) <;> (try simp [isAtom] at h4)
      case const.const n ls n' ls' =>
        simp only [eqStep, Same]
        refine ⟨by simp, fun hr => grow_ins (by simp only [Same]; simpa using hr) k⟩
      case app.app f x g y =>
        have hx := (ih x (le_of_size_r ha)).1 y _ false (inv_ins (b := (.app g y : ExprM L)) hinv lt_of_size_r k)
        simp only [eqStep]
        generalize eqApply u O _ false x y = p at hx ⊢
        by_cases hp1 : p.1 = true
        · rw [ite_t hp1]
          have hxy : Same u x y := hx.1.1 hp1
          have hl := (ih f (le_of_size_l ha)).2 g p.2
            (inv_grow (inv_ins (b := (.app g y : ExprM L)) hinv lt_of_size_l k) (hx.2 hp1))
          refine ⟨?_, fun hr => ?_⟩
          · rw [hl.1]; simp only [Same]; exact ⟨fun h => ⟨h, hxy⟩, fun h => h.1⟩
          · exact grow_trans (grow_trans (grow_ins (a := (.app f x : ExprM L)) (b := (.app g y : ExprM L)) ⟨hl.1.1 hr, hxy⟩ k) (hx.2 hp1)) (hl.2 hr)
        · rw [ite_f hp1]
          exact ⟨iff_of_false Bool.false_ne_true (fun h => hp1 (hx.1.2 h.2)),
            fun h => absurd h Bool.false_ne_true⟩
      case lam.lam n t b bi n' t' b' bi' =>
        have ht := (ih t (le_of_size_l ha)).1 t' _ false (inv_ins (b := (.lam n' t' b' bi' : ExprM L)) hinv lt_of_size_l k)
        simp only [eqStep]
        generalize eqApply u O _ false t t' = p at ht ⊢
        by_cases hp1 : p.1 = true
        · rw [ite_t hp1]
          have hb := (ih b (le_of_size_r ha)).1 b' p.2 false
            (inv_grow (inv_ins (b := (.lam n' t' b' bi' : ExprM L)) hinv lt_of_size_r k) (ht.2 hp1))
          generalize eqApply u O p.2 false b b' = q at hb ⊢
          refine ⟨?_, fun hr => ?_⟩
          · rw [binder_bool, hb.1]; simp only [Same]
            exact ⟨fun h => ⟨ht.1.1 hp1, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
          · rw [binder_bool] at hr
            exact grow_trans (grow_trans (grow_ins (a := (.lam n t b bi : ExprM L)) (b := (.lam n' t' b' bi' : ExprM L)) ⟨ht.1.1 hp1, hb.1.1 hr.1, hr.2⟩ k) (ht.2 hp1))
              (hb.2 hr.1)
        · rw [ite_f hp1]
          exact ⟨iff_of_false Bool.false_ne_true (fun h => hp1 (ht.1.2 h.1)),
            fun h => absurd h Bool.false_ne_true⟩
      case forallE.forallE n t b bi n' t' b' bi' =>
        have ht := (ih t (le_of_size_l ha)).1 t' _ false (inv_ins (b := (.forallE n' t' b' bi' : ExprM L)) hinv lt_of_size_l k)
        simp only [eqStep]
        generalize eqApply u O _ false t t' = p at ht ⊢
        by_cases hp1 : p.1 = true
        · rw [ite_t hp1]
          have hb := (ih b (le_of_size_r ha)).1 b' p.2 false
            (inv_grow (inv_ins (b := (.forallE n' t' b' bi' : ExprM L)) hinv lt_of_size_r k) (ht.2 hp1))
          generalize eqApply u O p.2 false b b' = q at hb ⊢
          refine ⟨?_, fun hr => ?_⟩
          · rw [binder_bool, hb.1]; simp only [Same]
            exact ⟨fun h => ⟨ht.1.1 hp1, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
          · rw [binder_bool] at hr
            exact grow_trans (grow_trans (grow_ins (a := (.forallE n t b bi : ExprM L)) (b := (.forallE n' t' b' bi' : ExprM L)) ⟨ht.1.1 hp1, hb.1.1 hr.1, hr.2⟩ k) (ht.2 hp1))
              (hb.2 hr.1)
        · rw [ite_f hp1]
          exact ⟨iff_of_false Bool.false_ne_true (fun h => hp1 (ht.1.2 h.1)),
            fun h => absurd h Bool.false_ne_true⟩
      case letE.letE n t v b nd n' t' v' b' nd' =>
        have ht := (ih t (le_of_size_t3 ha)).1 t' _ false (inv_ins (b := (.letE n' t' v' b' nd' : ExprM L)) hinv lt_of_size_t3 k)
        simp only [eqStep]
        generalize eqApply u O _ false t t' = p at ht ⊢
        by_cases hp1 : p.1 = true
        · rw [ite_t hp1]
          have hv := (ih v (le_of_size_v3 ha)).1 v' p.2 false
            (inv_grow (inv_ins (b := (.letE n' t' v' b' nd' : ExprM L)) hinv lt_of_size_v3 k) (ht.2 hp1))
          generalize eqApply u O p.2 false v v' = q at hv ⊢
          by_cases hq1 : q.1 = true
          · rw [ite_t hq1]
            have hb := (ih b (le_of_size_b3 ha)).1 b' q.2 false
              (inv_grow (inv_grow (inv_ins (b := (.letE n' t' v' b' nd' : ExprM L)) hinv lt_of_size_b3 k) (ht.2 hp1)) (hv.2 hq1))
            generalize eqApply u O q.2 false b b' = r at hb ⊢
            refine ⟨?_, fun hr => ?_⟩
            · rw [let_bool, hb.1]; simp only [Same]
              exact ⟨fun h => ⟨ht.1.1 hp1, hv.1.1 hq1, h.1, h.2.1, h.2.2⟩,
                fun h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩
            · rw [let_bool] at hr
              exact grow_trans (grow_trans (grow_trans
                (grow_ins (a := (.letE n t v b nd : ExprM L)) (b := (.letE n' t' v' b' nd' : ExprM L)) ⟨ht.1.1 hp1, hv.1.1 hq1, hb.1.1 hr.1, hr.2.1, hr.2.2⟩ k) (ht.2 hp1))
                (hv.2 hq1)) (hb.2 hr.1)
          · rw [ite_f hq1]
            exact ⟨iff_of_false Bool.false_ne_true (fun h => hq1 (hv.1.2 h.2.1)),
              fun h => absurd h Bool.false_ne_true⟩
        · rw [ite_f hp1]
          exact ⟨iff_of_false Bool.false_ne_true (fun h => hp1 (ht.1.2 h.1)),
            fun h => absurd h Bool.false_ne_true⟩
      case mdata.mdata m e m' e' =>
        have hx := (ih e (le_of_size_1 ha)).1 e' _ false (inv_ins (b := (.mdata m' e' : ExprM L)) hinv (Nat.lt_succ_self _) k)
        simp only [eqStep]
        generalize eqApply u O _ false e e' = p at hx ⊢
        refine ⟨?_, fun hr => ?_⟩
        · rw [Bool.and_eq_true, hx.1, decide_eq_true_iff]; rfl
        · rw [Bool.and_eq_true, decide_eq_true_iff] at hr
          exact grow_trans (grow_ins (a := (.mdata m e : ExprM L)) (b := (.mdata m' e' : ExprM L)) ⟨hx.1.1 hr.1, hr.2⟩ k) (hx.2 hr.1)
      case proj.proj s i e s' i' e' =>
        have hx := (ih e (le_of_size_1 ha)).1 e' _ false (inv_ins (b := (.proj s' i' e' : ExprM L)) hinv (Nat.lt_succ_self _) k)
        simp only [eqStep]
        generalize eqApply u O _ false e e' = p at hx ⊢
        refine ⟨?_, fun hr => ?_⟩
        · rw [Bool.and_eq_true, Bool.and_eq_true, hx.1, decide_eq_true_iff, beq_iff_eq]
          simp only [Same, and_assoc]
        · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hr
          exact grow_trans (grow_ins (a := (.proj s i e : ExprM L)) (b := (.proj s' i' e' : ExprM L)) ⟨hx.1.1 hr.1.1, hr.1.2, hr.2⟩ k) (hx.2 hr.1.1)
    refine ⟨hA, ?_⟩
    intro g c hinv
    cases a with
    | app f' x' =>
      cases g with
      | app g' y' =>
        rw [eqLoop_app_app]
        have hx := (ih x' (le_of_size_r ha)).1 y' c false
          (inv_mono hinv (Nat.le_of_lt lt_of_size_r))
        simp only
        generalize eqApply u O c false x' y' = p at hx ⊢
        by_cases hp1 : p.1 = true
        · rw [ite_t hp1]
          have hl := (ih f' (le_of_size_l ha)).2 g' p.2
            (inv_grow (inv_mono hinv (Nat.le_of_lt lt_of_size_l)) (hx.2 hp1))
          refine ⟨?_, fun hr => grow_trans (hx.2 hp1) (hl.2 hr)⟩
          rw [hl.1]; simp only [Same]; exact ⟨fun h => ⟨h, hx.1.1 hp1⟩, fun h => h.1⟩
        · rw [ite_f hp1]
          exact ⟨iff_of_false Bool.false_ne_true (fun h => hp1 (hx.1.2 h.2)),
            fun h => absurd h Bool.false_ne_true⟩
      | _ =>
        rw [eqLoop_app_other _ _ _ _ _ _ (fun _ _ h => by cases h)]
        exact ⟨iff_of_false Bool.false_ne_true (fun h => h.elim),
          fun h => absurd h Bool.false_ne_true⟩
    | _ =>
      rw [eqLoop_other _ _ _ _ _ (fun _ _ h => by cases h)]
      exact hA g c false hinv

/-- `expr_eq_fn<CompareBinderInfo>()(a, b)` decides `Same`, for every pointer test that only
says true on equal terms, every cache that only hits on pairs it holds, and every hash that
respects the equality. -/
theorem eqApply_iff (a b : ExprM L) : (eqApply u O [] true a b).1 = true ↔ Same u a b :=
  ((spec_all u O he hh hc a.size a (Nat.le_refl _)).1 b [] true (inv_nil u a)).1

end Main

/-- `is_equal` (`operator==` on terms, `lean_expr_eqv`) is equality up to binder names, binder
information and `let` names. -/
theorem isEqual_iff (O : EqOracles L) (he : EqpSound O.eqp) (hh : HashSound false O.hs)
    (hc : HitSound O.hit) (a b : ExprM L) :
    (eqApply false O [] true a b).1 = true ↔ erase a = erase b := by
  rw [eqApply_iff false O he hh hc, same_false_iff]

/-- `is_bi_equal` (`lean_expr_equal`) is equality. -/
theorem isBiEqual_iff (O : EqOracles L) (he : EqpSound O.eqp) (hh : HashSound true O.hs)
    (hc : HitSound O.hit) (a b : ExprM L) :
    (eqApply true O [] true a b).1 = true ↔ a = b := by
  rw [eqApply_iff true O he hh hc, same_true_iff]

/-- The cached hash respects both equalities, for every `mixHash` and leaf hash: the hash
shortcut of `expr_eq_fn` only ever answers false on unequal terms. -/
theorem hashSound_data (C : Ctx L) (u : Bool) : HashSound u (fun e : ExprM L => dHash (data C e)) := by
  intro a b h
  have h' := (same_false_iff a b).1 (same_false_of h)
  show dHash (data C a) = dHash (data C b)
  rw [← data_erase C a, h', data_erase]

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
      occFVar e = false ∧ occMVar e = false ∧ anyLevel C.lvlMVar e = false := by
  unfold checkNoMVarNoFVar
  rw [hasFVar_data, hasExprMVar_data, hasLevelMVar_data]
  cases occFVar e <;> cases occMVar e <;> cases anyLevel C.lvlMVar e <;> simp

theorem occFVar_subterm {s e : ExprM L} (h : Subterm s e) (hs : occFVar s = true) :
    occFVar e = true := by
  induction h with
  | refl => exact hs
  | appF _ ih | lamT _ ih | piT _ ih => simp only [occFVar, ih, Bool.true_or]
  | appA _ ih | lamB _ ih | piB _ ih => simp only [occFVar, ih, Bool.or_true]
  | letT _ ih => simp only [occFVar, ih, Bool.true_or]
  | letV _ ih => simp only [occFVar, ih, Bool.true_or, Bool.or_true]
  | letB _ ih => simp only [occFVar, ih, Bool.or_true]
  | mdata _ ih | proj _ ih => exact ih

/-- What the fix buys: no subterm of a term that passed the check is, or contains, a free
variable, and the cached flag of every subterm says so. So no step of checking the value
before a binder is opened can reach an inference-cache entry keyed on a free variable, which
is how the CVE-2026-72711 exploit was seeded. -/
theorem check_subterm {e s : ExprM L} (h : checkNoMVarNoFVar (data C e) = true)
    (hs : Subterm s e) : occFVar s = false ∧ dHasFVar (data C s) = false := by
  have he := ((checkNoMVarNoFVar_iff C e).1 h).1
  have : occFVar s = false := by
    cases hso : occFVar s
    · rfl
    · rw [occFVar_subterm hs hso] at he; exact absurd he (by decide : true ≠ false)
  exact ⟨this, by rw [hasFVar_data]; exact this⟩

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

theorem decide_lt_max (k a b : Nat) :
    decide (k < max a b) = (decide (k < a) || decide (k < b)) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h]
    cases hb : decide (k < b)
    · have : ¬ k < a := fun h' => absurd (Nat.lt_of_lt_of_le h' h) (of_decide_eq_false hb)
      simp [this]
    · simp
  · rw [Nat.max_eq_left h]
    cases ha : decide (k < a)
    · have : ¬ k < b := fun h' => absurd (Nat.lt_of_lt_of_le h' h) (of_decide_eq_false ha)
      simp [this]
    · simp

theorem decide_lt_sub_one (k a : Nat) : decide (k < a - 1) = decide (k + 1 < a) :=
  decide_eq_decide.2 Nat.lt_sub_iff_add_lt

/-- The mirror's `has_loose_bvars` above `k` is the C++ range test `k < get_loose_bvar_range`. -/
theorem hasLooseBVarGE_eq : ∀ (e : Expr) (k : Nat),
    hasLooseBVarGE e k = decide (k < lbr (ofExpr e)) := by
  intro e
  induction e with
  | bvar i => intro k; simp only [hasLooseBVarGE, ofExpr, lbr]; exact decide_eq_decide.2 Nat.lt_succ_iff.symm
  | app f a ihf iha => intro k; simp only [hasLooseBVarGE, ofExpr, lbr, ihf, iha, decide_lt_max]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k
      simp only [hasLooseBVarGE, ofExpr, lbr, iht, ihb, decide_lt_max, decide_lt_sub_one]
  | letE t v b iht ihv ihb =>
      intro k
      simp only [hasLooseBVarGE, ofExpr, lbr, iht, ihv, ihb, decide_lt_max, decide_lt_sub_one]
  | mdata e ih | proj _ _ e ih => intro k; simp only [hasLooseBVarGE, ofExpr, lbr, ih]
  | fvar | sort | const | lit => intro k; simp [hasLooseBVarGE, ofExpr, lbr]

theorem max_le_iff' {a b c : Nat} : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := Nat.max_le

theorem sub_one_le_iff {a c : Nat} : a - 1 ≤ c ↔ a ≤ c + 1 := Nat.sub_le_iff_le_add

/-- `lift_loose_bvars(e, s, d)` returns `e` when `s >= get_loose_bvar_range(e)`: the early exit
does not change the result. -/
theorem liftLoose_of_lbr (d : Nat) : ∀ (e : Expr) (s : Nat), lbr (ofExpr e) ≤ s →
    liftLoose d e s = e := by
  intro e
  induction e with
  | bvar i =>
      intro s h
      simp only [ofExpr, lbr] at h
      simp only [liftLoose, Nat.not_le_of_lt h, ite_false]
  | app f a ihf iha =>
      intro s h
      simp only [ofExpr, lbr, max_le_iff'] at h
      simp only [liftLoose, ihf s h.1, iha s h.2]
  | lam t b iht ihb | pi t b iht ihb =>
      intro s h
      simp only [ofExpr, lbr, max_le_iff', sub_one_le_iff] at h
      simp only [liftLoose, iht s h.1, ihb (s + 1) h.2]
  | letE t v b iht ihv ihb =>
      intro s h
      simp only [ofExpr, lbr, max_le_iff', sub_one_le_iff] at h
      simp only [liftLoose, iht s h.1.1, ihv s h.1.2, ihb (s + 1) h.2]
  | mdata e ih | proj _ _ e ih =>
      intro s h
      simp only [ofExpr, lbr] at h
      simp only [liftLoose, ih s h]
  | fvar | sort | const | lit => intro s _; rfl

/-- `instantiate(e, s, v)` returns `e` when `s >= get_loose_bvar_range(e)`. -/
theorem instantiate1_of_lbr (v : Expr) : ∀ (e : Expr) (k : Nat), lbr (ofExpr e) ≤ k →
    instantiate1 v e k = e := by
  intro e
  induction e with
  | bvar i =>
      intro k h
      simp only [ofExpr, lbr] at h
      simp only [instantiate1, Nat.lt_of_succ_le h, ite_true]
  | app f a ihf iha =>
      intro k h
      simp only [ofExpr, lbr, max_le_iff'] at h
      simp only [instantiate1, ihf k h.1, iha k h.2]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k h
      simp only [ofExpr, lbr, max_le_iff', sub_one_le_iff] at h
      simp only [instantiate1, iht k h.1, ihb (k + 1) h.2]
  | letE t w b iht ihw ihb =>
      intro k h
      simp only [ofExpr, lbr, max_le_iff', sub_one_le_iff] at h
      simp only [instantiate1, iht k h.1.1, ihw k h.1.2, ihb (k + 1) h.2]
  | mdata e ih | proj _ _ e ih =>
      intro k h
      simp only [ofExpr, lbr] at h
      simp only [instantiate1, ih k h]
  | fvar | sort | const | lit => intro k _; rfl

/-- `instantiate_rev` returns its argument when the offset reaches the range. -/
theorem instantiateRevFV_of_lbr (ps : List Nat) : ∀ (e : Expr) (k : Nat), lbr (ofExpr e) ≤ k →
    instantiateRevFV ps e k = e := by
  intro e
  induction e with
  | bvar i =>
      intro k h
      simp only [ofExpr, lbr] at h
      simp only [instantiateRevFV, Nat.lt_of_succ_le h, ite_true]
  | app f a ihf iha =>
      intro k h
      simp only [ofExpr, lbr, max_le_iff'] at h
      simp only [instantiateRevFV, ihf k h.1, iha k h.2]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k h
      simp only [ofExpr, lbr, max_le_iff', sub_one_le_iff] at h
      simp only [instantiateRevFV, iht k h.1, ihb (k + 1) h.2]
  | letE t w b iht ihw ihb =>
      intro k h
      simp only [ofExpr, lbr, max_le_iff', sub_one_le_iff] at h
      simp only [instantiateRevFV, iht k h.1.1, ihw k h.1.2, ihb (k + 1) h.2]
  | mdata e ih | proj _ _ e ih =>
      intro k h
      simp only [ofExpr, lbr] at h
      simp only [instantiateRevFV, ih k h]
  | fvar | sort | const | lit => intro k _; rfl

theorem occFVar_ofExpr : ∀ e : Expr, occFVar (ofExpr e) = anyFVar (fun _ => true) e := by
  intro e
  induction e with
  | app f a ihf iha | lam f a ihf iha | pi f a ihf iha => simp only [ofExpr, occFVar, anyFVar, ihf, iha]
  | letE t v b iht ihv ihb => simp only [ofExpr, occFVar, anyFVar, iht, ihv, ihb]
  | mdata e ih | proj _ _ e ih => simp only [ofExpr, occFVar, anyFVar, ih]
  | bvar | fvar | sort | const | lit => rfl

theorem anyFVar_mono {p q : Nat → Bool} (hpq : ∀ x, p x = true → q x = true) :
    ∀ e : Expr, anyFVar p e = true → anyFVar q e = true := by
  intro e
  induction e with
  | fvar x => exact hpq x
  | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
      simp only [anyFVar, Bool.or_eq_true]; exact Or.imp ihf iha
  | letE t v b iht ihv ihb =>
      simp only [anyFVar, Bool.or_eq_true]; exact Or.imp (Or.imp iht ihv) ihb
  | mdata e ih | proj _ _ e ih => exact ih
  | bvar | sort | const | lit => intro h; exact h

theorem mem_of_getElem?' {α : Type} : ∀ {l : List α} {i : Nat} {a : α}, l[i]? = some a → a ∈ l
  | [], _, _, h => by
      have h0 : (none : Option α) = some _ := h
      cases h0
  | b :: l, 0, a, h => by
      have h' : some b = some a := h
      cases h'; exact List.Mem.head _
  | b :: l, i + 1, a, h => List.Mem.tail b (mem_of_getElem?' (l := l) (i := i) h)

/-- After `instantiate_rev` with free variables `ps`, every free variable is old or in `ps`. -/
theorem anyFVar_instantiateRevFV (p : Nat → Bool) (ps : List Nat) :
    ∀ (e : Expr) (k : Nat), anyFVar p (instantiateRevFV ps e k) = true →
      anyFVar p e = true ∨ ∃ x ∈ ps, p x = true := by
  intro e
  induction e with
  | bvar i =>
      intro k h
      simp only [instantiateRevFV] at h
      split at h
      · exact absurd h (by simp [anyFVar])
      · split at h
        · split at h
          · rename_i x hx
            exact Or.inr ⟨x, mem_of_getElem?' hx, h⟩
          · exact absurd h (by simp [anyFVar])
        · exact absurd h (by simp [anyFVar])
  | fvar x => intro k h; exact Or.inl h
  | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
      intro k h
      simp only [instantiateRevFV, anyFVar, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact (ihf _ h).imp Or.inl id
      · exact (iha _ h).imp Or.inr id
  | letE t v b iht ihv ihb =>
      intro k h
      simp only [instantiateRevFV, anyFVar, Bool.or_eq_true] at h ⊢
      rcases h with (h | h) | h
      · exact (iht _ h).imp (fun h => Or.inl (Or.inl h)) id
      · exact (ihv _ h).imp (fun h => Or.inl (Or.inr h)) id
      · exact (ihb _ h).imp Or.inr id
  | mdata e ih | proj _ _ e ih =>
      intro k h
      simp only [instantiateRevFV, anyFVar] at h ⊢
      exact ih _ h
  | sort | const | lit => intro k h; exact Or.inl h

/-- The consequence the CVE-2026-72711 fix relies on. If the closure check passes on a value,
then after the checker opens any binders with its own free variables `ps`
(`instantiate_rev`, as `infer_lambda`, `infer_pi` and `infer_let` do), every free variable in
the opened body is one of `ps`. So the inference cache can be consulted on a free variable
only if the checker introduced it; a cache entry seeded earlier for another free variable is
unreachable, provided fresh names are fresh (TB-K-DEFEQ). The flag being exact is what makes
the check sound. -/
theorem check_instantiateRevFV (C : Ctx Formalization.Kernel.Level.Level) {e : Expr}
    (h : checkNoMVarNoFVar (data C (ofExpr e)) = true) (ps : List Nat) (k : Nat) :
    anyFVar (fun x => !ps.contains x) (instantiateRevFV ps e k) = false := by
  have he : anyFVar (fun _ => true) e = false := by
    rw [← occFVar_ofExpr]; exact ((checkNoMVarNoFVar_iff C _).1 h).1
  cases hx : anyFVar (fun x => !ps.contains x) (instantiateRevFV ps e k)
  · rfl
  · rcases anyFVar_instantiateRevFV _ ps e k hx with h' | ⟨x, hm, hp⟩
    · rw [anyFVar_mono (fun _ _ => rfl) e h'] at he; exact absurd he (by decide : true ≠ false)
    · simp at hp; exact absurd hm hp

end OnExpr

/-! ## With the cached level flags of TB-K-LEVELDATA -/

section WithLevels
open Formalization.Kernel.LevelData (LevelM occParam)

/-- With the real level flags (Formalization/Kernel/LevelData.lean), the expression flag
`has_univ_param` is true iff a universe parameter occurs in some level of the term. -/
theorem hasLevelParam_exact (C : Ctx LevelM) (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)
    (hp : C.lvlParam = fun l => LevelData.dHasParam (LevelData.data mix hn hm l)) (e : ExprM LevelM) :
    dHasLevelParam (data C e) = anyLevel occParam e := by
  rw [hasLevelParam_data, hp]
  have : (fun l => LevelData.dHasParam (LevelData.data mix hn hm l)) = occParam :=
    funext (LevelData.hasParam_data mix hn hm)
  rw [this]

/-- With the real level flags, `has_univ_mvar` is true iff a universe metavariable occurs. -/
theorem hasLevelMVar_exact (C : Ctx LevelM) (mix : Nat → Nat → Nat) (hn hm : Nat → Nat)
    (hp : C.lvlMVar = fun l => LevelData.dHasMVar (LevelData.data mix hn hm l)) (e : ExprM LevelM) :
    dHasLevelMVar (data C e) = anyLevel LevelData.occMVar e := by
  rw [hasLevelMVar_data, hp]
  have : (fun l => LevelData.dHasMVar (LevelData.data mix hn hm l)) = LevelData.occMVar :=
    funext (LevelData.hasMVar_data mix hn hm)
  rw [this]

end WithLevels

/-! ## Non-degeneracy -/

section Examples

/-- Both values of `has_fvar` occur, and the flag looks under binders. -/
theorem fvar_examples (C : Ctx Nat) :
    dHasFVar (data C (.lam [] (.sort 0) (.fvar 3) .default : ExprM Nat)) = true ∧
    dHasFVar (data C (.lam [] (.sort 0) (.bvar 0) .default : ExprM Nat)) = false := by
  rw [hasFVar_data, hasFVar_data]; exact ⟨rfl, rfl⟩

/-- A binder closes its variable; a variable that escapes sets the range. -/
theorem range_examples (C : Ctx Nat) :
    dRange (data C (.lam [] (.sort 0) (.bvar 0) .default : ExprM Nat)) = 0 ∧
    dRange (data C (.lam [] (.sort 0) (.bvar 1) .default : ExprM Nat)) = 1 := by
  rw [range_data C (by simp [Panics, maxRange]), range_data C (by simp [Panics, maxRange])]
  exact ⟨rfl, rfl⟩

/-- The panic is reachable: `bvar 1048575` cannot be built. -/
theorem panics_example : Panics (.bvar 1048575 : ExprM Nat) := Nat.lt_succ_self _

/-- A chain of `n` metadata nodes. -/
def chain : Nat → ExprM Nat
  | 0 => .bvar 0
  | n + 1 => .mdata [] (chain n)

theorem sdepth_chain : ∀ n, sdepth (chain n) = n
  | 0 => rfl
  | n + 1 => by simp only [chain, sdepth, sdepth_chain n]

/-- The depth is approximate: at 256 nested nodes the cached depth stops at 255. -/
theorem depth_clamped (C : Ctx Nat) : dDepth (data C (chain 256)) = 255 ∧ sdepth (chain 256) = 256 := by
  rw [depth_data, sdepth_chain]; exact ⟨rfl, rfl⟩

/-- The closure check rejects a free variable, an expression metavariable and, with a level flag
that says so, a universe metavariable, and accepts a closed constant. Before the fix,
`add_opaque` ran no check at all, so the first was accepted on that path. -/
theorem closure_examples (C : Ctx Nat) (hl : C.lvlMVar 7 = true) :
    checkNoMVarNoFVar (data C (.fvar 0 : ExprM Nat)) = false ∧
    checkNoMVarNoFVar (data C (.mvar 0 : ExprM Nat)) = false ∧
    checkNoMVarNoFVar (data C (.sort 7 : ExprM Nat)) = false ∧
    checkNoMVarNoFVar (data C (.const ["c"] [] : ExprM Nat)) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [checkNoMVarNoFVar, hasFVar_data, hasExprMVar_data, hasLevelMVar_data, occFVar,
      occMVar, anyLevel, hl, List.any_nil] <;> rfl

/-- Two lambdas that differ only in binder name and binder information. -/
def lamX : ExprM Nat := .lam ["x"] (.sort 0) (.bvar 0) .default
def lamY : ExprM Nat := .lam ["y"] (.sort 0) (.bvar 0) .implicit

/-- `is_equal` identifies them and `is_bi_equal` does not, for every admissible oracle. -/
theorem binder_examples (O : EqOracles Nat) (he : EqpSound O.eqp) (hc : HitSound O.hit)
    (h0 : HashSound false O.hs) (h1 : HashSound true O.hs) :
    (eqApply false O [] true lamX lamY).1 = true ∧ (eqApply true O [] true lamX lamY).1 = false := by
  refine ⟨(isEqual_iff O he h0 hc _ _).2 rfl, ?_⟩
  cases h : (eqApply true O [] true lamX lamY).1
  · rfl
  · have := (isBiEqual_iff O he h1 hc _ _).1 h
    have h' := congrArg (fun e : ExprM Nat => match e with
      | .lam _ _ _ bi => bi.toNat | _ => 0) this
    exact absurd h' (by decide)

/-- A constant hash is admissible: the hash shortcut is an optimisation, never the answer. -/
theorem constHash_sound (u : Bool) : HashSound u (fun _ : ExprM Nat => 0) := fun _ _ _ => rfl

/-- The cache hypothesis is needed: a cache that hits on a pair it never held makes `apply`
answer true on different terms. -/
theorem badCache :
    let O : EqOracles Nat := ⟨fun _ => 0, fun _ _ => false, fun _ _ => true, fun _ _ _ => true⟩
    (eqApply true O [] true (.mdata [] (.mdata [] (.bvar 0))) (.mdata [] (.mdata [] (.bvar 1)))).1
      = true := by
  intro O
  rw [eqApply_eq]
  simp only [O, ExprM.kind, isAtom, eqStep]
  rw [eqApply_eq]
  simp [ExprM.kind, isAtom]

end Examples

end Formalization.Kernel.ExprData
