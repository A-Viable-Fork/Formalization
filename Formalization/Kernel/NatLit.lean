/-
The kernel's `Nat` literal extension, proved to agree with the unary definitions in Lean's
Prelude, on a mirror of type_checker.cpp, the runtime's `Nat` primitives and the GMP boundary at
470d5ce.

Three layers are mirrored.

1. GMP (`Gmp`, `Gmp.Spec`). The `mpz` functions the kernel's `Nat` arithmetic reaches, each as a
   function on `Nat` with the property GMP's manual documents for it: `mpz_add`, `mpz_sub`,
   `mpz_mul`, `mpz_tdiv_q`, `mpz_tdiv_r`, `mpz_gcd`, `mpz_and`, `mpz_ior`, `mpz_xor`,
   `mpz_pow_ui`, `mpz_mul_2exp`, `mpz_tdiv_q_2exp`, the sign of `mpz_cmp`, `mpz_sizeinbase(·, 2)`,
   `mpz_size` and `mpz_getlimbn(·, 0)`, plus the conversion `mpz(uint64)` of src/runtime/mpz.cpp
   (`mpz_init_set_ui`, `mpz_mul_2exp`, `mpz_add`). The specifications are characterizations
   (quotient and remainder, divisibility, bits, limb bounds), not Lean's functions, except where
   the manual's own statement is the arithmetic operation (`op1 + op2`). That GMP meets them is
   the assumption this file rests on (TRUSTED-BASE.md, TB-RUNTIME). `refGmp_spec` shows it is
   satisfiable.
2. The runtime (`Obj`, `natAdd` and the rest): src/include/lean/lean.h `lean_nat_*` and
   src/runtime/object.cpp `lean_nat_big_*`, `lean_nat_pow`, `lean_nat_gcd`, `lean_nat_shiftl`,
   `lean_nat_big_shiftr`, `mpz_to_nat`, `lean_nat_size_in_bytes`. A `Nat` object is a scalar
   (`lean_box`, a tagged word) or an `mpz`; the fast paths are word arithmetic modulo
   `2 ^ (k + 1)` on a `k + 1`-bit machine, the tag tricks of `land` and `lor` included.
3. The kernel (`reduceNat`): `reduce_nat`, `reduce_bin_nat_op`, `reduce_pow`,
   `reduce_shiftLeft`, `reduce_bin_nat_pred`, the size guards `check_nat_size` and
   `get_count_arg`, `infer_lit`, and the literal-to-constructor conversions `is_nat_succ`,
   `is_nat_zero`, `is_def_eq_offset` (type_checker.cpp) and `nat_lit_to_constructor`
   (inductive.cpp). `whnf` and `is_def_eq_core` are oracles.

What is proved, for every word size `k + 1` with `UINT_MAX < 2 ^ k` (the 64-bit build is
`k = 63`), every `whnf` and every size limit `M`, assuming `Gmp.Spec`:

* Each runtime primitive maps canonical objects to the canonical object of Lean's function
  (`natAdd_canon` to `natShiftr_canon`): `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`,
  `Nat.gcd`, `Nat.beq`, `Nat.ble`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`,
  `Nat.shiftRight`, `Nat.pow`, the Prelude's definitions (unary for `add`, `sub`, `mul`, `pow`,
  `beq`, `ble`, `shiftLeft`, `shiftRight`; well-founded for `div`, `mod`, `gcd`; bitwise
  recursion for `land`, `lor`, `xor`).
* `reduceNat` fires only on `Nat.succ` applied to one argument or on one of the fourteen
  constants applied to two, each argument reducing under `whnf` to a literal or `Nat.zero`
  (`reduceNat_val`, `reduceNat_exc`, `reduceNat_abort`), and when it returns a term, the term
  is the literal (or `Bool` constructor) of the Prelude function (`reduceNat_val`). For each
  constant, the outcome is computed exactly (`reduceNat_add` and the rest): a guard can only
  raise an exception, never change a value.
* Guards (#14849): every numeral the extension returns is at most `M + 7` bytes on a 64-bit
  build (`M + wb - 1` with `wb` bytes per word) when the numerals it reads are at most `M`, and
  at most `M` for every constant but `Nat.shiftLeft` (`reduceNat_bounded`). The slack is real:
  `reduce_shiftLeft` estimates `size(v) + shift / 8 + 1` bytes, which undercounts a carry into a
  new limb by up to `wb - 1` bytes (`shiftLeft_overshoot`). The process aborts only on
  `Nat.shiftRight` of a value of at least `2 ^ 2 ^ 32` (`reduceNat_abort`), which a bounded
  numeral cannot reach when `8 * M < 2 ^ 32` (`abort_unreachable`).
* Before #14849 (v4.33.0, `reduceNatPre`), the extension returns numerals of every size from
  literals of one word: `Nat.shiftLeft 1 s` yields `2 ^ s` for every `s ≤ UINT_MAX`, more than
  `M` bytes once `s ≥ 8 * M` (`preFix_unbounded`), and aborts the process for a larger `s`
  (`preFix_abort`), where the fixed kernel raises a kernel exception (`postFix_rejects`).
* The literal-to-constructor conversions preserve the denoted number (`natLitToConstructor_val`,
  `isNatSucc_val`, `isDefEqOffset_true`).

Modelling. Expressions are Formalization/Kernel/Expr.lean's; `Nat.zero` and the operators are
constants with no universe levels, as `new_persistent_expr_const` builds them, and `expr ==` on
them is structural. A literal's runtime object is the canonical one (`canon`): every object the
primitives return is canonical (the `_canon` theorems), and so is every parsed literal
(`lean_cstr_to_nat` goes through `mpz_to_nat`). `size_t` arithmetic in the guards (`size + k / 8
+ 1`) is exact here; the C++ cannot overflow it with an object that fits in memory.
`lean_internal_panic` is `Res.panic` / `Out.abort`, a kernel exception is `Out.exc`, and
`none_expr()` is `Out.none`.

Crux record (CONTRACT.md). Hard step: the scalar fast paths, which compute on tagged words
modulo the word size and must decide when to fall back to GMP, and the size guard of
`Nat.shiftLeft`. Disposition: proved. The overflow test of `lean_nat_mul` (`r / n1 == n2`) is
exact because a wrapped product is strictly smaller than the true one (`mul_wrap_exact`); the tag
bit survives `&` and `|` (`land_tagged`, `lor_tagged`); a scalar never equals an `mpz` because
`mpz_to_nat` normalizes (`canon`). The agreement with the Prelude through GMP is
pre-empted by choice of object: GMP is specified, not verified, and the theorems hold for every
GMP meeting the specification. The proofs avoid omega; `Nat.gcd` appears in the statements about
`Nat.gcd` but is never evaluated on literals by the kernel while checking them
(tests/KernelExposure.lean).
-/
import Formalization.Kernel.Expr

namespace Formalization.Kernel.NatLit

open Formalization.Kernel.Expr (Expr Name)

/-! ## GMP -/

/-- The GMP entry points the kernel's `Nat` arithmetic reaches, on non-negative values. -/
structure Gmp where
  /-- `mpz_add`. -/
  add : Nat → Nat → Nat
  /-- `mpz_sub`, called only when the first operand is at least the second. -/
  sub : Nat → Nat → Nat
  /-- `mpz_mul`. -/
  mul : Nat → Nat → Nat
  /-- `mpz_tdiv_q`. -/
  tdivQ : Nat → Nat → Nat
  /-- `mpz_tdiv_r`. -/
  tdivR : Nat → Nat → Nat
  /-- `mpz_gcd`. -/
  gcd : Nat → Nat → Nat
  /-- `mpz_and`. -/
  and : Nat → Nat → Nat
  /-- `mpz_ior`. -/
  ior : Nat → Nat → Nat
  /-- `mpz_xor`. -/
  xor : Nat → Nat → Nat
  /-- `mpz_pow_ui`. -/
  powUi : Nat → Nat → Nat
  /-- `mpz_mul_2exp`. -/
  mul2exp : Nat → Nat → Nat
  /-- `mpz_tdiv_q_2exp`. -/
  tdivQ2exp : Nat → Nat → Nat
  /-- The sign of `mpz_cmp(op1, op2)`. -/
  cmp : Nat → Nat → Ordering
  /-- `mpz_sizeinbase(op, 2)`. -/
  sizeinbase2 : Nat → Nat
  /-- `mpz_size`: the number of limbs. -/
  size : Nat → Nat
  /-- `mpz_getlimbn(op, 0)`: the least significant limb. -/
  limb0 : Nat → Nat
  /-- `mpz::of_size_t` on a 64-bit build, `mpz(uint64)`: `mpz_init_set_ui` of the low and high
  32 bits, `mpz_mul_2exp` by 32, `mpz_add`. -/
  ofU64 : Nat → Nat

/-- What GMP's manual says each function computes, on non-negative operands, for limbs of
`k + 1` bits. -/
structure Gmp.Spec (k : Nat) (G : Gmp) : Prop where
  add : ∀ a b, G.add a b = a + b
  sub : ∀ a b, b ≤ a → G.sub a b + b = a
  mul : ∀ a b, G.mul a b = a * b
  /-- `n = q d + r`, `0 ≤ r < |d|` for `n ≥ 0`. -/
  tdiv : ∀ n d, 0 < d → G.tdivQ n d * d + G.tdivR n d = n ∧ G.tdivR n d < d
  /-- The greatest common divisor, `gcd(0, 0) = 0`: a common divisor every common divisor
  divides. -/
  gcd : ∀ a b, G.gcd a b ∣ a ∧ G.gcd a b ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ G.gcd a b
  and : ∀ a b i, (G.and a b).testBit i = (a.testBit i && b.testBit i)
  ior : ∀ a b i, (G.ior a b).testBit i = (a.testBit i || b.testBit i)
  xor : ∀ a b i, (G.xor a b).testBit i = (a.testBit i ^^ b.testBit i)
  powUi : ∀ a e, G.powUi a e = a ^ e
  mul2exp : ∀ a e, G.mul2exp a e = a * 2 ^ e
  /-- `q = trunc(n / 2^e)`: `n = q 2^e + r` with `0 ≤ r < 2^e`. -/
  tdivQ2exp : ∀ n e, ∃ r, r < 2 ^ e ∧ G.tdivQ2exp n e * 2 ^ e + r = n
  cmpLt : ∀ a b, G.cmp a b = .lt ↔ a < b
  cmpEq : ∀ a b, G.cmp a b = .eq ↔ a = b
  /-- Exact for base 2: `2^(s-1) ≤ n < 2^s` for `n > 0`. -/
  sizeinbase2 : ∀ n, 0 < n → 2 ^ (G.sizeinbase2 n - 1) ≤ n ∧ n < 2 ^ G.sizeinbase2 n
  /-- `mpz_size`: `0` for `0`; otherwise the least number of limbs that holds the value. -/
  size_zero : G.size 0 = 0
  size_lt : ∀ n, n < 2 ^ ((k + 1) * G.size n)
  size_min : ∀ n, 0 < n → 2 ^ ((k + 1) * (G.size n - 1)) ≤ n
  limb0 : ∀ n, G.limb0 n = n % 2 ^ (k + 1)
  ofU64 : ∀ v, v < 2 ^ (k + 1) → G.ofU64 v = v

/-! ## Runtime objects -/

/-- `UINT_MAX`, the largest 32-bit `unsigned`. -/
def uintMax : Nat := 4294967295

/-- `LEAN_MAX_SMALL_NAT`, `SIZE_MAX >> 1`, on a `k + 1`-bit machine. -/
def maxSmall (k : Nat) : Nat := (2 ^ (k + 1) - 1) / 2

/-- A runtime `Nat`: a scalar (`lean_box(n)`, the word `2 n + 1`) or an `mpz` object. -/
inductive Obj where
  | small (n : Nat)
  | big (n : Nat)

/-- The number an object denotes. -/
def Obj.val : Obj → Nat
  | .small n => n
  | .big n => n

/-- The object the runtime builds for `n`: boxed iff `n ≤ LEAN_MAX_SMALL_NAT`. -/
def canon (k n : Nat) : Obj := if n ≤ maxSmall k then .small n else .big n

/-- `lean_object` results that may be `lean_internal_panic` instead. -/
inductive Res where
  | ok (o : Obj)
  | panic

section Runtime
variable (k : Nat) (G : Gmp)

/-- The `mpz` value of an object: `mpz::of_size_t(lean_unbox(o))` or `mpz_value(o)`. -/
def toMpz : Obj → Nat
  | .small n => G.ofU64 n
  | .big n => n

/-- `mpz_to_nat`: box when `is_size_t()` (non-negative, at most one limb) and the limb is at most
`LEAN_MAX_SMALL_NAT`. -/
def mpzToNat (m : Nat) : Obj :=
  if G.size m ≤ 1 ∧ G.limb0 m ≤ maxSmall k then .small (G.limb0 m) else .big m

/-- `lean_usize_to_nat`, with `lean_big_usize_to_nat` and `mpz_to_nat_core`. -/
def usizeToNat (n : Nat) : Obj := if n ≤ maxSmall k then .small n else .big (G.ofU64 n)

/-- `lean_nat_add` (`lean_nat_big_add` off the fast path). -/
def natAdd : Obj → Obj → Obj
  | .small a, .small b => usizeToNat k G ((a + b) % 2 ^ (k + 1))
  | .small a, .big b => .big (G.add (G.ofU64 a) b)
  | .big a, .small b => .big (G.add a (G.ofU64 b))
  | .big a, .big b => .big (G.add a b)

/-- `lean_nat_sub` (`lean_nat_big_sub`). -/
def natSub : Obj → Obj → Obj
  | .small a, .small b => if a < b then .small 0 else .small (a - b)
  | .small _, .big _ => .small 0
  | .big a, .small b => mpzToNat k G (G.sub a (G.ofU64 b))
  | .big a, .big b => if G.cmp a b = .lt then .small 0 else mpzToNat k G (G.sub a b)

/-- `lean_nat_mul` (`lean_nat_overflow_mul`, `lean_nat_big_mul`). The fast path multiplies
modulo the word and keeps the product when `r ≤ LEAN_MAX_SMALL_NAT && r / n1 == n2`. -/
def natMul : Obj → Obj → Obj
  | .small a, .small b =>
    if a = 0 then .small a
    else if (a * b) % 2 ^ (k + 1) ≤ maxSmall k ∧ (a * b) % 2 ^ (k + 1) / a = b
    then .small ((a * b) % 2 ^ (k + 1))
    else mpzToNat k G (G.mul (G.ofU64 a) (G.ofU64 b))
  | .small a, .big b => mpzToNat k G (G.mul (G.ofU64 a) b)
  | .big a, .small b => mpzToNat k G (G.mul a (G.ofU64 b))
  | .big a, .big b => .big (G.mul a b)

/-- `lean_nat_div` (`lean_nat_big_div`). -/
def natDiv : Obj → Obj → Obj
  | .small a, .small b => if b = 0 then .small 0 else .small (a / b)
  | .small _, .big _ => .small 0
  | .big a, .small b => if b = 0 then .small b else mpzToNat k G (G.tdivQ a (G.ofU64 b))
  | .big a, .big b => mpzToNat k G (G.tdivQ a b)

/-- `lean_nat_mod` (`lean_nat_big_mod`). -/
def natMod : Obj → Obj → Obj
  | .small a, .small b => if b = 0 then .small a else .small (a % b)
  | .small a, .big _ => .small a
  | .big a, .small b => if b = 0 then .big a else mpzToNat k G (G.tdivR a (G.ofU64 b))
  | .big a, .big b => mpzToNat k G (G.tdivR a b)

/-- `cmp(a, b) == 0`. -/
def ordEq : Ordering → Bool
  | .eq => true
  | _ => false

/-- `cmp(a, b) < 0`. -/
def ordLt : Ordering → Bool
  | .lt => true
  | _ => false

/-- `cmp(a, b) <= 0`. -/
def ordLe : Ordering → Bool
  | .gt => false
  | _ => true

/-- `lean_nat_eq` (`lean_nat_big_eq`): scalars compare as words. -/
def natEq : Obj → Obj → Bool
  | .small a, .small b => decide (2 * a + 1 = 2 * b + 1)
  | .small _, .big _ => false
  | .big _, .small _ => false
  | .big a, .big b => ordEq (G.cmp a b)

/-- `lean_nat_le` (`lean_nat_big_le`): scalars compare as words. -/
def natLe : Obj → Obj → Bool
  | .small a, .small b => decide (2 * a + 1 ≤ 2 * b + 1)
  | .small _, .big _ => true
  | .big _, .small _ => false
  | .big a, .big b => ordLe (G.cmp a b)

/-- `lean_nat_lt` (`lean_nat_big_lt`). -/
def natLt : Obj → Obj → Bool
  | .small a, .small b => decide (2 * a + 1 < 2 * b + 1)
  | .small _, .big _ => true
  | .big _, .small _ => false
  | .big a, .big b => ordLt (G.cmp a b)

/-- `lean_nat_land`: on two scalars, `&` of the tagged words, read back as a scalar. -/
def natLand : Obj → Obj → Obj
  | .small a, .small b => .small (((2 * a + 1) &&& (2 * b + 1)) / 2)
  | .small a, .big b => mpzToNat k G (G.and (G.ofU64 a) b)
  | .big a, .small b => mpzToNat k G (G.and a (G.ofU64 b))
  | .big a, .big b => mpzToNat k G (G.and a b)

/-- `lean_nat_lor`: on two scalars, `|` of the tagged words. -/
def natLor : Obj → Obj → Obj
  | .small a, .small b => .small (((2 * a + 1) ||| (2 * b + 1)) / 2)
  | .small a, .big b => mpzToNat k G (G.ior (G.ofU64 a) b)
  | .big a, .small b => mpzToNat k G (G.ior a (G.ofU64 b))
  | .big a, .big b => mpzToNat k G (G.ior a b)

/-- `lean_nat_lxor`: on two scalars, `lean_box(lean_unbox(a1) ^ lean_unbox(a2))`. -/
def natXor : Obj → Obj → Obj
  | .small a, .small b => .small (a ^^^ b)
  | .small a, .big b => mpzToNat k G (G.xor (G.ofU64 a) b)
  | .big a, .small b => mpzToNat k G (G.xor a (G.ofU64 b))
  | .big a, .big b => mpzToNat k G (G.xor a b)

/-- `lean_nat_gcd`: always through `mpz_gcd`. -/
def natGcd (a b : Obj) : Obj := mpzToNat k G (G.gcd (toMpz G a) (toMpz G b))

/-- `mpz::log2`: `mpz_sizeinbase(·, 2) - 1`, `0` for `0`. -/
def mpzLog2 (m : Nat) : Nat := if m = 0 then 0 else G.sizeinbase2 m - 1

/-- `lean_nat_shiftr`, with `lean_nat_big_shiftr`: a scalar shift of at least the word width
gives `0`; a big shift gives `0`; a shift above `UINT_MAX` panics unless it clears every bit. -/
def natShiftr : Obj → Obj → Res
  | .small a, .small s => .ok (.small (if s < k + 1 then a / 2 ^ s else 0))
  | _, .big _ => .ok (.small 0)
  | .big a, .small s =>
    if uintMax < s then (if s ≤ mpzLog2 G a then .panic else .ok (.small 0))
    else .ok (mpzToNat k G (G.tdivQ2exp a s))

/-- `lean_nat_shiftl`: `0` for a scalar `0`; otherwise the shift must be a scalar of at most
`UINT_MAX`, else `lean_internal_panic`. -/
def natShiftl (a s : Obj) : Res :=
  match a with
  | .small 0 => .ok (.small 0)
  | _ => match s with
    | .big _ => .panic
    | .small s => if uintMax < s then .panic else .ok (mpzToNat k G (G.mul2exp (toMpz G a) s))

/-- `lean_nat_pow` at 470d5ce: an exponent that is not a scalar of at most `UINT_MAX` gives
`0 ^ e = 0` and `1 ^ e = 1` for a scalar base and panics otherwise. -/
def natPow (a e : Obj) : Res :=
  let large : Bool := match e with
    | .big _ => true
    | .small e => decide (uintMax < e)
  if large then
    match a with
    | .small 0 => .ok (.small 0)
    | .small 1 => .ok (.small 1)
    | _ => .panic
  else .ok (mpzToNat k G (G.powUi (toMpz G a) e.val))

/-- `lean_nat_size_in_bytes`: one word for a scalar, `mpz_size` limbs of `wb` bytes otherwise. -/
def sizeBytes (wb : Nat) : Obj → Nat
  | .small _ => wb
  | .big m => G.size m * wb

end Runtime

/-! ## The kernel: type_checker.cpp at 470d5ce -/

/-- Outcomes of `reduce_nat` and its helpers: `none_expr()`, `some_expr(e)`, a
`kernel_exception` (a guard), or `lean_internal_panic` (the process exits). -/
inductive Out where
  | none
  | val (e : Expr)
  | exc
  | abort

/-- `e == mk_constant(n)`: the constant `n` with no universe levels, as
`new_persistent_expr_const` builds the kernel's `g_nat_*` and `mk_bool_*` builds `Bool.true`. -/
def isConstNamed (e : Expr) (n : Name) : Bool :=
  match e with
  | .const m [] => decide (m = n)
  | _ => false

def natZeroN : Name := ["Nat", "zero"]
def natSuccN : Name := ["Nat", "succ"]
def natAddN : Name := ["Nat", "add"]
def natSubN : Name := ["Nat", "sub"]
def natMulN : Name := ["Nat", "mul"]
def natPowN : Name := ["Nat", "pow"]
def natGcdN : Name := ["Nat", "gcd"]
def natModN : Name := ["Nat", "mod"]
def natDivN : Name := ["Nat", "div"]
def natBeqN : Name := ["Nat", "beq"]
def natBleN : Name := ["Nat", "ble"]
def natLandN : Name := ["Nat", "land"]
def natLorN : Name := ["Nat", "lor"]
def natXorN : Name := ["Nat", "xor"]
def natShiftLeftN : Name := ["Nat", "shiftLeft"]
def natShiftRightN : Name := ["Nat", "shiftRight"]

/-- `mk_bool_true()` and `mk_bool_false()` (src/library/util.cpp). -/
def boolExpr (b : Bool) : Expr :=
  if b then .const ["Bool", "true"] [] else .const ["Bool", "false"] []

/-- `is_nat_lit_ext(e)` (`e == Nat.zero || is_nat_lit(e)`) and `get_nat_val(e)`. -/
def litExt (e : Expr) : Option Nat :=
  match e with
  | .lit n => some n
  | e => if isConstNamed e natZeroN then some 0 else none

section Kernel
variable (k : Nat) (G : Gmp) (wb M : Nat) (whnf : Expr → Expr)

/-- `nat(static_cast<unsigned long>(UINT_MAX))`. -/
def uintObj : Obj := usizeToNat k G uintMax

/-- `v.is_zero()`: a scalar `0`. -/
def isZeroObj : Obj → Bool
  | .small 0 => true
  | _ => false

/-- `reduce_bin_nat_op(f, e, check_size)` on the arguments `a`, `b` of `e`: both must reduce to
literals; with `check_size`, a result of more than `M` bytes raises (`check_nat_size`). -/
def reduceBin (op : Obj → Obj → Obj) (chk : Bool) (a b : Expr) : Out :=
  match litExt (whnf a), litExt (whnf b) with
  | some x, some y =>
    if chk && decide (M < sizeBytes G wb (op (canon k x) (canon k y))) then .exc
    else .val (.lit (op (canon k x) (canon k y)).val)
  | _, _ => .none

/-- `reduce_bin_nat_op(lean_nat_shiftr, e)`: no size check; the runtime may panic. -/
def reduceShiftr (a b : Expr) : Out :=
  match litExt (whnf a), litExt (whnf b) with
  | some x, some y =>
    match natShiftr k G (canon k x) (canon k y) with
    | .ok r => .val (.lit r.val)
    | .panic => .abort
  | _, _ => .none

/-- `reduce_pow`: `get_count_arg` raises when the exponent exceeds `UINT_MAX`; a base above `1`
raises when `nat_size_in_bytes(base) > g_nat_max_size / k`. -/
def reducePow (a b : Expr) : Out :=
  match litExt (whnf a), litExt (whnf b) with
  | some x, some y =>
    if natLt G (uintObj k G) (canon k y) then .exc
    else if natLt G (.small 1) (canon k x) && decide ((canon k y).val ≠ 0)
        && decide (M / (canon k y).val < sizeBytes G wb (canon k x)) then .exc
    else match natPow k G (canon k x) (canon k y) with
      | .ok r => .val (.lit r.val)
      | .panic => .abort
  | _, _ => .none

/-- The tail of `reduce_shiftLeft`: `lean_nat_shiftl`. -/
def runShiftl (v sh : Obj) : Out :=
  match natShiftl k G v sh with
  | .ok r => .val (.lit r.val)
  | .panic => .abort

/-- `reduce_shiftLeft`: for a nonzero value, `get_count_arg` on the shift, then
`check_nat_size(nat_size_in_bytes(v) + k / 8 + 1)`. -/
def reduceShiftLeft (a b : Expr) : Out :=
  match litExt (whnf a), litExt (whnf b) with
  | some x, some y =>
    if isZeroObj (canon k x) then runShiftl k G (canon k x) (canon k y)
    else if natLt G (uintObj k G) (canon k y) then .exc
    else if M < sizeBytes G wb (canon k x) + (canon k y).val / 8 + 1 then .exc
    else runShiftl k G (canon k x) (canon k y)
  | _, _ => .none

/-- `reduce_bin_nat_pred(f, e)`: `Bool.true` or `Bool.false`. -/
def reducePred (p : Obj → Obj → Bool) (a b : Expr) : Out :=
  match litExt (whnf a), litExt (whnf b) with
  | some x, some y => .val (boolExpr (p (canon k x) (canon k y)))
  | _, _ => .none

/-- The `Nat.succ` case of `reduce_nat`: `v + nat(1)`, then `check_nat_size`. -/
def reduceSucc (a : Expr) : Out :=
  match litExt (whnf a) with
  | some x =>
    if M < sizeBytes G wb (natAdd k G (canon k x) (.small 1)) then .exc
    else .val (.lit (natAdd k G (canon k x) (.small 1)).val)
  | none => .none

/-- The two-argument dispatch of `reduce_nat`, in the order of the C++. -/
def reduceNat2 (g a b : Expr) : Out :=
  if isConstNamed g natAddN then reduceBin k G wb M whnf (natAdd k G) true a b
  else if isConstNamed g natSubN then reduceBin k G wb M whnf (natSub k G) true a b
  else if isConstNamed g natMulN then reduceBin k G wb M whnf (natMul k G) true a b
  else if isConstNamed g natPowN then reducePow k G wb M whnf a b
  else if isConstNamed g natGcdN then reduceBin k G wb M whnf (natGcd k G) false a b
  else if isConstNamed g natModN then reduceBin k G wb M whnf (natMod k G) false a b
  else if isConstNamed g natDivN then reduceBin k G wb M whnf (natDiv k G) false a b
  else if isConstNamed g natBeqN then reducePred k whnf (natEq G) a b
  else if isConstNamed g natBleN then reducePred k whnf (natLe G) a b
  else if isConstNamed g natLandN then reduceBin k G wb M whnf (natLand k G) false a b
  else if isConstNamed g natLorN then reduceBin k G wb M whnf (natLor k G) false a b
  else if isConstNamed g natXorN then reduceBin k G wb M whnf (natXor k G) false a b
  else if isConstNamed g natShiftLeftN then reduceShiftLeft k G wb M whnf a b
  else if isConstNamed g natShiftRightN then reduceShiftr k G whnf a b
  else .none

/-- `reduce_nat(e)`: one argument (`Nat.succ`) or two, by `get_app_num_args`. -/
def reduceNat : Expr → Out
  | .app (.app (.app _ _) _) _ => .none
  | .app (.app g a) b => reduceNat2 k G wb M whnf g a b
  | .app f a => if isConstNamed f natSuccN then reduceSucc k G wb M whnf a else .none
  | _ => .none

/-- `infer_lit` on a `Nat` literal: `Nat`, unless the literal exceeds `M` bytes. -/
def inferLit (n : Nat) : Out :=
  if M < sizeBytes G wb (canon k n) then .exc else .val (.const ["Nat"] [])

end Kernel

/-! ## Before #14849: type_checker.cpp at v4.33.0 (d8b1897)

No size checks, no `infer_lit` bound; `reduce_pow` declines (falls back to unfolding) when the
exponent exceeds `ReducePowMaxExp`, `1 << 24`; `Nat.shiftLeft` goes straight to
`lean_nat_shiftl`. The runtime primitives are the pin's: the only change between the tags in
`lean_nat_*` is `lean_nat_pow`'s large-exponent branch, which an exponent of at most `2 ^ 24`
never takes. -/

section PreFix
variable (k : Nat) (G : Gmp) (whnf : Expr → Expr)

/-- `ReducePowMaxExp`, `1<<24`. -/
def reducePowMaxExp : Nat := 16777216

/-- v4.33.0 `reduce_bin_nat_op`, for a primitive that may panic. -/
def reduceBinPre (op : Obj → Obj → Res) (a b : Expr) : Out :=
  match litExt (whnf a), litExt (whnf b) with
  | some x, some y =>
    match op (canon k x) (canon k y) with
    | .ok r => .val (.lit r.val)
    | .panic => .abort
  | _, _ => .none

/-- v4.33.0 `reduce_pow`. -/
def reducePowPre (a b : Expr) : Out :=
  match litExt (whnf a), litExt (whnf b) with
  | some x, some y =>
    if natLt G (usizeToNat k G reducePowMaxExp) (canon k y) then .none
    else match natPow k G (canon k x) (canon k y) with
      | .ok r => .val (.lit r.val)
      | .panic => .abort
  | _, _ => .none

/-- v4.33.0 `reduce_nat`. -/
def reduceNatPre : Expr → Out
  | .app (.app (.app _ _) _) _ => .none
  | .app (.app g a) b =>
    if isConstNamed g natAddN then reduceBinPre k whnf (fun x y => .ok (natAdd k G x y)) a b
    else if isConstNamed g natSubN then reduceBinPre k whnf (fun x y => .ok (natSub k G x y)) a b
    else if isConstNamed g natMulN then reduceBinPre k whnf (fun x y => .ok (natMul k G x y)) a b
    else if isConstNamed g natPowN then reducePowPre k G whnf a b
    else if isConstNamed g natGcdN then reduceBinPre k whnf (fun x y => .ok (natGcd k G x y)) a b
    else if isConstNamed g natModN then reduceBinPre k whnf (fun x y => .ok (natMod k G x y)) a b
    else if isConstNamed g natDivN then reduceBinPre k whnf (fun x y => .ok (natDiv k G x y)) a b
    else if isConstNamed g natBeqN then reducePred k whnf (natEq G) a b
    else if isConstNamed g natBleN then reducePred k whnf (natLe G) a b
    else if isConstNamed g natLandN then
      reduceBinPre k whnf (fun x y => .ok (natLand k G x y)) a b
    else if isConstNamed g natLorN then reduceBinPre k whnf (fun x y => .ok (natLor k G x y)) a b
    else if isConstNamed g natXorN then reduceBinPre k whnf (fun x y => .ok (natXor k G x y)) a b
    else if isConstNamed g natShiftLeftN then reduceBinPre k whnf (natShiftl k G) a b
    else if isConstNamed g natShiftRightN then reduceBinPre k whnf (natShiftr k G) a b
    else .none
  | .app f a =>
    if isConstNamed f natSuccN then
      match litExt (whnf a) with
      | some x => .val (.lit (natAdd k G (canon k x) (.small 1)).val)
      | none => .none
    else .none
  | _ => .none

/-- v4.33.0 `infer_type_core` on a `Nat` literal: `lit_type`, no bound. -/
def inferLitPre (_ : Nat) : Out := .val (.const ["Nat"] [])

end PreFix

/-! ## Literals and constructors: `nat_lit_to_constructor`, `is_nat_zero`, `is_nat_succ`,
`is_def_eq_offset` -/

/-- The number a term in literal-or-constructor form denotes: a literal, `Nat.zero`, or
`Nat.succ` of such a term. -/
def denote : Expr → Option Nat
  | .lit v => some v
  | .app f a => if isConstNamed f natSuccN then (denote a).map (· + 1) else none
  | e => if isConstNamed e natZeroN then some 0 else none

/-- `nat_lit_to_constructor` (inductive.cpp), on a literal. -/
def natLitToConstructor (v : Nat) : Expr :=
  if v = 0 then .const natZeroN [] else .app (.const natSuccN []) (.lit (v - 1))

/-- `is_nat_zero`. -/
def isNatZero (t : Expr) : Bool :=
  isConstNamed t natZeroN || (match t with | .lit v => decide (v = 0) | _ => false)

/-- `is_nat_succ`: the predecessor of a nonzero literal, or the argument of `Nat.succ`. -/
def isNatSucc (t : Expr) : Option Expr :=
  match t with
  | .lit v => if v = 0 then none else some (.lit (v - 1))
  | .app f a => if isConstNamed f natSuccN then some a else none
  | _ => none

/-- `is_def_eq_offset`, with `is_def_eq_core` as the oracle `D`; `none` is `l_undef`. -/
def isDefEqOffset (D : Expr → Expr → Bool) (t s : Expr) : Option Bool :=
  if isNatZero t && isNatZero s then some true
  else match isNatSucc t, isNatSucc s with
    | some pt, some ps => some (D pt ps)
    | _, _ => none


/-! ## Arithmetic facts, proved without `omega` -/

theorem two_pow_succ' (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_two]

theorem maxSmall_succ (k : Nat) : maxSmall k + 1 = 2 ^ k := by
  unfold maxSmall
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ k = s + 1 := ⟨2 ^ k - 1, (Nat.sub_add_cancel hp).symm⟩
  rw [two_pow_succ', hs]
  have h1 : s + 1 + (s + 1) - 1 = 2 * s + 1 := by
    show Nat.succ (s + 1 + s) - 1 = 2 * s + 1
    rw [Nat.succ_sub_one, Nat.two_mul, Nat.add_right_comm]
  rw [h1, Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt Nat.one_lt_two, Nat.add_zero]

theorem le_maxSmall_iff {k n : Nat} : n ≤ maxSmall k ↔ n < 2 ^ k := by
  rw [← maxSmall_succ]; exact Nat.lt_succ_iff.symm

theorem lt_word_of_lt {k n : Nat} (h : n < 2 ^ k) : n < 2 ^ (k + 1) :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ k))

theorem add_lt_word {k a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : a + b < 2 ^ (k + 1) := by
  rw [two_pow_succ']; exact Nat.add_lt_add ha hb

theorem one_le_two_pow (k : Nat) : 1 ≤ 2 ^ k := Nat.two_pow_pos k

/-- A wrapped product is strictly smaller than the true one, so the test `r / n1 == n2` of
`lean_nat_mul` holds only when no wrap occurred. -/
theorem mul_wrap_exact {a b W : Nat} (hq : (a * b) % W / a = b) : (a * b) % W = a * b := by
  apply Nat.le_antisymm (Nat.mod_le _ _)
  have h := Nat.div_mul_le_self ((a * b) % W) a
  rw [hq, Nat.mul_comm] at h
  exact h

theorem lt_of_mul_lt_mul_left' {a b c : Nat} (h : a * b < a * c) : b < c :=
  Nat.lt_of_not_le fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left a h'))

theorem eq_sub_of_add_eq' {a b c : Nat} (h : a + b = c) : a = c - b := by
  have := Nat.add_sub_cancel a b; rw [h] at this; exact this.symm

/-! `Nat.gcd` facts from its defining equations alone: core's `Nat.gcd_dvd_left` and the lemmas
built on it reach `Nat.gcd_zero_right`, whose proof makes the kernel evaluate `Nat.gcd` on
numerals, through GMP (tests/KernelExposure.lean). -/

theorem gcd_rec' {m : Nat} (n : Nat) (hm : 0 < m) : Nat.gcd m n = Nat.gcd (n % m) m := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m => exact Nat.gcd_succ m n

theorem gcd_dvd' (m n : Nat) : Nat.gcd m n ∣ m ∧ Nat.gcd m n ∣ n := by
  induction m, n using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left]; exact ⟨Nat.dvd_zero n, Nat.dvd_refl n⟩
  | H1 m n hm ih =>
    rw [gcd_rec' n hm]
    exact ⟨ih.2, (Nat.dvd_mod_iff ih.2).mp ih.1⟩

theorem dvd_gcd' {c : Nat} (m n : Nat) : c ∣ m → c ∣ n → c ∣ Nat.gcd m n := by
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ hn; rw [Nat.gcd_zero_left]; exact hn
  | H1 m n hm ih =>
    intro h1 h2
    rw [gcd_rec' n hm]
    exact ih ((Nat.dvd_mod_iff h1).mpr h2) h1

theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem two_mul_add_one_inj {a b : Nat} : 2 * a + 1 = 2 * b + 1 ↔ a = b :=
  ⟨fun h => Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two (Nat.add_right_cancel h),
   fun h => h ▸ rfl⟩

theorem two_mul_add_one_le {a b : Nat} : 2 * a + 1 ≤ 2 * b + 1 ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right h) Nat.zero_lt_two,
   fun h => Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1⟩

theorem two_mul_add_one_lt {a b : Nat} : 2 * a + 1 < 2 * b + 1 ↔ a < b :=
  ⟨fun h => lt_of_mul_lt_mul_left' (Nat.lt_of_add_lt_add_right h),
   fun h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h Nat.zero_lt_two) 1⟩

theorem two_mul_add_one_div (a : Nat) : (2 * a + 1) / 2 = a := by
  rw [Nat.mul_add_div Nat.zero_lt_two, Nat.div_eq_of_lt Nat.one_lt_two, Nat.add_zero]

theorem testBit_two_mul_add_one_zero (a : Nat) : (2 * a + 1).testBit 0 = true := by
  rw [Nat.testBit_zero, Nat.mul_add_mod]; rfl

theorem testBit_two_mul_add_one_succ (a i : Nat) : (2 * a + 1).testBit (i + 1) = a.testBit i := by
  rw [Nat.testBit_succ, two_mul_add_one_div]

/-- The tag bit survives `&`: `(2a+1) & (2b+1) = 2 (a & b) + 1`. -/
theorem land_tagged (a b : Nat) : ((2 * a + 1) &&& (2 * b + 1)) / 2 = a &&& b := by
  have : (2 * a + 1) &&& (2 * b + 1) = 2 * (a &&& b) + 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => rw [Nat.testBit_and, testBit_two_mul_add_one_zero, testBit_two_mul_add_one_zero,
        testBit_two_mul_add_one_zero]; rfl
    | succ i => rw [Nat.testBit_and, testBit_two_mul_add_one_succ, testBit_two_mul_add_one_succ,
        testBit_two_mul_add_one_succ, Nat.testBit_and]
  rw [this, two_mul_add_one_div]

/-- The tag bit survives `|`: `(2a+1) | (2b+1) = 2 (a | b) + 1`. -/
theorem lor_tagged (a b : Nat) : ((2 * a + 1) ||| (2 * b + 1)) / 2 = a ||| b := by
  have : (2 * a + 1) ||| (2 * b + 1) = 2 * (a ||| b) + 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero => rw [Nat.testBit_or, testBit_two_mul_add_one_zero, testBit_two_mul_add_one_zero,
        testBit_two_mul_add_one_zero]; rfl
    | succ i => rw [Nat.testBit_or, testBit_two_mul_add_one_succ, testBit_two_mul_add_one_succ,
        testBit_two_mul_add_one_succ, Nat.testBit_or]
  rw [this, two_mul_add_one_div]

/-! ## Canonical objects -/

theorem canon_val (k n : Nat) : (canon k n).val = n := by
  unfold canon; split <;> rfl

theorem canon_of_lt {k n : Nat} (h : n < 2 ^ k) : canon k n = .small n := by
  unfold canon; rw [ite_eq_left (le_maxSmall_iff.mpr h)]

theorem canon_of_ge {k n : Nat} (h : 2 ^ k ≤ n) : canon k n = .big n := by
  unfold canon; rw [ite_eq_right (fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (le_maxSmall_iff.mp h') h))]

theorem canon_cases (k n : Nat) :
    (n < 2 ^ k ∧ canon k n = .small n) ∨ (2 ^ k ≤ n ∧ canon k n = .big n) := by
  cases Nat.lt_or_ge n (2 ^ k) with
  | inl h => exact .inl ⟨h, canon_of_lt h⟩
  | inr h => exact .inr ⟨h, canon_of_ge h⟩

section Spec
variable {k : Nat} {G : Gmp} (hG : G.Spec k)
include hG

theorem size_le_one_iff (m : Nat) : G.size m ≤ 1 ↔ m < 2 ^ (k + 1) := by
  constructor
  · intro h
    have := hG.size_lt m
    refine Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
    have := Nat.mul_le_mul_left (k + 1) h
    rw [Nat.mul_one] at this; exact this
  · intro h
    cases Nat.eq_zero_or_pos m with
    | inl h0 => rw [h0, hG.size_zero]; exact Nat.zero_le 1
    | inr hpos =>
      apply Nat.le_of_not_lt; intro hlt
      have h1 : 1 ≤ G.size m - 1 := Nat.le_sub_of_add_le hlt
      have h2 := hG.size_min m hpos
      have h3 : 2 ^ (k + 1) ≤ 2 ^ ((k + 1) * (G.size m - 1)) := by
        apply Nat.pow_le_pow_right Nat.zero_lt_two
        have := Nat.mul_le_mul_left (k + 1) h1; rw [Nat.mul_one] at this; exact this
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans h3 h2))

/-- `mpz_to_nat` builds the canonical object. -/
theorem mpzToNat_eq (m : Nat) : mpzToNat k G m = canon k m := by
  unfold mpzToNat
  rw [hG.limb0]
  cases canon_cases k m with
  | inl h =>
    rw [h.2, Nat.mod_eq_of_lt (lt_word_of_lt h.1),
      ite_eq_left ⟨(size_le_one_iff hG m).mpr (lt_word_of_lt h.1), le_maxSmall_iff.mpr h.1⟩]
  | inr h =>
    rw [h.2, ite_eq_right]
    intro ⟨hs, hl⟩
    rw [Nat.mod_eq_of_lt ((size_le_one_iff hG m).mp hs)] at hl
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (le_maxSmall_iff.mp hl) h.1)

theorem toMpz_canon (x : Nat) : toMpz G (canon k x) = x := by
  cases canon_cases k x with
  | inl h => rw [h.2]; exact hG.ofU64 x (lt_word_of_lt h.1)
  | inr h => rw [h.2]; rfl

theorem ofU64_small {x : Nat} (h : x < 2 ^ k) : G.ofU64 x = x := hG.ofU64 x (lt_word_of_lt h)

theorem usizeToNat_eq {n : Nat} (h : n < 2 ^ (k + 1)) : usizeToNat k G n = canon k n := by
  unfold usizeToNat canon; split
  · rfl
  · rw [hG.ofU64 n h]

theorem tdiv_eq {n d : Nat} (hd : 0 < d) : G.tdivQ n d = n / d ∧ G.tdivR n d = n % d := by
  have ⟨h1, h2⟩ := hG.tdiv n d hd
  have := (Nat.div_mod_unique hd (a := n) (d := G.tdivQ n d) (c := G.tdivR n d)).mpr
    ⟨by rw [Nat.mul_comm, Nat.add_comm]; exact h1, h2⟩
  exact ⟨this.1.symm, this.2.symm⟩

theorem gcd_eq (a b : Nat) : G.gcd a b = Nat.gcd a b := by
  have ⟨ha, hb, hc⟩ := hG.gcd a b
  exact Nat.dvd_antisymm (dvd_gcd' a b ha hb) (hc _ (gcd_dvd' a b).1 (gcd_dvd' a b).2)

theorem and_eq (a b : Nat) : G.and a b = a &&& b :=
  Nat.eq_of_testBit_eq fun i => by rw [hG.and, Nat.testBit_and]

theorem ior_eq (a b : Nat) : G.ior a b = a ||| b :=
  Nat.eq_of_testBit_eq fun i => by rw [hG.ior, Nat.testBit_or]

theorem xor_eq (a b : Nat) : G.xor a b = a ^^^ b :=
  Nat.eq_of_testBit_eq fun i => by rw [hG.xor, Nat.testBit_xor]

theorem tdivQ2exp_eq (n e : Nat) : G.tdivQ2exp n e = n / 2 ^ e := by
  obtain ⟨r, hr, h⟩ := hG.tdivQ2exp n e
  have := (Nat.div_mod_unique (Nat.two_pow_pos e) (a := n) (d := G.tdivQ2exp n e) (c := r)).mpr
    ⟨by rw [Nat.mul_comm, Nat.add_comm]; exact h, hr⟩
  exact this.1.symm

theorem cmp_gt {a b : Nat} (h : G.cmp a b = .gt) : b < a := by
  have h1 : ¬ a < b := fun h' => by rw [(hG.cmpLt a b).mpr h'] at h; cases h
  have h2 : a ≠ b := fun h' => by rw [(hG.cmpEq a b).mpr h'] at h; cases h
  exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)

end Spec

/-! ## The runtime primitives compute the Prelude's functions -/

section Prims
variable {k : Nat} {G : Gmp} (hG : G.Spec k)
include hG

theorem natAdd_canon (x y : Nat) :
    natAdd k G (canon k x) (canon k y) = canon k (Nat.add x y) := by
  show _ = canon k (x + y)
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natAdd]
  · rw [Nat.mod_eq_of_lt (add_lt_word hx hy), usizeToNat_eq hG (add_lt_word hx hy)]
  · rw [hG.add, ofU64_small hG hx, canon_of_ge (Nat.le_trans hy (Nat.le_add_left y x))]
  · rw [hG.add, ofU64_small hG hy, canon_of_ge (Nat.le_trans hx (Nat.le_add_right x y))]
  · rw [hG.add, canon_of_ge (Nat.le_trans hx (Nat.le_add_right x y))]

theorem natSub_canon (x y : Nat) :
    natSub k G (canon k x) (canon k y) = canon k (Nat.sub x y) := by
  show _ = canon k (x - y)
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natSub]
  · split
    · rename_i h
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h), canon_of_lt (Nat.two_pow_pos k)]
    · rw [canon_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le x y) hx)]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hx hy)),
      canon_of_lt (Nat.two_pow_pos k)]
  · have hyx : y ≤ x := Nat.le_of_lt (Nat.lt_of_lt_of_le hy hx)
    rw [ofU64_small hG hy, mpzToNat_eq hG,
      eq_sub_of_add_eq' (hG.sub x y hyx)]
  · split
    · rename_i h
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt ((hG.cmpLt x y).mp h)),
        canon_of_lt (Nat.two_pow_pos k)]
    · rename_i h
      have hyx : y ≤ x := Nat.le_of_not_lt (fun h' => h ((hG.cmpLt x y).mpr h'))
      rw [mpzToNat_eq hG, eq_sub_of_add_eq' (hG.sub x y hyx)]

theorem natMul_canon (x y : Nat) :
    natMul k G (canon k x) (canon k y) = canon k (Nat.mul x y) := by
  show _ = canon k (x * y)
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natMul]
  · split
    · rename_i h0; subst h0; rw [Nat.zero_mul, canon_of_lt (Nat.two_pow_pos k)]
    · split
      · rename_i _ h
        have he := mul_wrap_exact h.2
        rw [he] at h ⊢
        rw [canon_of_lt (le_maxSmall_iff.mp h.1)]
      · rw [ofU64_small hG hx, ofU64_small hG hy, hG.mul, mpzToNat_eq hG]
  · rw [ofU64_small hG hx, hG.mul, mpzToNat_eq hG]
  · rw [ofU64_small hG hy, hG.mul, mpzToNat_eq hG]
  · have hx1 : 0 < x := Nat.lt_of_lt_of_le (Nat.two_pow_pos k) hx
    rw [hG.mul, canon_of_ge (Nat.le_trans hy (Nat.le_mul_of_pos_left y hx1))]

theorem natDiv_canon (x y : Nat) :
    natDiv k G (canon k x) (canon k y) = canon k (Nat.div x y) := by
  show _ = canon k (x / y)
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natDiv]
  · split
    · rename_i h0; subst h0; rw [Nat.div_zero, canon_of_lt (Nat.two_pow_pos k)]
    · rw [canon_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx)]
  · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx hy), canon_of_lt (Nat.two_pow_pos k)]
  · split
    · rename_i h0; subst h0; rw [Nat.div_zero, canon_of_lt (Nat.two_pow_pos k)]
    · rename_i h0
      rw [ofU64_small hG hy, mpzToNat_eq hG, (tdiv_eq hG (Nat.pos_of_ne_zero h0)).1]
  · rw [mpzToNat_eq hG, (tdiv_eq hG (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) hy)).1]

theorem natMod_canon (x y : Nat) :
    natMod k G (canon k x) (canon k y) = canon k (Nat.mod x y) := by
  show _ = canon k (x % y)
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natMod]
  · split
    · rename_i h0; subst h0; rw [Nat.mod_zero, canon_of_lt hx]
    · rw [canon_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le x y) hx)]
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hy), canon_of_lt hx]
  · split
    · rename_i h0; subst h0; rw [Nat.mod_zero, canon_of_ge hx]
    · rename_i h0
      rw [ofU64_small hG hy, mpzToNat_eq hG, (tdiv_eq hG (Nat.pos_of_ne_zero h0)).2]
  · rw [mpzToNat_eq hG, (tdiv_eq hG (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) hy)).2]

theorem natEq_canon (x y : Nat) : natEq G (canon k x) (canon k y) = Nat.beq x y := by
  apply bool_eq_of_iff
  rw [Nat.beq_eq]
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natEq]
  · rw [decide_eq_true_iff]; exact two_mul_add_one_inj
  · exact ⟨(fun h => nomatch h), fun h => absurd (h ▸ hx) (Nat.not_lt.mpr hy)⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd (h ▸ hy) (Nat.not_lt.mpr hx)⟩
  · rw [← hG.cmpEq x y]; cases G.cmp x y <;> simp [ordEq]

theorem natLe_canon (x y : Nat) : natLe G (canon k x) (canon k y) = Nat.ble x y := by
  apply bool_eq_of_iff
  rw [Nat.ble_eq]
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natLe]
  · rw [decide_eq_true_iff]; exact two_mul_add_one_le
  · exact ⟨fun _ => Nat.le_of_lt (Nat.lt_of_lt_of_le hx hy), fun _ => by trivial⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd (Nat.lt_of_le_of_lt h hy) (Nat.not_lt.mpr hx)⟩
  · constructor
    · intro h
      cases hc : G.cmp x y with
      | lt => exact Nat.le_of_lt ((hG.cmpLt x y).mp hc)
      | eq => exact Nat.le_of_eq ((hG.cmpEq x y).mp hc)
      | gt => rw [hc] at h; cases h
    · intro h
      cases hc : G.cmp x y with
      | gt => exact absurd h (Nat.not_le.mpr (cmp_gt hG hc))
      | _ => rfl

theorem natLt_canon (x y : Nat) : natLt G (canon k x) (canon k y) = decide (x < y) := by
  apply bool_eq_of_iff
  rw [decide_eq_true_iff]
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natLt]
  · rw [decide_eq_true_iff]; exact two_mul_add_one_lt
  · exact ⟨fun _ => Nat.lt_of_lt_of_le hx hy, fun _ => by trivial⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd (Nat.lt_trans h hy) (Nat.not_lt.mpr hx)⟩
  · rw [← hG.cmpLt x y]; cases G.cmp x y <;> simp [ordLt]

theorem natLand_canon (x y : Nat) :
    natLand k G (canon k x) (canon k y) = canon k (Nat.land x y) := by
  show _ = canon k (x &&& y)
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natLand]
  · rw [land_tagged, canon_of_lt (Nat.and_lt_two_pow x hy)]
  · rw [ofU64_small hG hx, and_eq hG, mpzToNat_eq hG]
  · rw [ofU64_small hG hy, and_eq hG, mpzToNat_eq hG]
  · rw [and_eq hG, mpzToNat_eq hG]

theorem natLor_canon (x y : Nat) :
    natLor k G (canon k x) (canon k y) = canon k (Nat.lor x y) := by
  show _ = canon k (x ||| y)
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natLor]
  · rw [lor_tagged, canon_of_lt (Nat.or_lt_two_pow hx hy)]
  · rw [ofU64_small hG hx, ior_eq hG, mpzToNat_eq hG]
  · rw [ofU64_small hG hy, ior_eq hG, mpzToNat_eq hG]
  · rw [ior_eq hG, mpzToNat_eq hG]

theorem natXor_canon (x y : Nat) :
    natXor k G (canon k x) (canon k y) = canon k (Nat.xor x y) := by
  show _ = canon k (x ^^^ y)
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natXor]
  · rw [canon_of_lt (Nat.xor_lt_two_pow hx hy)]
  · rw [ofU64_small hG hx, xor_eq hG, mpzToNat_eq hG]
  · rw [ofU64_small hG hy, xor_eq hG, mpzToNat_eq hG]
  · rw [xor_eq hG, mpzToNat_eq hG]

theorem natGcd_canon (x y : Nat) :
    natGcd k G (canon k x) (canon k y) = canon k (Nat.gcd x y) := by
  unfold natGcd; rw [toMpz_canon hG, toMpz_canon hG, gcd_eq hG, mpzToNat_eq hG]

theorem natPow_canon {x y : Nat} (hy : y ≤ uintMax) (hk : uintMax < 2 ^ k) :
    natPow k G (canon k x) (canon k y) = .ok (canon k (Nat.pow x y)) := by
  have hys : y < 2 ^ k := Nat.lt_of_le_of_lt hy hk
  unfold natPow
  rw [canon_of_lt hys]
  simp only [Nat.not_lt.mpr hy, decide_false, Bool.false_eq_true, ↓reduceIte]
  rw [← canon_of_lt hys, canon_val, toMpz_canon hG, hG.powUi, mpzToNat_eq hG]; rfl

theorem natShiftl_canon {x y : Nat} (hxy : x = 0 ∨ y ≤ uintMax) (hk : uintMax < 2 ^ k) :
    natShiftl k G (canon k x) (canon k y) = .ok (canon k (Nat.shiftLeft x y)) := by
  show _ = Res.ok (canon k (x <<< y))
  cases Nat.eq_zero_or_pos x with
  | inl h0 =>
    subst h0; rw [Nat.zero_shiftLeft, canon_of_lt (Nat.two_pow_pos k)]; rfl
  | inr hpos =>
    have hy : y ≤ uintMax := hxy.resolve_left (Nat.ne_of_gt hpos)
    have hys : y < 2 ^ k := Nat.lt_of_le_of_lt hy hk
    have hrun : natShiftl k G (canon k x) (.small y) =
        Res.ok (mpzToNat k G (G.mul2exp (toMpz G (canon k x)) y)) := by
      unfold natShiftl
      rcases canon_cases k x with ⟨_, ex⟩ | ⟨_, ex⟩ <;> rw [ex]
      · cases x with
        | zero => exact absurd hpos (Nat.lt_irrefl 0)
        | succ x => simp only [Nat.not_lt.mpr hy, ↓reduceIte]
      · simp only [Nat.not_lt.mpr hy, ↓reduceIte]
    rw [canon_of_lt hys, hrun, toMpz_canon hG, hG.mul2exp, mpzToNat_eq hG, Nat.shiftLeft_eq]

omit hG in
theorem natShiftl_panic {x y : Nat} (hx : x ≠ 0) (hy : uintMax < y) :
    natShiftl k G (canon k x) (canon k y) = .panic := by
  unfold natShiftl
  rcases canon_cases k x with ⟨_, ex⟩ | ⟨_, ex⟩ <;> rw [ex] <;>
  rcases canon_cases k y with ⟨_, ey⟩ | ⟨_, ey⟩ <;> rw [ey]
  · cases x with
    | zero => exact absurd rfl hx
    | succ x => simp only [hy, ↓reduceIte]
  · cases x with
    | zero => exact absurd rfl hx
    | succ x => rfl
  · simp only [hy, ↓reduceIte]

theorem mpzLog2_lt {m s : Nat} (h : mpzLog2 G m < s) : m < 2 ^ s := by
  unfold mpzLog2 at h
  split at h
  · rename_i h0; rw [h0]; exact Nat.two_pow_pos s
  · rename_i h0
    have ⟨_, h2⟩ := hG.sizeinbase2 m (Nat.pos_of_ne_zero h0)
    refine Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
    have : G.sizeinbase2 m - 1 + 1 ≤ s := h
    exact Nat.le_trans (Nat.sub_le_iff_le_add.mp (Nat.le_refl _)) this

theorem le_of_le_mpzLog2 {m s : Nat} (hs : 0 < s) (h : s ≤ mpzLog2 G m) : 2 ^ s ≤ m := by
  unfold mpzLog2 at h
  split at h
  · exact absurd (Nat.le_trans hs h) (Nat.lt_irrefl 0)
  · rename_i h0
    have ⟨h1, _⟩ := hG.sizeinbase2 m (Nat.pos_of_ne_zero h0)
    exact Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two h) h1

/-- `lean_nat_shiftr` computes `Nat.shiftRight`, or panics on a value of at least
`2 ^ (UINT_MAX + 1)`. `hfit`: GMP holds fewer than `2 ^ k` bits (its limb count is an `int`). -/
theorem natShiftr_canon {x y : Nat} (hfit : x < 2 ^ 2 ^ k) :
    natShiftr k G (canon k x) (canon k y) = .ok (canon k (Nat.shiftRight x y)) ∨
    (natShiftr k G (canon k x) (canon k y) = .panic ∧ 2 ^ (uintMax + 1) ≤ x) := by
  have e : Nat.shiftRight x y = x / 2 ^ y := Nat.shiftRight_eq_div_pow x y
  rw [e]
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
  rcases canon_cases k y with ⟨hy, ey⟩ | ⟨hy, ey⟩ <;> rw [ex, ey] <;> simp only [natShiftr]
  · left; split
    · rw [canon_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self x _) hx)]
    · rename_i h
      have hk1 : k < y := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_of_not_lt h)
      rw [Nat.div_eq_of_lt (Nat.lt_trans hx (Nat.pow_lt_pow_right Nat.one_lt_two hk1)),
        canon_of_lt (Nat.two_pow_pos k)]
  · left
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hfit (Nat.pow_le_pow_right Nat.zero_lt_two hy)),
      canon_of_lt (Nat.two_pow_pos k)]
  · split
    · rename_i hu
      split
      · rename_i hl
        right; refine ⟨rfl, Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hu) ?_⟩
        exact le_of_le_mpzLog2 hG (Nat.lt_of_le_of_lt (Nat.zero_le _) hu) hl
      · rename_i hl
        left
        rw [Nat.div_eq_of_lt (mpzLog2_lt hG (Nat.lt_of_not_le hl)), canon_of_lt (Nat.two_pow_pos k)]
    · left; rw [mpzToNat_eq hG, tdivQ2exp_eq hG]
  · left
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hfit (Nat.pow_le_pow_right Nat.zero_lt_two hy)),
      canon_of_lt (Nat.two_pow_pos k)]

end Prims

/-! ## `reduce_nat` agrees with the Prelude -/

section Reduce
variable {k : Nat} {G : Gmp} {wb M : Nat} {whnf : Expr → Expr}

theorem isConstNamed_const (n : Name) : isConstNamed (.const n []) n = true :=
  show decide (n = n) = true from decide_eq_true rfl

theorem eq_const_of_isConstNamed {g : Expr} {n : Name} (h : isConstNamed g n = true) :
    g = .const n [] := by
  unfold isConstNamed at h
  split at h
  · rename_i m; rw [of_decide_eq_true h]
  · cases h

theorem canon_one (hk : uintMax < 2 ^ k) : canon k 1 = .small 1 :=
  canon_of_lt (Nat.lt_of_le_of_lt (by decide : 1 ≤ uintMax) hk)

theorem uintObj_eq (hG : G.Spec k) (hk : uintMax < 2 ^ k) : uintObj k G = canon k uintMax :=
  usizeToNat_eq hG (lt_word_of_lt hk)

theorem isZeroObj_canon (x : Nat) : isZeroObj (canon k x) = decide (x = 0) := by
  rcases canon_cases k x with ⟨_, ex⟩ | ⟨hx, ex⟩ <;> rw [ex]
  · cases x <;> rfl
  · cases x with
    | zero => exact absurd hx (Nat.not_le.mpr (Nat.two_pow_pos k))
    | succ x => rfl

variable (k G wb M whnf)

/-- The constants `reduce_nat` handles with two arguments, in the order it tests them. -/
def natOps : List Name :=
  [natAddN, natSubN, natMulN, natPowN, natGcdN, natModN, natDivN, natBeqN, natBleN, natLandN,
   natLorN, natXorN, natShiftLeftN, natShiftRightN]

/-- What unfolding the Prelude definition of the constant `n` on the numerals `x`, `y` yields,
as a kernel term. -/
def prelude2 (n : Name) (x y : Nat) : Expr :=
  if n = natAddN then .lit (Nat.add x y)
  else if n = natSubN then .lit (Nat.sub x y)
  else if n = natMulN then .lit (Nat.mul x y)
  else if n = natPowN then .lit (Nat.pow x y)
  else if n = natGcdN then .lit (Nat.gcd x y)
  else if n = natModN then .lit (Nat.mod x y)
  else if n = natDivN then .lit (Nat.div x y)
  else if n = natBeqN then boolExpr (Nat.beq x y)
  else if n = natBleN then boolExpr (Nat.ble x y)
  else if n = natLandN then .lit (Nat.land x y)
  else if n = natLorN then .lit (Nat.lor x y)
  else if n = natXorN then .lit (Nat.xor x y)
  else if n = natShiftLeftN then .lit (Nat.shiftLeft x y)
  else .lit (Nat.shiftRight x y)

variable {k G wb M whnf}
variable {a b : Expr} {x y : Nat} (hG : G.Spec k) (ha : litExt (whnf a) = some x)
  (hb : litExt (whnf b) = some y)
include hG ha hb

theorem reduceNat_add : reduceNat k G wb M whnf (.app (.app (.const natAddN []) a) b) =
    if M < sizeBytes G wb (canon k (Nat.add x y)) then .exc else .val (.lit (Nat.add x y)) := by
  show reduceBin k G wb M whnf (natAdd k G) true a b = _
  simp only [reduceBin, ha, hb, natAdd_canon hG, canon_val, Bool.true_and, decide_eq_true_eq]

theorem reduceNat_sub : reduceNat k G wb M whnf (.app (.app (.const natSubN []) a) b) =
    if M < sizeBytes G wb (canon k (Nat.sub x y)) then .exc else .val (.lit (Nat.sub x y)) := by
  show reduceBin k G wb M whnf (natSub k G) true a b = _
  simp only [reduceBin, ha, hb, natSub_canon hG, canon_val, Bool.true_and, decide_eq_true_eq]

theorem reduceNat_mul : reduceNat k G wb M whnf (.app (.app (.const natMulN []) a) b) =
    if M < sizeBytes G wb (canon k (Nat.mul x y)) then .exc else .val (.lit (Nat.mul x y)) := by
  show reduceBin k G wb M whnf (natMul k G) true a b = _
  simp only [reduceBin, ha, hb, natMul_canon hG, canon_val, Bool.true_and, decide_eq_true_eq]

theorem reduceNat_gcd : reduceNat k G wb M whnf (.app (.app (.const natGcdN []) a) b) =
    .val (.lit (Nat.gcd x y)) := by
  show reduceBin k G wb M whnf (natGcd k G) false a b = _
  simp only [reduceBin, ha, hb, natGcd_canon hG, canon_val, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

theorem reduceNat_mod : reduceNat k G wb M whnf (.app (.app (.const natModN []) a) b) =
    .val (.lit (Nat.mod x y)) := by
  show reduceBin k G wb M whnf (natMod k G) false a b = _
  simp only [reduceBin, ha, hb, natMod_canon hG, canon_val, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

theorem reduceNat_div : reduceNat k G wb M whnf (.app (.app (.const natDivN []) a) b) =
    .val (.lit (Nat.div x y)) := by
  show reduceBin k G wb M whnf (natDiv k G) false a b = _
  simp only [reduceBin, ha, hb, natDiv_canon hG, canon_val, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

theorem reduceNat_land : reduceNat k G wb M whnf (.app (.app (.const natLandN []) a) b) =
    .val (.lit (Nat.land x y)) := by
  show reduceBin k G wb M whnf (natLand k G) false a b = _
  simp only [reduceBin, ha, hb, natLand_canon hG, canon_val, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

theorem reduceNat_lor : reduceNat k G wb M whnf (.app (.app (.const natLorN []) a) b) =
    .val (.lit (Nat.lor x y)) := by
  show reduceBin k G wb M whnf (natLor k G) false a b = _
  simp only [reduceBin, ha, hb, natLor_canon hG, canon_val, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

theorem reduceNat_xor : reduceNat k G wb M whnf (.app (.app (.const natXorN []) a) b) =
    .val (.lit (Nat.xor x y)) := by
  show reduceBin k G wb M whnf (natXor k G) false a b = _
  simp only [reduceBin, ha, hb, natXor_canon hG, canon_val, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]

theorem reduceNat_beq : reduceNat k G wb M whnf (.app (.app (.const natBeqN []) a) b) =
    .val (boolExpr (Nat.beq x y)) := by
  show reducePred k whnf (natEq G) a b = _
  simp only [reducePred, ha, hb, natEq_canon hG]

theorem reduceNat_ble : reduceNat k G wb M whnf (.app (.app (.const natBleN []) a) b) =
    .val (boolExpr (Nat.ble x y)) := by
  show reducePred k whnf (natLe G) a b = _
  simp only [reducePred, ha, hb, natLe_canon hG]

theorem reduceNat_pow (hk : uintMax < 2 ^ k) :
    reduceNat k G wb M whnf (.app (.app (.const natPowN []) a) b) =
    if uintMax < y then .exc
    else if 1 < x ∧ y ≠ 0 ∧ M / y < sizeBytes G wb (canon k x) then .exc
    else .val (.lit (Nat.pow x y)) := by
  show reducePow k G wb M whnf a b = _
  simp only [reducePow, ha, hb, uintObj_eq hG hk, natLt_canon hG, ← canon_one hk, canon_val,
    decide_eq_true_eq, Bool.and_eq_true, and_assoc]
  split
  · rfl
  · rename_i hu
    split
    · rfl
    · rw [natPow_canon hG (Nat.le_of_not_lt hu) hk]; simp only [canon_val]

theorem reduceNat_shiftLeft (hk : uintMax < 2 ^ k) :
    reduceNat k G wb M whnf (.app (.app (.const natShiftLeftN []) a) b) =
    if x ≠ 0 ∧ uintMax < y then .exc
    else if x ≠ 0 ∧ M < sizeBytes G wb (canon k x) + y / 8 + 1 then .exc
    else .val (.lit (Nat.shiftLeft x y)) := by
  show reduceShiftLeft k G wb M whnf a b = _
  simp only [reduceShiftLeft, ha, hb, isZeroObj_canon, uintObj_eq hG hk, natLt_canon hG,
    canon_val, decide_eq_true_eq]
  cases Nat.eq_zero_or_pos x with
  | inl h0 =>
    subst h0
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    rw [runShiftl, natShiftl_canon hG (.inl rfl) hk]; simp only [canon_val]
  | inr hpos =>
    have hx0 : x ≠ 0 := Nat.ne_of_gt hpos
    simp only [hx0, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    split
    · rfl
    · rename_i hu
      split
      · rfl
      · rw [runShiftl, natShiftl_canon hG (.inr (Nat.le_of_not_lt hu)) hk]; simp only [canon_val]

theorem reduceNat_shiftRight (hfit : x < 2 ^ 2 ^ k) :
    reduceNat k G wb M whnf (.app (.app (.const natShiftRightN []) a) b) =
      .val (.lit (Nat.shiftRight x y)) ∨
    (reduceNat k G wb M whnf (.app (.app (.const natShiftRightN []) a) b) = .abort ∧
      2 ^ (uintMax + 1) ≤ x) := by
  show reduceShiftr k G whnf a b = _ ∨ (reduceShiftr k G whnf a b = _ ∧ _)
  simp only [reduceShiftr, ha, hb]
  rcases natShiftr_canon hG (y := y) hfit with h | ⟨h, hx⟩
  · left; rw [h]; simp only [canon_val]
  · right; rw [h]; exact ⟨rfl, hx⟩

omit hb in
theorem reduceNat_succ (hk : uintMax < 2 ^ k) :
    reduceNat k G wb M whnf (.app (.const natSuccN []) a) =
    if M < sizeBytes G wb (canon k (Nat.succ x)) then .exc else .val (.lit (Nat.succ x)) := by
  show reduceSucc k G wb M whnf a = _
  simp only [reduceSucc, ha, ← canon_one hk, natAdd_canon hG, canon_val]

end Reduce

/-! ## `reduce_nat` fires only on literals, and its values are the Prelude's -/

section Fires
variable {k : Nat} {G : Gmp} {wb M : Nat} {whnf : Expr → Expr}

theorem isConstNamed_false {g : Expr} {n : Name} (h : g ≠ .const n []) :
    isConstNamed g n = false := by
  cases hc : isConstNamed g n with
  | false => rfl
  | true => exact absurd (eq_const_of_isConstNamed hc) h

theorem reduceNat2_none {g a b : Expr}
    (hn : litExt (whnf a) = none ∨ litExt (whnf b) = none) :
    reduceNat2 k G wb M whnf g a b = .none := by
  unfold reduceNat2
  rcases hn with hn | hn <;>
  simp [reduceBin, reducePow, reduceShiftLeft, reduceShiftr, reducePred, hn]

theorem reduceNat2_head {g a b : Expr} (h : ∀ n ∈ natOps, g ≠ .const n []) :
    reduceNat2 k G wb M whnf g a b = .none := by
  have f : ∀ n ∈ natOps, isConstNamed g n = false := fun n hn => isConstNamed_false (h n hn)
  simp only [natOps, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at f
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := f
  simp only [reduceNat2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    Bool.false_eq_true, ↓reduceIte]

/-- `reduce_nat` returns something other than `none_expr()` only on `Nat.succ a` or `op a b` with
`op` one of the fourteen constants, and only when every argument reduces under `whnf` to a
literal or `Nat.zero`. -/
theorem reduceNat_fires {e : Expr} (h : reduceNat k G wb M whnf e ≠ .none) :
    (∃ a x, e = .app (.const natSuccN []) a ∧ litExt (whnf a) = some x) ∨
    (∃ n a b x y, n ∈ natOps ∧ e = .app (.app (.const n []) a) b ∧
      litExt (whnf a) = some x ∧ litExt (whnf b) = some y) := by
  unfold reduceNat at h
  split at h
  · exact absurd rfl h
  · rename_i g a b _
    right
    cases hx : litExt (whnf a) with
    | none => exact absurd (reduceNat2_none (.inl hx)) h
    | some x =>
      cases hy : litExt (whnf b) with
      | none => exact absurd (reduceNat2_none (.inr hy)) h
      | some y =>
        have : ∃ n ∈ natOps, g = .const n [] := by
          apply Classical.byContradiction; intro hc
          exact h (reduceNat2_head (fun n hn he => hc ⟨n, hn, he⟩))
        obtain ⟨n, hn, rfl⟩ := this
        exact ⟨n, a, b, x, y, hn, rfl, hx, hy⟩
  · rename_i f a _ _
    left
    split at h
    · rename_i hf
      rw [eq_const_of_isConstNamed hf]
      cases hx : litExt (whnf a) with
      | none => simp [reduceSucc, hx] at h
      | some x => exact ⟨a, x, rfl, hx⟩
    · exact absurd rfl h
  · exact absurd rfl h

theorem natOps_cases {n : Name} (hn : n ∈ natOps) :
    n = natAddN ∨ n = natSubN ∨ n = natMulN ∨ n = natPowN ∨ n = natGcdN ∨ n = natModN ∨
    n = natDivN ∨ n = natBeqN ∨ n = natBleN ∨ n = natLandN ∨ n = natLorN ∨ n = natXorN ∨
    n = natShiftLeftN ∨ n = natShiftRightN := by
  simp only [natOps, List.mem_cons, List.mem_nil_iff, or_false] at hn; exact hn

theorem out_val_inj {e r : Expr} (h : Out.val e = Out.val r) : r = e := by
  injection h with h; exact h.symm

theorem ite_exc_val {c : Prop} [Decidable c] {e r : Expr}
    (h : (if c then Out.exc else Out.val e) = Out.val r) : ¬ c ∧ r = e := by
  split at h
  · cases h
  · rename_i hc; exact ⟨hc, out_val_inj h⟩

/-- When `reduce_nat` returns a term, it is the literal (or `Bool` constructor) that unfolding
the Prelude definition computes: `Nat.succ x`, or `prelude2 n x y`. `hfit`: every numeral read
has fewer than `2 ^ k` bits (GMP's limb count is an `int`). -/
theorem reduceNat_val (hG : G.Spec k) (hk : uintMax < 2 ^ k)
    (hfit : ∀ a x, litExt (whnf a) = some x → x < 2 ^ 2 ^ k) {e r : Expr}
    (h : reduceNat k G wb M whnf e = .val r) :
    (∃ a x, e = .app (.const natSuccN []) a ∧ litExt (whnf a) = some x ∧
      r = .lit (Nat.succ x)) ∨
    (∃ n a b x y, n ∈ natOps ∧ e = .app (.app (.const n []) a) b ∧
      litExt (whnf a) = some x ∧ litExt (whnf b) = some y ∧ r = prelude2 n x y) := by
  rcases reduceNat_fires (by rw [h]; intro h'; cases h') with
    ⟨a, x, rfl, hx⟩ | ⟨n, a, b, x, y, hn, rfl, hx, hy⟩
  · left
    rw [reduceNat_succ hG hx hk] at h
    exact ⟨a, x, rfl, hx, (ite_exc_val h).2⟩
  · right
    refine ⟨n, a, b, x, y, hn, rfl, hx, hy, ?_⟩
    rcases natOps_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · rw [reduceNat_add hG hx hy] at h; exact (ite_exc_val h).2
    · rw [reduceNat_sub hG hx hy] at h; exact (ite_exc_val h).2
    · rw [reduceNat_mul hG hx hy] at h; exact (ite_exc_val h).2
    · rw [reduceNat_pow hG hx hy hk] at h
      split at h
      · cases h
      · exact (ite_exc_val h).2
    · rw [reduceNat_gcd hG hx hy] at h; exact out_val_inj h
    · rw [reduceNat_mod hG hx hy] at h; exact out_val_inj h
    · rw [reduceNat_div hG hx hy] at h; exact out_val_inj h
    · rw [reduceNat_beq hG hx hy] at h; exact out_val_inj h
    · rw [reduceNat_ble hG hx hy] at h; exact out_val_inj h
    · rw [reduceNat_land hG hx hy] at h; exact out_val_inj h
    · rw [reduceNat_lor hG hx hy] at h; exact out_val_inj h
    · rw [reduceNat_xor hG hx hy] at h; exact out_val_inj h
    · rw [reduceNat_shiftLeft hG hx hy hk] at h
      split at h
      · cases h
      · exact (ite_exc_val h).2
    · rcases reduceNat_shiftRight hG hx hy (hfit a x hx) with h' | ⟨h', _⟩ <;> rw [h'] at h
      · exact out_val_inj h
      · cases h

/-- The process aborts only on `Nat.shiftRight x y` with `x ≥ 2 ^ (UINT_MAX + 1)`; the guards keep
`Nat.pow` and `Nat.shiftLeft` off the runtime's panics. -/
theorem reduceNat_abort (hG : G.Spec k) (hk : uintMax < 2 ^ k)
    (hfit : ∀ a x, litExt (whnf a) = some x → x < 2 ^ 2 ^ k) {e : Expr}
    (h : reduceNat k G wb M whnf e = .abort) :
    ∃ a b x y, e = .app (.app (.const natShiftRightN []) a) b ∧
      litExt (whnf a) = some x ∧ litExt (whnf b) = some y ∧ 2 ^ (uintMax + 1) ≤ x := by
  rcases reduceNat_fires (by rw [h]; intro h'; cases h') with
    ⟨a, x, rfl, hx⟩ | ⟨n, a, b, x, y, hn, rfl, hx, hy⟩
  · rw [reduceNat_succ hG hx hk] at h; split at h <;> cases h
  · rcases natOps_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · rw [reduceNat_add hG hx hy] at h; split at h <;> cases h
    · rw [reduceNat_sub hG hx hy] at h; split at h <;> cases h
    · rw [reduceNat_mul hG hx hy] at h; split at h <;> cases h
    · rw [reduceNat_pow hG hx hy hk] at h; split at h
      · cases h
      · split at h <;> cases h
    · rw [reduceNat_gcd hG hx hy] at h; cases h
    · rw [reduceNat_mod hG hx hy] at h; cases h
    · rw [reduceNat_div hG hx hy] at h; cases h
    · rw [reduceNat_beq hG hx hy] at h; cases h
    · rw [reduceNat_ble hG hx hy] at h; cases h
    · rw [reduceNat_land hG hx hy] at h; cases h
    · rw [reduceNat_lor hG hx hy] at h; cases h
    · rw [reduceNat_xor hG hx hy] at h; cases h
    · rw [reduceNat_shiftLeft hG hx hy hk] at h; split at h
      · cases h
      · split at h <;> cases h
    · rcases reduceNat_shiftRight hG hx hy (hfit a x hx) with h' | ⟨_, hbig⟩
      · rw [h'] at h; cases h
      · exact ⟨a, b, x, y, rfl, hx, hy, hbig⟩

end Fires

/-! ## Sizes: the #14849 bound -/

/-- Limbs of an object as `lean_nat_size_in_bytes` counts them: one word for a scalar. -/
def limbs (G : Gmp) : Obj → Nat
  | .small _ => 1
  | .big m => G.size m

theorem sizeBytes_eq (G : Gmp) (wb : Nat) (o : Obj) : sizeBytes G wb o = limbs G o * wb := by
  cases o <;> simp [sizeBytes, limbs]

section Sizes
variable {k : Nat} {G : Gmp} {wb : Nat} (hG : G.Spec k)
include hG

theorem lt_pow_limbs (x : Nat) : x < 2 ^ ((k + 1) * limbs G (canon k x)) := by
  rcases canon_cases k x with ⟨hx, ex⟩ | ⟨_, ex⟩ <;> rw [ex] <;> simp only [limbs]
  · rw [Nat.mul_one]; exact lt_word_of_lt hx
  · exact hG.size_lt x

theorem one_le_limbs (x : Nat) : 1 ≤ limbs G (canon k x) := by
  rcases canon_cases k x with ⟨_, ex⟩ | ⟨hx, ex⟩ <;> rw [ex] <;> simp only [limbs]
  · exact Nat.le_refl 1
  · apply Nat.pos_of_ne_zero; intro h0
    have := hG.size_lt x
    rw [h0, Nat.mul_zero, Nat.pow_zero] at this
    exact absurd (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) hx) (Nat.not_lt.mpr (Nat.le_of_lt_succ this))

theorem limbs_le_of_lt {r L : Nat} (h : r < 2 ^ ((k + 1) * L)) (hL : 1 ≤ L) :
    limbs G (canon k r) ≤ L := by
  rcases canon_cases k r with ⟨_, ex⟩ | ⟨hr, ex⟩ <;> rw [ex] <;> simp only [limbs]
  · exact hL
  · apply Nat.le_of_not_lt; intro hlt
    have h1 : L ≤ G.size r - 1 := Nat.le_sub_of_add_le hlt
    have h2 := hG.size_min r (Nat.lt_of_lt_of_le (Nat.two_pow_pos k) hr)
    have h3 : 2 ^ ((k + 1) * L) ≤ 2 ^ ((k + 1) * (G.size r - 1)) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ h1)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans h3 h2))

theorem bytes_le_of_lt {r L : Nat} (h : r < 2 ^ ((k + 1) * L)) (hL : 1 ≤ L) :
    sizeBytes G wb (canon k r) ≤ L * wb := by
  rw [sizeBytes_eq]; exact Nat.mul_le_mul_right wb (limbs_le_of_lt hG h hL)

theorem bytes_mono {r x : Nat} (h : r ≤ x) :
    sizeBytes G wb (canon k r) ≤ sizeBytes G wb (canon k x) := by
  rw [sizeBytes_eq G wb (canon k x)]
  exact bytes_le_of_lt hG (Nat.lt_of_le_of_lt h (lt_pow_limbs hG x)) (one_le_limbs hG x)

theorem wb_le_bytes (x : Nat) : wb ≤ sizeBytes G wb (canon k x) := by
  rw [sizeBytes_eq]
  have := Nat.mul_le_mul_right wb (one_le_limbs hG (G := G) x)
  rwa [Nat.one_mul] at this

omit hG in
theorem bytes_small {r : Nat} (h : r ≤ 1) (hk : uintMax < 2 ^ k) :
    sizeBytes G wb (canon k r) = wb := by
  rw [canon_of_lt (Nat.lt_of_le_of_lt h (Nat.lt_of_le_of_lt (by decide : 1 ≤ uintMax) hk))]; rfl

/-- `mpz_size` is pinned by two-sided bounds. -/
theorem size_eq_of_bounds {n L : Nat} (h1 : 2 ^ ((k + 1) * L) ≤ n)
    (h2 : n < 2 ^ ((k + 1) * (L + 1))) : G.size n = L + 1 := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt; intro hlt
    have := hG.size_min n (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h1)
    have h3 : 2 ^ ((k + 1) * (L + 1)) ≤ 2 ^ ((k + 1) * (G.size n - 1)) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ (Nat.le_sub_of_add_le hlt))
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 (Nat.le_trans h3 this))
  · apply Nat.le_of_not_lt; intro hlt
    have := hG.size_lt n
    have h3 : 2 ^ ((k + 1) * G.size n) ≤ 2 ^ ((k + 1) * L) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hlt))
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this (Nat.le_trans h3 h1))

end Sizes

theorem div_mul_le_div8 {y wb : Nat} : y / (8 * wb) * wb ≤ y / 8 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 8), Nat.mul_assoc, Nat.mul_comm wb 8]
  exact Nat.div_mul_le_self y (8 * wb)

section Bounded
variable {k : Nat} {G : Gmp} {wb M : Nat} {whnf : Expr → Expr}

theorem boolExpr_ne_lit (c : Bool) (r : Nat) : boolExpr c ≠ .lit r := by
  cases c <;> simp [boolExpr]

/-- #14849, the property the fix restores: when the numerals `reduce_nat` reads are at most `M`
bytes, the numeral it returns is at most `M` bytes for every constant but `Nat.shiftLeft`, and at
most `M + wb - 1` bytes (`M + 7` on a 64-bit build) for `Nat.shiftLeft`. -/
theorem reduceNat_bounded (hG : G.Spec k) (hk : uintMax < 2 ^ k) (hw : k + 1 = 8 * wb)
    (hfit : ∀ a x, litExt (whnf a) = some x → x < 2 ^ 2 ^ k)
    (hin : ∀ a x, litExt (whnf a) = some x → sizeBytes G wb (canon k x) ≤ M)
    {e : Expr} {r : Nat} (h : reduceNat k G wb M whnf e = .val (.lit r)) :
    sizeBytes G wb (canon k r) ≤ M + (wb - 1) ∧
    ((∀ a b, e ≠ .app (.app (.const natShiftLeftN []) a) b) →
      sizeBytes G wb (canon k r) ≤ M) := by
  have hwb : 0 < wb := by
    apply Nat.pos_of_ne_zero; intro h0; rw [h0, Nat.mul_zero] at hw; exact Nat.succ_ne_zero k hw
  have both : sizeBytes G wb (canon k r) ≤ M →
      sizeBytes G wb (canon k r) ≤ M + (wb - 1) ∧
      ((∀ a b, e ≠ .app (.app (.const natShiftLeftN []) a) b) →
        sizeBytes G wb (canon k r) ≤ M) :=
    fun hle => ⟨Nat.le_trans hle (Nat.le_add_right M _), fun _ => hle⟩
  -- a result no larger than an input
  have viaArg : ∀ a x, litExt (whnf a) = some x → r ≤ x → sizeBytes G wb (canon k r) ≤ M :=
    fun a x hx hr => Nat.le_trans (bytes_mono hG hr) (hin a x hx)
  -- a result below the limbs of the larger input
  have viaMax : ∀ a b x y, litExt (whnf a) = some x → litExt (whnf b) = some y →
      (∀ L, x < 2 ^ ((k + 1) * L) → y < 2 ^ ((k + 1) * L) → r < 2 ^ ((k + 1) * L)) →
      sizeBytes G wb (canon k r) ≤ M := by
    intro a b x y hx hy hr
    have bx := lt_pow_limbs hG (G := G) x
    have bY := lt_pow_limbs hG (G := G) y
    cases Nat.le_total (limbs G (canon k x)) (limbs G (canon k y)) with
    | inl hle =>
      have hx' : x < 2 ^ ((k + 1) * limbs G (canon k y)) :=
        Nat.lt_of_lt_of_le bx (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ hle))
      have := bytes_le_of_lt hG (wb := wb) (hr _ hx' bY) (one_le_limbs hG y)
      rw [← sizeBytes_eq] at this; exact Nat.le_trans this (hin b y hy)
    | inr hle =>
      have hy' : y < 2 ^ ((k + 1) * limbs G (canon k x)) :=
        Nat.lt_of_lt_of_le bY (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ hle))
      have := bytes_le_of_lt hG (wb := wb) (hr _ bx hy') (one_le_limbs hG x)
      rw [← sizeBytes_eq] at this; exact Nat.le_trans this (hin a x hx)
  rcases reduceNat_fires (by rw [h]; intro h'; cases h') with
    ⟨a, x, rfl, hx⟩ | ⟨n, a, b, x, y, hn, rfl, hx, hy⟩
  · rw [reduceNat_succ hG hx hk] at h
    have ⟨hc, he⟩ := ite_exc_val h
    injection he with he; subst he
    exact both (Nat.le_of_not_lt hc)
  · rcases natOps_cases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · rw [reduceNat_add hG hx hy] at h
      have ⟨hc, he⟩ := ite_exc_val h
      injection he with he; subst he; exact both (Nat.le_of_not_lt hc)
    · rw [reduceNat_sub hG hx hy] at h
      have ⟨hc, he⟩ := ite_exc_val h
      injection he with he; subst he; exact both (Nat.le_of_not_lt hc)
    · rw [reduceNat_mul hG hx hy] at h
      have ⟨hc, he⟩ := ite_exc_val h
      injection he with he; subst he; exact both (Nat.le_of_not_lt hc)
    · -- Nat.pow: the guard bounds `size(base) * exponent`
      rw [reduceNat_pow hG hx hy hk] at h
      split at h
      · cases h
      · rename_i hu
        have ⟨hc, he⟩ := ite_exc_val h
        injection he with he; subst he
        apply both
        show sizeBytes G wb (canon k (x ^ y)) ≤ M
        by_cases hsmall : x ≤ 1 ∨ y = 0
        · have : x ^ y ≤ 1 := by
            rcases hsmall with h1 | h0
            · have := Nat.pow_le_pow_left h1 y; rwa [Nat.one_pow] at this
            · rw [h0, Nat.pow_zero]; exact Nat.le_refl 1
          rw [bytes_small this hk]
          exact Nat.le_trans (wb_le_bytes hG x) (hin a x hx)
        · have h1 : 1 < x := Nat.lt_of_not_le (fun h' => hsmall (.inl h'))
          have hy0 : y ≠ 0 := fun h' => hsmall (.inr h')
          have hb : sizeBytes G wb (canon k x) ≤ M / y :=
            Nat.le_of_not_lt (fun h' => hc ⟨h1, hy0, h'⟩)
          have hm : sizeBytes G wb (canon k x) * y ≤ M :=
            (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hy0)).mp hb
          have hlt : x ^ y < 2 ^ ((k + 1) * (limbs G (canon k x) * y)) := by
            rw [← Nat.mul_assoc, Nat.pow_mul]
            exact Nat.pow_lt_pow_left (lt_pow_limbs hG x) hy0
          have hL : 1 ≤ limbs G (canon k x) * y :=
            Nat.mul_le_mul (one_le_limbs hG x) (Nat.pos_of_ne_zero hy0)
          refine Nat.le_trans (bytes_le_of_lt hG hlt hL) ?_
          rw [sizeBytes_eq] at hm
          rw [Nat.mul_right_comm]; exact hm
    · -- Nat.gcd
      rw [reduceNat_gcd hG hx hy] at h
      injection h with h; injection h with h; subst h
      apply both
      cases Nat.eq_zero_or_pos x with
      | inl h0 => exact viaArg b y hy (by rw [h0, Nat.gcd_zero_left]; exact Nat.le_refl y)
      | inr hp => exact viaArg a x hx (Nat.le_of_dvd hp (gcd_dvd' x y).1)
    · rw [reduceNat_mod hG hx hy] at h
      injection h with h; injection h with h; subst h; exact both (viaArg a x hx (Nat.mod_le x y))
    · rw [reduceNat_div hG hx hy] at h
      injection h with h; injection h with h; subst h; exact both (viaArg a x hx (Nat.div_le_self x y))
    · rw [reduceNat_beq hG hx hy] at h; injection h with h; exact absurd h (boolExpr_ne_lit _ _)
    · rw [reduceNat_ble hG hx hy] at h; injection h with h; exact absurd h (boolExpr_ne_lit _ _)
    · rw [reduceNat_land hG hx hy] at h
      injection h with h; injection h with h; subst h; exact both (viaMax a b x y hx hy (fun _ _ h2 => Nat.and_lt_two_pow x h2))
    · rw [reduceNat_lor hG hx hy] at h
      injection h with h; injection h with h; subst h
      exact both (viaMax a b x y hx hy (fun _ h1 h2 => Nat.or_lt_two_pow h1 h2))
    · rw [reduceNat_xor hG hx hy] at h
      injection h with h; injection h with h; subst h
      exact both (viaMax a b x y hx hy (fun _ h1 h2 => Nat.xor_lt_two_pow h1 h2))
    · -- Nat.shiftLeft: the estimate `size(v) + shift / 8 + 1` can miss a carry into a new limb
      rw [reduceNat_shiftLeft hG hx hy hk] at h
      split at h
      · cases h
      · rename_i hu
        have ⟨hc, he⟩ := ite_exc_val h
        injection he with he; subst he
        refine ⟨?_, fun hne => absurd rfl (hne a b)⟩
        show sizeBytes G wb (canon k (x <<< y)) ≤ M + (wb - 1)
        rw [Nat.shiftLeft_eq]
        cases Nat.eq_zero_or_pos x with
        | inl h0 =>
          rw [h0, Nat.zero_mul, bytes_small (Nat.zero_le 1) hk]
          exact Nat.le_trans (Nat.le_trans (wb_le_bytes hG x) (hin a x hx)) (Nat.le_add_right M _)
        | inr hp =>
          have hg : sizeBytes G wb (canon k x) + y / 8 + 1 ≤ M :=
            Nat.le_of_not_lt (fun h' => hc ⟨Nat.ne_of_gt hp, h'⟩)
          have L1 := one_le_limbs hG (G := G) x
          have hlt : x * 2 ^ y <
              2 ^ ((k + 1) * (limbs G (canon k x) + y / (k + 1) + 1)) := by
            rw [Nat.add_assoc, Nat.mul_add, Nat.pow_add]
            apply Nat.mul_lt_mul_of_lt_of_le (lt_pow_limbs hG x)
            · exact Nat.pow_le_pow_right Nat.zero_lt_two
                (Nat.le_of_lt (Nat.lt_mul_div_succ y (Nat.succ_pos k)))
            · exact Nat.two_pow_pos _
          have hb := bytes_le_of_lt hG (wb := wb) hlt
            (Nat.le_trans L1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          refine Nat.le_trans hb ?_
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← sizeBytes_eq, hw]
          have hd := div_mul_le_div8 (y := y) (wb := wb)
          have : sizeBytes G wb (canon k x) + y / (8 * wb) * wb + wb ≤
              sizeBytes G wb (canon k x) + y / 8 + 1 + (wb - 1) := by
            rw [Nat.add_assoc (sizeBytes G wb (canon k x) + y / 8), Nat.add_comm 1 (wb - 1),
              Nat.sub_add_cancel hwb]
            exact Nat.add_le_add_right (Nat.add_le_add_left hd _) wb
          exact Nat.le_trans this (Nat.add_le_add_right hg _)
    · rcases reduceNat_shiftRight hG hx hy (hfit a x hx) with h' | ⟨h', _⟩ <;> rw [h'] at h
      · injection h with h; injection h with h; subst h
        exact both (viaArg a x hx (by
          rw [show Nat.shiftRight x y = x / 2 ^ y from Nat.shiftRight_eq_div_pow x y]
          exact Nat.div_le_self x _))
      · cases h

/-- The slack is attained: a value with its top bit set in limb `L + 1` (`2 ^ (k + (k+1) L)`),
shifted by one, crosses into limb `L + 2`. With `M = (L + 1) wb + 1` both inputs are within the
limit and the guard passes, yet the result has `M + wb - 1` bytes. On a 64-bit build, `L = 1`:
`Nat.shiftLeft (2^127) 1` under `LEAN_NAT_MAX_SIZE=17` returns a 24-byte numeral. -/
theorem shiftLeft_overshoot (hG : G.Spec k) (hk : uintMax < 2 ^ k) (hwb : 0 < wb) (L : Nat)
    {a b : Expr}
    (ha : litExt (whnf a) = some (2 ^ (k + (k + 1) * L))) (hb : litExt (whnf b) = some 1) :
    reduceNat k G wb ((L + 1) * wb + 1) whnf (.app (.app (.const natShiftLeftN []) a) b) =
      .val (.lit (2 ^ ((k + 1) * (L + 1)))) ∧
    sizeBytes G wb (canon k (2 ^ (k + (k + 1) * L))) ≤ (L + 1) * wb + 1 ∧
    sizeBytes G wb (canon k 1) ≤ (L + 1) * wb + 1 ∧
    sizeBytes G wb (canon k (2 ^ ((k + 1) * (L + 1)))) = (L + 1) * wb + 1 + (wb - 1) := by
  have hv0 : 2 ^ (k + (k + 1) * L) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have hvbig : 2 ^ k ≤ 2 ^ (k + (k + 1) * L) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_right k _)
  have hsv : G.size (2 ^ (k + (k + 1) * L)) = L + 1 := by
    apply size_eq_of_bounds hG
    · exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left _ k)
    · apply Nat.pow_lt_pow_right Nat.one_lt_two
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm k]
      exact Nat.add_lt_add_left (Nat.lt_succ_self k) _
  have hbv : sizeBytes G wb (canon k (2 ^ (k + (k + 1) * L))) = (L + 1) * wb := by
    rw [canon_of_ge hvbig]; simp only [sizeBytes, hsv]
  have hrbig : 2 ^ k ≤ 2 ^ ((k + 1) * (L + 1)) := by
    apply Nat.pow_le_pow_right Nat.zero_lt_two
    rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_trans (Nat.le_succ k) (Nat.le_add_left _ _)
  have hsr : G.size (2 ^ ((k + 1) * (L + 1))) = L + 1 + 1 := by
    apply size_eq_of_bounds hG (Nat.le_refl _)
    exact Nat.pow_lt_pow_right Nat.one_lt_two
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos k))
  have h1 : sizeBytes G wb (canon k 1) = wb := bytes_small (Nat.le_refl 1) hk
  refine ⟨?_, by rw [hbv]; exact Nat.le_add_right _ _, ?_, ?_⟩
  · rw [reduceNat_shiftLeft hG ha hb hk]
    have hu : ¬ (2 ^ (k + (k + 1) * L) ≠ 0 ∧ uintMax < 1) := fun h => absurd h.2 (by decide)
    have hg : ¬ (2 ^ (k + (k + 1) * L) ≠ 0 ∧
        (L + 1) * wb + 1 < sizeBytes G wb (canon k (2 ^ (k + (k + 1) * L))) + 1 / 8 + 1) := by
      intro h; rw [hbv] at h; exact Nat.lt_irrefl _ h.2
    rw [ite_eq_right hu, ite_eq_right hg,
      show Nat.shiftLeft (2 ^ (k + (k + 1) * L)) 1 = 2 ^ (k + (k + 1) * L) * 2 ^ 1 from
        Nat.shiftLeft_eq _ 1, Nat.pow_one, ← Nat.pow_succ]
    congr 3
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm k]; rfl
  · rw [h1]
    exact Nat.le_trans (Nat.le_mul_of_pos_left wb (Nat.succ_pos L)) (Nat.le_add_right _ _)
  · rw [canon_of_ge hrbig]; simp only [sizeBytes, hsr]
    cases wb with
    | zero => exact absurd hwb (Nat.lt_irrefl 0)
    | succ w =>
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm 1 w]

/-- A numeral read by `reduce_nat` within the limit cannot reach the `Nat.shiftRight` panic when
`8 M ≤ 2 ^ 32` (the default `LEAN_NAT_MAX_SIZE` is `2 ^ 27`). -/
theorem abort_unreachable (hG : G.Spec k) (hw : k + 1 = 8 * wb) {x : Nat}
    (hin : sizeBytes G wb (canon k x) ≤ M) (hM : 8 * M ≤ uintMax + 1) :
    x < 2 ^ (uintMax + 1) := by
  refine Nat.lt_of_lt_of_le (lt_pow_limbs hG x) (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
  rw [sizeBytes_eq] at hin
  rw [hw, Nat.mul_assoc, Nat.mul_comm wb]
  exact Nat.le_trans (Nat.mul_le_mul_left 8 hin) hM

end Bounded

/-! ## Before and after #14849 -/

section Fix
variable {k : Nat} {G : Gmp} {wb M : Nat} {whnf : Expr → Expr} {a b : Expr}

/-- Before #14849, `Nat.shiftLeft 1 s` reduces to `2 ^ s` for every `s ≤ UINT_MAX`, from two
one-word literals: more than `M` bytes once `s ≥ 8 M`. On a 64-bit build with the default limit
(`M = 2 ^ 27`), `s = 2 ^ 30` gives a numeral of `2 ^ 27 + 8` bytes. -/
theorem preFix_unbounded (hG : G.Spec k) (hk : uintMax < 2 ^ k) (hw : k + 1 = 8 * wb)
    (hwb : wb ≤ M) {s : Nat} (hs : s ≤ uintMax) (h8 : 8 * M ≤ s)
    (ha : litExt (whnf a) = some 1) (hb : litExt (whnf b) = some s) :
    reduceNatPre k G whnf (.app (.app (.const natShiftLeftN []) a) b) = .val (.lit (2 ^ s)) ∧
    sizeBytes G wb (canon k 1) = wb ∧ sizeBytes G wb (canon k s) = wb ∧
    M < sizeBytes G wb (canon k (2 ^ s)) := by
  have hsk : s < 2 ^ k := Nat.lt_of_le_of_lt hs hk
  refine ⟨?_, bytes_small (Nat.le_refl 1) hk, by rw [canon_of_lt hsk]; rfl, ?_⟩
  · show reduceBinPre k whnf (natShiftl k G) a b = _
    simp only [reduceBinPre, ha, hb, natShiftl_canon hG (.inr hs) hk, canon_val,
      show Nat.shiftLeft 1 s = 1 * 2 ^ s from Nat.shiftLeft_eq 1 s, Nat.one_mul]
  · have hks : k < s := by
      refine Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (?_ : k + 1 ≤ s)
      rw [hw]; exact Nat.le_trans (Nat.mul_le_mul_left 8 hwb) h8
    rw [canon_of_ge (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_lt hks))]
    simp only [sizeBytes]
    have h1 := hG.size_lt (2 ^ s)
    rw [Nat.pow_lt_pow_iff_right Nat.one_lt_two, hw, Nat.mul_assoc] at h1
    exact lt_of_mul_lt_mul_left' (Nat.lt_of_le_of_lt h8 (Nat.mul_comm wb _ ▸ h1))

/-- Before #14849, a shift above `UINT_MAX` reaches `lean_internal_panic`: the process aborts. -/
theorem preFix_abort {s : Nat} (hs : uintMax < s)
    (ha : litExt (whnf a) = some 1) (hb : litExt (whnf b) = some s) :
    reduceNatPre k G whnf (.app (.app (.const natShiftLeftN []) a) b) = .abort := by
  show reduceBinPre k whnf (natShiftl k G) a b = _
  simp only [reduceBinPre, ha, hb, natShiftl_panic (Nat.succ_ne_zero 0) hs]

/-- After #14849, the same terms raise a kernel exception. -/
theorem postFix_rejects (hG : G.Spec k) (hk : uintMax < 2 ^ k) {s : Nat} (h8 : 8 * M ≤ s)
    (ha : litExt (whnf a) = some 1) (hb : litExt (whnf b) = some s) :
    reduceNat k G wb M whnf (.app (.app (.const natShiftLeftN []) a) b) = .exc := by
  rw [reduceNat_shiftLeft hG ha hb hk]
  split
  · rfl
  · rw [ite_eq_left]
    refine ⟨Nat.succ_ne_zero 0, ?_⟩
    have : M ≤ s / 8 := (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_comm M 8 ▸ h8)
    exact Nat.lt_succ_of_le (Nat.le_trans this (Nat.le_add_left _ _))

/-- `infer_lit` now rejects a literal above the limit; before #14849 it typed every literal. -/
theorem inferLit_fix (n : Nat) (h : M < sizeBytes G wb (canon k n)) :
    inferLit k G wb M n = .exc ∧ inferLitPre n = .val (.const ["Nat"] []) := by
  unfold inferLit; rw [ite_eq_left h]; exact ⟨rfl, rfl⟩

theorem inferLit_ok (n : Nat) (h : sizeBytes G wb (canon k n) ≤ M) :
    inferLit k G wb M n = .val (.const ["Nat"] []) := by
  unfold inferLit; rw [ite_eq_right (Nat.not_lt.mpr h)]

end Fix

/-! ## Literals and constructors -/

theorem denote_zero : denote (.const natZeroN []) = some 0 := by
  show (if isConstNamed (.const natZeroN []) natZeroN = true then some 0 else none) = some 0
  rw [isConstNamed_const]; rfl

theorem denote_succ (a : Expr) :
    denote (.app (.const natSuccN []) a) = (denote a).map (· + 1) := by
  show (if isConstNamed (.const natSuccN []) natSuccN = true then (denote a).map (· + 1)
    else none) = _
  rw [isConstNamed_const]; rfl

/-- `nat_lit_to_constructor` preserves the number. -/
theorem natLitToConstructor_val (v : Nat) : denote (natLitToConstructor v) = some v := by
  unfold natLitToConstructor
  cases v with
  | zero => exact denote_zero
  | succ v => rw [ite_eq_right (Nat.succ_ne_zero v), denote_succ]; rfl

theorem isNatZero_val {t : Expr} (h : isNatZero t = true) : denote t = some 0 := by
  unfold isNatZero at h
  cases hc : isConstNamed t natZeroN with
  | true => rw [eq_const_of_isConstNamed hc]; exact denote_zero
  | false =>
    rw [hc, Bool.false_or] at h
    split at h
    · rename_i v; rw [of_decide_eq_true h]; rfl
    · cases h

/-- `is_nat_succ` returns a predecessor: `t` denotes one more than what `p` denotes. -/
theorem isNatSucc_val {t p : Expr} (h : isNatSucc t = some p) (n : Nat) :
    denote t = some n ↔ (∃ m, denote p = some m ∧ n = m + 1) := by
  unfold isNatSucc at h
  split at h
  · rename_i v
    split at h
    · cases h
    · rename_i hv
      injection h with h; subst h
      simp only [denote]
      constructor
      · intro hn; injection hn with hn; subst hn
        exact ⟨v - 1, rfl, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hv)).symm⟩
      · intro ⟨m, hm, hn⟩; injection hm with hm; subst hm; subst hn
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hv)]
  · rename_i f x
    split at h
    · rename_i hf
      injection h with h; subst h
      rw [eq_const_of_isConstNamed hf, denote_succ]
      cases denote x with
      | none => exact ⟨(fun h => nomatch h), fun ⟨_, h, _⟩ => nomatch h⟩
      | some m =>
        constructor
        · intro hn; injection hn with hn; exact ⟨m, rfl, hn.symm⟩
        · intro ⟨m', hm, hn⟩; injection hm with hm; subst hm; rw [hn]; rfl
    · cases h
  · cases h

/-- `is_def_eq_offset` answers `true` only on two zeros or two successors whose predecessors the
oracle accepts; so with an oracle sound for the denoted numbers, it is sound. -/
theorem isDefEqOffset_true (D : Expr → Expr → Bool)
    (hD : ∀ p q n m, D p q = true → denote p = some n → denote q = some m → n = m)
    {t s : Expr} {n m : Nat} (h : isDefEqOffset D t s = some true)
    (ht : denote t = some n) (hs : denote s = some m) : n = m := by
  unfold isDefEqOffset at h
  split at h
  · rename_i hz
    rw [Bool.and_eq_true] at hz
    rw [isNatZero_val hz.1] at ht; rw [isNatZero_val hz.2] at hs
    injection ht with ht; injection hs with hs; rw [← ht, ← hs]
  · split at h
    · rename_i pt ps hpt hps
      injection h with h
      obtain ⟨n', hn', rfl⟩ := (isNatSucc_val hpt n).mp ht
      obtain ⟨m', hm', rfl⟩ := (isNatSucc_val hps m).mp hs
      rw [hD pt ps n' m' h hn' hm']
    · cases h

/-! ## Non-degeneracy: a GMP meeting the specification -/

/-- Lean's own functions as GMP; `mpz_size` from `Nat.log2`. -/
def refGmp (k : Nat) : Gmp where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  tdivQ := (· / ·)
  tdivR := (· % ·)
  gcd := Nat.gcd
  and := (· &&& ·)
  ior := (· ||| ·)
  xor := (· ^^^ ·)
  powUi := (· ^ ·)
  mul2exp := fun a e => a <<< e
  tdivQ2exp := fun a e => a >>> e
  cmp := fun a b => if a < b then .lt else if a = b then .eq else .gt
  sizeinbase2 := fun n => n.log2 + 1
  size := fun n => if n = 0 then 0 else n.log2 / (k + 1) + 1
  limb0 := fun n => n % 2 ^ (k + 1)
  ofU64 := fun v => v

/-- The specification is satisfiable, so no theorem above is vacuous in `G`. -/
theorem refGmp_spec (k : Nat) : (refGmp k).Spec k where
  add _ _ := rfl
  sub a b h := Nat.sub_add_cancel h
  mul _ _ := rfl
  tdiv n d hd := ⟨by show n / d * d + n % d = n; rw [Nat.mul_comm]; exact Nat.div_add_mod n d,
    Nat.mod_lt n hd⟩
  gcd a b := ⟨(gcd_dvd' a b).1, (gcd_dvd' a b).2, fun _ => dvd_gcd' a b⟩
  and a b i := Nat.testBit_and a b i
  ior a b i := Nat.testBit_or a b i
  xor a b i := Nat.testBit_xor a b i
  powUi _ _ := rfl
  mul2exp a e := Nat.shiftLeft_eq a e
  tdivQ2exp n e := ⟨n % 2 ^ e, Nat.mod_lt n (Nat.two_pow_pos e), by
    show n >>> e * 2 ^ e + n % 2 ^ e = n
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm]; exact Nat.div_add_mod n _⟩
  cmpLt a b := by
    show (if a < b then Ordering.lt else if a = b then .eq else .gt) = .lt ↔ a < b
    split
    · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
    · rename_i h; split <;> exact ⟨(fun h' => nomatch h'), fun h' => absurd h' h⟩
  cmpEq a b := by
    show (if a < b then Ordering.lt else if a = b then .eq else .gt) = .eq ↔ a = b
    split
    · rename_i h; exact ⟨(fun h' => nomatch h'), fun h' => absurd (h' ▸ h) (Nat.lt_irrefl b)⟩
    · split
      · rename_i _ h; exact ⟨fun _ => h, fun _ => rfl⟩
      · rename_i _ h; exact ⟨(fun h' => nomatch h'), fun h' => absurd h' h⟩
  sizeinbase2 n hn := by
    show 2 ^ (n.log2 + 1 - 1) ≤ n ∧ n < 2 ^ (n.log2 + 1)
    rw [Nat.add_sub_cancel]; exact ⟨Nat.log2_self_le (Nat.ne_of_gt hn), Nat.lt_log2_self⟩
  size_zero := rfl
  size_lt n := by
    show n < 2 ^ ((k + 1) * (if n = 0 then 0 else n.log2 / (k + 1) + 1))
    split
    · rename_i h; rw [h]; exact Nat.two_pow_pos _
    · refine Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
      exact Nat.lt_mul_div_succ n.log2 (Nat.succ_pos k)
  size_min n hn := by
    show 2 ^ ((k + 1) * ((if n = 0 then 0 else n.log2 / (k + 1) + 1) - 1)) ≤ n
    rw [ite_eq_right (Nat.ne_of_gt hn), Nat.add_sub_cancel]
    exact Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_div_le n.log2 (k + 1)))
      (Nat.log2_self_le (Nat.ne_of_gt hn))
  limb0 _ := rfl
  ofU64 _ _ := rfl
