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
   (expr.cpp). `whnf` and `is_def_eq_core` are oracles.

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
  | .const m [] => m == n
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

/-- `nat_lit_to_constructor` (expr.cpp), on a literal. -/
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
