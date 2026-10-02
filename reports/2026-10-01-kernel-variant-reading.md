# Kernel reading, round 1: variants of the 2026 bugs

Date: 2026-10-01. Source: Lean 4 at v4.35.0-rc3, commit 470d5ce (`trusted-base/kernel-inventory.json`). The method is variant analysis. For each class of fixed bug, state the invariant it broke, then find every other code path with the same shape and check whether that path keeps the invariant. Receipts K077 to K086 are new; the map nodes are TB-K-ENV, TB-K-DEFEQ and TB-K-LEVEL.

## Class 1: free variables reaching a checker (CVE-2026-72711)

**Mechanism.** The fix's commit message and its regression test show it: checking the declaration's type makes the kernel create a fresh local, and the inference cache records that local's type. The value then names that local and gets the cached type (K084). Two facts make this possible, and both are still present at the pin by design:
- the inference cache answers before the switch that reaches `infer_fvar`'s context check (K080);
- every checker state starts the same `_kernel_fresh` name sequence, so a fresh name can be predicted (K081).

**Invariant.** Every term handed to a type checker is closed: no free variables, no metavariables. The kernel enforces this at the entry points, not inside the checker.

**Every entry path at the pin:**

| Path | Free-variable check before checking? |
|---|---|
| `add_axiom`, type | yes (`check_constant_val`) |
| `add_definition`, safe | yes, type then value |
| `add_definition`, unsafe | yes; header checked in the old environment, value in the new one with a fresh checker |
| `add_theorem` | yes, type then value |
| `add_opaque` | yes, the CVE fix (K061) |
| `add_mutual` | yes. One checker and its caches are shared across the block, and each value is checked for free variables just before it is checked (K083) |
| `add_inductive` | yes, for every type and constructor before anything else; also rejects the reserved `_nested` prefix (K063) |
| inductive module internals | its own generators (`_ind_fresh`, `_nested_fresh`) are distinct from `_kernel_fresh`; each internal checker is fresh, so caches do not carry over between calls |
| `add_quot` | no user terms |

**Verdict.** No unguarded path found. Two qualifications apply.
- The protection is one call per path, so a future declaration kind that forgets it reopens the CVE exactly. A structural fix would make the checker itself refuse fvars it did not create. That is a proposal, and nothing is filed upstream.
- The fix author notes that the comparator export format cannot express free variables, so the gold standard was never exposed to this class (K085, K086).

## Class 2: caches that are not functions of their key (#14806, and the CVE again)

**Invariant.** The type checker header states it: with no metavariables, and free variables globally unique with fixed types, a cached result depends only on its key (K082). The state holds seven caches: two inference caches (check and infer-only), `whnf_core`, `whnf`, the definitional-equality success and failure sets, and `unfold`.

**Variants checked.**
- **Order.** #14806 made definitional-equality caching depend on argument order. At the pin, both sets are keyed in a canonical hash order, and lookups try both orders when the hashes tie (K059).
- **Checking versus inferring.** These use separate inference caches, so a result computed without checking never answers a request to check.
- **Universe parameters in scope.** `m_lparams` (the parameters a term may mention) is not part of the key. This is safe only while a checker serves one parameter list. `add_mutual` shares one checker across the block, and it requires every member to have the same universe parameters. Hardening for that requirement is #14608, which the postmortem classes as not a soundness bug. So a one-parameter-list rule holds, and it is enforced by a check outside the cache.
- **Definition safety.** This is not in the key either. A state is never shared between checkers of different safety: the shared-state constructor has no caller in `src/kernel` or `src/library`. The kernel functions exposed to metaprograms (`is_def_eq`, `whnf`, `check` in `src/library/elab_environment.cpp`) build a fresh checker per call from the caller's local context, and they add no declarations.

**Verdict.** No variant found. The cache layer's soundness is a conjunction of conditions held up elsewhere: closed inputs (class 1), one parameter list per checker, and one safety level per state. None of them is checked where the cache is used.

## Class 3: deciding what is a Prop (#14613, #14807, #14843)

**Invariant.** A type is a proposition exactly when its sort's level is zero under every assignment of universe parameters.

**Variants checked.** Every Prop decision in the kernel goes through `normalizes_to_zero`:
- `type_checker::is_prop`, which now also requires a sort (#14807);
- the theorem check in `add_theorem`;
- the structure-eta helper in `inductive.h` (#14843);
- the inductive predicate, K-target and field-universe checks in `inductive.cpp`.

The one other level predicate on this path is `is_not_zero`, which decides whether an inductive type is a predicate for some assignment.

**Verified.** Both predicates are exact, not merely sound. `Formalization/Kernel/Level.lean` models kernel levels, mirrors the two C++ functions case for case, and proves:
- `normalizesToZero l = true ↔ ∀ σ, eval σ l = 0`;
- `isNotZero l = true ↔ ∀ σ, eval σ l ≠ 0`.

The semantics of `imax` follow Lean's own `Nat.imax` (K079). The hard step is the `max` case of the second statement. It is proved by monotonicity of evaluation in the assignment, which pushes both sides to the all-zero assignment. The proof uses only the three standard axioms. Its examples include `imax 1 0`, the case #14613 turned on. The 2026 Prop bugs were therefore in what reached these predicates (a missing `ensure_sort`, a syntactic comparison), never in the predicates themselves.

**Scope of the claim.** What is proved is a mirror. That it matches the C++ rests on reading two 12-line functions against their receipts. A differential test against the compiled kernel would close that gap mechanically. It is now written: see the addendum below.

## Next

**Done: `is_geq` is sound.** This is the universe comparison that gates constructor-field universes in `inductive.cpp` (K093). It was staged in the blueprint with five floors and is now closed in `Formalization/Kernel/LevelGeq.lean`, which mirrors `mk_max`, `mk_imax`, `is_norm_lt`, `normalize` and `is_geq_core`. Two modelling choices:
- `std::sort` is abstracted as any sort meeting its postcondition;
- the mutual recursion takes fuel and answers `false` when it runs out, which is the safe answer.

The proved statements:
- `is_norm_lt` is a strict total order, so `std::sort` is well defined on it. Rather than case analysis, the proof shows `normLt` is exactly lexicographic order on a prefix-free encoding of levels and inherits the order laws.
- `normalize` preserves meaning under any such sort.
- `is_geq` is sound: true implies the inequality under every assignment.

The proofs use only the standard axioms.

**Finding.** The sort is load-bearing for soundness. With the sort replaced by the identity, `tests/LevelGeqProp.lean` finds 1,821 violations; `max 3 (max 1 u)` normalizes to `max 1 u`. `normalize` keeps only the last leading explicit universe (K090), and that is the largest only on sorted input. The comparator's order laws are therefore part of the kernel's soundness argument, not just a precondition for `std::sort`.

**Mirror against the compiled kernel.** `tests/LevelGeqDiff.lean` sends 1,611 random declarations of the form `inductive T.{u0,u1,u2} (X : Sort F) : Sort R | mk : X → T X` straight to the kernel, without the elaborator. For each, acceptance turns on `is_geq(R, F)` for the constructor field. The mirror agrees on every declaration that reached that check: 630 accepted and 896 rejected as "too big". This tests the mirror's faithfulness; it does not prove it.

**Second finding: level equivalence is incomplete.** The other 85 declarations were rejected earlier, all with an application type mismatch. The cause is in `is_equivalent`, which compares normal forms structurally (K094). `normalize`'s `imax` case returns `mk_imax`'s result without re-normalizing it (K095). So `imax u 3` normalizes to `max u 3`, while `max u 3` normalizes to `max 3 u`, and the kernel cannot identify the two even though they are equal under every assignment.

`tests/LevelEquivGap.lean` shows this on the pinned toolchain: both conversions between `Sort (imax u 3)` and `Sort (max u 3)` are rejected, and the `max`/`max` control is accepted. The mirror reproduces both normal forms exactly.

This rejects valid terms, so it is incompleteness, not unsoundness. It is reachable only by building terms directly, because the elaborator simplifies `imax u 3` first. It is already reported upstream as leanprover/lean4#12747 (open, P-low); `2026-10-01-level-equivalence-gap.md` verifies it against the semantics, the elaborator, and the four other kernels.

**Still to do:**
- `check_uniform_ind_occs` and nested-inductive elimination (the #14576 and #14582 site), read against ind-models, which constructs the same objects independently.
- ~~A differential harness running the C++ predicates against the Lean mirrors.~~ Done 2026-10-02, see the addendum.

## Addendum, 2026-10-02: the two predicates against the compiled kernel

`tests/LevelPredDiff.lean` reads each predicate off a kernel decision it controls, sending declarations without the elaborator:
- **`normalizes_to_zero`**: a theorem whose type is an axiom `P : Sort L`. `add_theorem` accepts it exactly when `is_prop(P)`, which at the pin is `normalizes_to_zero(L)` (`environment.cpp:201`, `type_checker.cpp:388`).
- **`is_not_zero`**: an inductive `T : Sort L` with two constructors. Its recursor eliminates into every universe, and so carries one extra universe parameter, exactly when `is_not_zero(L)` (`inductive.cpp:292` and `522`).

The test ran 1,514 levels: 14 hand-picked ones, including `imax 1 0` and the `max` case of `isNotZero_iff`, and 1,500 random ones weighted toward `imax`. The kernel said zero 324 times and not-zero 617 times, and **both mirrors agree with it on every level**.

Negative control: two deliberately wrong mirrors were run through the same harness on 314 levels, and it caught them 58 times.
- One mirror tested zero syntactically, the shape of the #14613 bug.
- The other read both sides of `imax`.

This is a test of the mirror's faithfulness, not a proof of it. CI runs it on every push.

