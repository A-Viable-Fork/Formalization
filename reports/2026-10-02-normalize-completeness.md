# Completeness of level equivalence: is #12747 the only gap?

Date: 2026-10-02. Follows `2026-10-01-level-equivalence-gap.md`. Map node: TB-K-LEVELEQ. Evidence: `tests/LevelNormalizeComplete.lean` (in CI), `reports/normalize/` (compiled search, logs, C++ diff, elaborator probe). Blueprint: `Blueprint/Kernel/LevelNormalizeComplete.lean`.

## Question

The kernel's `is_equivalent` compares `normalize` outputs structurally (K095). The imax case returns `mk_imax`'s result without normalizing it again (K094), so `imax u 3` and `max u 3` get different normal forms. That is leanprover/lean4#12747. Is it the only source of incompleteness? If not, what is left after a fix?

## Method

**Mirrors.** The pinned `normalize` is the closed library's mirror (`Formalization.Kernel.LevelGeq.normalize`), sorted by insertion sort on `normLt`. Two patches were mirrored:
- **Patch A** (proposed). When `mk_imax` returns a `max`, its arguments go back through the max case: sort, explicit subsumption, deduplication, offset. Written structurally as `normalizePatched`.
- **Patch B** (rejected). The literal reading of #12747: an `imax` whose right side is never zero is normalized as a `max`.

The full pinned `level.cpp` was fetched for the patch (sha256 7cb927c6, matching the landed source's meta). Parameter order: `name::cmp` compares strings, so `u0 < u1 < u2` agrees with the mirror's `Nat` order.

**Oracle.** Two levels over parameters `P` are equal under every assignment iff they agree on `{0, 1, B}^P`, with `B ≥ N + 2` and `N` bounding every succ count. Whether a level is zero depends only on which parameters are zero. So on each region "these parameters are 0, the rest ≥ 1", every `imax` is decided, and the level is `max(c, max_i (x_i + a_i))` with `c, a_i ≤ N`. Raising one coordinate to `B` reads off whether `x_i` occurs and its offset, since `B + a_i` exceeds every other term. The all-ones point then fixes the constant. The oracle is cross-checked against the full grid `{0..B}^P` in the test: 0 mismatches. Lean's `Level.isEquiv` is not used as an oracle.

**Search.** Every level up to a size (nodes; leaves `zero` and the parameters) is grouped by oracle class. A class whose members get more than one normal form is incomplete. Exhaustive: one parameter to size 11 (722,366 levels), two to size 9 (199,827), three to size 8 (112,416). Random: 300,000 levels each over two, three and four parameters, depth 5 to 6. Compiled search: `reports/normalize/explore/`. Logs: `search-enum.log` and `search-rand.log`. CI runs the interpreted test at sizes 9, 7 and 6.

**Kernel.** One probe per class goes straight to the compiled kernel as `fun (f : Sort l2 → Prop) (X : Sort l1) => f X`. That term checks iff `is_def_eq(Sort l1, Sort l2)`, which is `is_equivalent` (type_checker.cpp, `is_def_eq(level, level)`). A differential test sends 756 pairs of equal levels.

## Results

| search | classes | pin: incomplete (two imax-free NFs) | B: incomplete (two imax-free NFs) | A: incomplete (two imax-free NFs) | non-idempotent levels, pin / B / A |
|---|---|---|---|---|---|
| 1 param, size ≤ 11 | 155 | 113 (43) | 79 (0) | 79 (0) | 80,161 / 114 / 0 |
| 2 params, size ≤ 9 | 776 | 558 (127) | 307 (4) | 307 (0) | 24,123 / 318 / 0 |
| 3 params, size ≤ 8 | 1,891 | 1,185 (257) | 629 (13) | 629 (0) | 14,159 / 312 / 0 |
| random, 2 params | 631 | 457 (66) | 439 (10) | 439 (0) | 32,838 / 1,209 / 0 |
| random, 3 params | 9,347 | 4,717 (307) | 4,623 (70) | 4,621 (0) | 46,027 / 1,728 / 0 |
| random, 4 params | 32,449 | 10,563 (823) | 10,312 (159) | 10,303 (0) | 47,102 / 1,865 / 0 |

These counts measure the enumeration, which is dominated by `imax`. They do not measure practice: lean4lean's census found 99.8% of levels reaching comparisons `imax`-free (K102).

### Classes closed by patch A

One cause: the imax case returns `mk_imax`'s `max` unnormalized. Five symptoms, each verified rejected by the compiled kernel:

| id | smallest probe | pin normal forms |
|---|---|---|
| P1 unsorted (#12747 as reported) | `imax u 1` vs `max u 1` | `max u 1` / `max 1 u` |
| P2 explicit not subsumed | `imax (u+1) 1` vs `u+1` | `max (u+1) 1` / `u+1` |
| P3 nested max not flattened | `imax u (max v 1)` vs `max u (max v 1)` | unflattened / flat |
| P4 offset not distributed | `(imax u 1)+1` vs `(max u 1)+1` | `succ (max u 1)` / `max 2 (u+1)` |
| P5 offset over a possibly-zero branch | `(imax 1 (max u v))+1` vs `(max u v)+1` | `succ (max u v)` / `max (u+1) (v+1)` |

P5 comes from `mk_imax`'s `imax 0 x = imax 1 x = x` branch, where the right side can be zero. Patch B does not reach it: B leaves 4, 13, 10, 70 and 159 classes with two imax-free normal forms, and A leaves none. The pinned normalizer is also not idempotent (80,161 levels at one parameter); `l` against `normalize l` is then a counterexample by soundness. Under A it is idempotent on every level searched.

### Residual after patch A

Every residual class has a member whose patched normal form keeps an `imax a b` with `b` able to be zero. No class has two different imax-free patched normal forms. Families, by inspection of the smallest examples (not an automatic partition), all rejected by the kernel:

| id | identity | smallest probe |
|---|---|---|
| R1 guard implied | `imax a b = max a b` when `b = 0` forces `a = 0` | `imax u (max u v)` vs `max u v` |
| R2 first argument under the guard | `imax a b` depends on `a` only where `b ≠ 0` | `imax (max u 1) u` vs `u` (sizes 5 and 1; the smallest residual) |
| R3 nested guard | `imax a (imax c b) = imax (max a c) b` | `imax u (imax v w)` vs `imax (max u v) w` |
| R4 cross-base subsumption | `max x y = y` with different bases | `max v (imax u v)` vs `imax u v` |
| R5 distributivity | `imax a (max b c) = max (imax a b) (imax a c)` | `imax u (max v w)` vs `max (imax u v) (imax u w)` |
| R6 piece merge | pieces combine into a plain level | `max 1 (imax (u+1) u)` vs `u+1` |

**Surface syntax reaches these, and the elaborator rejects them first.** A Pi type's sort is an `imax`, so `def r2 (A : Sort (max u 1)) (B : Sort u) : Sort u := A → B` asks for R2. The elaborator fails with a type mismatch on all five probes tried (R1 to R4, R6; `normalize/elab.log`). So its own level check is incomplete in the same places, and no kernel-only rejection was seen there.

### Kernel

All 12 class probes are rejected, as the pinned mirror predicts. Controls: `max u 3 = max 3 u` is accepted, and the unequal `imax u v` vs `max u v` is rejected. Differential: 756 equal pairs, 511 accepted and 245 rejected, 0 disagreements with the `is_equivalent` mirror.

### Other fixes tried

- **`is_geq` both ways as a fallback.** It is sound, since `isGeq_sound` is proved. It identifies 52,306 of 325,232 residual ordered pairs at two parameters (16%), 6,480 of 145,410 at three (4%), and 1,172 of 95,016 at one (1%). It is not a fix.
- **Case split.** For each zero pattern `z`, substitute `0` for the parameters `z` marks and `succ p` for the others, then compare patched normal forms. This agrees with the oracle on every level searched: the three exhaustive sets, plus 200,000 random levels each over three and four parameters. No `imax` is left. The cost is `2^|params|` normalizations, needed only after the structural check fails.

## The patch

C++ diff against `src/kernel/level.cpp` at 470d5ce. Not compiled; the mirror is what was tested. Full diff: `reports/normalize/normalize.patch`. The max case's body moves unchanged into `normalize_max_args(buffer<level> & args, unsigned offset)`, and the imax case becomes:

```diff
     case level_kind::IMax: {
         auto l1 = normalize(imax_lhs(r));
         auto l2 = normalize(imax_rhs(r));
-        return mk_succ(mk_imax(l1, l2), p.second);
+        level m = mk_imax(l1, l2);
+        if (is_max(m)) {
+            // mk_imax returned a max of normal forms: sort and deduplicate it like any max
+            buffer<level> args;
+            push_max_args(m, args);
+            return normalize_max_args(args, p.second);
+        }
+        return mk_succ(m, p.second);
     }
     case level_kind::Max: {
         ...
             push_max_args(normalize(a), args);
-        std::sort(args.begin(), args.end(), is_norm_lt);
-        ... (moved to normalize_max_args)
-        return mk_max(rargs);
+        return normalize_max_args(args, p.second);
     }}
```

A two-line variant, `if (is_max(m)) return normalize(mk_succ(m, p.second));`, gives the same normal forms on every level searched (199,827 and 112,416 compared). It recurses on a non-subterm, and terminates only because normal forms are fixed points, so the structural form is preferred.

## Blueprint

`Blueprint/Kernel/LevelNormalizeComplete.lean` states `normalizePatched` and proves, from one owed floor:
- `complete_imaxNZ`: on levels where every `imax` right side is never zero (#12747's fragment), the patched `is_equivalent` is complete;
- `equiv_iff_caseSplit`: equality under every assignment holds iff the patched normal forms agree for every zero pattern.

Paid here: `eval_normalizePatched` (the patch preserves meaning) and `imaxFree_normalizePatched` (a decided guard leaves no `imax`; an always-zero level normalizes to `zero`). Owed: canonicity of imax-free normal forms, split as 2a `canon_of_imaxFree` (shape) and 2b `canon_eq_of_listMax` (the max-plus function determines a canonical list). `scripts/sorries.lean` lists 2 direct sorries and 3 inheriting declarations. The search checks 2a's shape on every imax-free patched normal form at the CI sizes: 0 off shape.

## Prior art

lean4lean already decides level equivalence completely. It uses Géran's canonical form for levels with `imax` ("A Canonical Form for Universe Levels in Impredicative Type Theory"). Core's incomplete `isEquiv` serves as the fast path: "when it rejects we fall back to the complete check" (lean4lean `Lean4Lean/Level.lean` at 8223d22). This was read, not receipted: landing it needs a node to cite the receipts, and `trusted-base/nodes.js` is not edited here. A ready spec is in `reports/normalize/land-spec-lean4lean.json` (K103, K104). So a complete structural procedure is known. Our case split is a second one, built on the kernel's own patched normalizer, and the incompleteness here is a property of this normal form's shape, not of the problem. lean4lean's acceptance of the gap term (previous report) fits this.

## Verdicts

- **#12747 is the only source of incompleteness: dead.** Six residual families remain after the fix, all kernel-rejected.
- **Patch A closes #12747's class (P1 to P5): confirmed by search** at every size above (no class with two imax-free normal forms; idempotent). It is proved on the never-zero fragment modulo floor 2.
- **Patch B (literal #12747): needs refinement.** It leaves P5 and is not idempotent.
- **The patched normalizer is complete: dead.** Smallest counterexample: `imax (max u 1) u` vs `u`, rejected by the compiled kernel.
- **Residual = levels whose patched normal form keeps an imax with a possibly-zero guard; imax-free normal forms are canonical: confirmed by search** at the sizes above. The general claim is plausible, and owed as floor 2.
- **Case split plus patch A is a complete decision procedure: confirmed by search**, and proved modulo floor 2.
- **Ordering ties as a source: dead.** `normLt` is a proved strict total order, and no residual class involves two imax-free forms.
- **Reachability:** the residual is reachable from surface syntax, and the elaborator rejects it first (five of five probes). No kernel-only rejection was found outside directly built terms.

## Not done

The C++ patch is not compiled or run. The elaborator probe covers five terms, not a search. Floor 2 is not proved. README's library description says `Blueprint/` is empty; it is not edited here. Upstream comment on #12747 (P5 and the residual) is outward-facing and waits for a go-ahead.

## Draft node text: TB-K-LEVELEQ

> False at the pin, in the safe direction. is_equivalent compares normal forms structurally, and two independent gaps make it incomplete. (1) normalize's imax case returns mk_imax's result without normalizing it again. So imax u 3 normalizes to max u 3 but max u 3 to max 3 u. The same cause leaves a nested max unflattened, an explicit universe unsubsumed and an offset undistributed, and makes normalize non-idempotent. This is leanprover/lean4#12747 (open), plus one case the issue's reading misses: (imax 1 (max u v))+1 against (max u v)+1. (2) No structural rule handles an imax whose right side can be zero. imax (max u 1) u and u are equal and are rejected, as are five more families (reports/2026-10-02-normalize-completeness.md). The compiled kernel rejects one probe from every class (tests/LevelNormalizeComplete.lean, in CI); a differential over 756 equal pairs agrees with the mirror. All of this is incompleteness, not unsoundness. Pi types reach class (2) from surface syntax, but the elaborator rejects those terms first. A proposed patch (renormalize a max returned by mk_imax) closes (1) by exhaustive search to size 8 to 11 and on 900,000 random levels, and leaves (2). A zero-pattern case split over the patched normalizer is complete on every level searched. Blueprint/Kernel/LevelNormalizeComplete.lean states both results, with floors 1 and 3 paid and canonicity of imax-free normal forms owed. lean4lean decides equivalence completely with Géran's canonical form (read, not yet receipted), which fits its acceptance of the gap term. Verified real and reported upstream as before (K094 to K097).
