# The #12747 patch, made additive

Date: 2026-10-03. Follows `2026-10-03-patch-compiled.md`. Map nodes: TB-K-LEVELEQ, TB-K-LEVELGEQ, TB-K-LEVELDECIDE. Outbound: OB-2. Lean: `Formalization/Kernel/LevelAdditive.lean` (closed library). Challenge: `challenges/Challenges/Kernel/LevelAdditive.lean`. Patch: `reports/normalize/normalize-additive.patch`. Test: `tests/LevelAdditiveKernel.lean`. Receipts staged: `reports/normalize/receipts-pending.json` (K300 to K304).

## Question

The compiled patch (`normalize-compiled.patch`) closes #12747 but changes `normalize`, which `is_geq` also uses, and `is_geq` lost 8 of 64,116 enumerated pairs the pin accepts. Is there a change that keeps every pair the pinned kernel accepts, in `is_geq` and in `is_equivalent`, still closes P1 to P5, and whose behaviour is proved rather than searched?

## Why `is_geq` lost the 8 pairs

`is_geq(l1, l2) = is_geq_core(normalize l1, normalize l2)`, and `is_geq_core` is written against the shape `normalize` produces (level.h: "This function assumes l1 and l2 are normalized", K301). Its last rule, `succ^k a >= succ^k b if a >= b`, needs both sides to carry the same outer offset. At the pin, `(imax u1 (u0+1))+1` normalizes to `(max u1 (u0+1))+1`: the `max` that `mk_imax` returns keeps the outer `+1` outside. That peels against `F = (imax u0 u1)+1` and the recursive call `max u1 (u0+1) >= imax u0 u1` succeeds. The first patch sends that `max` through the max case, which pushes the offset onto every argument: `max (u0+2) (u1+1)`. Now the left side is a `max`, neither argument alone is `>= (imax u0 u1)+1`, and the offset rule never fires because there is no common outer offset left. All 8 lost pairs have this shape. The gains (460) are the mirror image: pairs where the pinned shape blocks a rule and the distributed one enables it.

## Design

Smallest change whose behaviour could be proved: keep the pinned `normalize`, add the patched one beside it, and use the patched one only in `is_equivalent`, after the pinned test.

```
static level normalize_core(level const & l, bool renorm_imax);   // the IMax case renormalizes a max only when renorm_imax
level normalize(level const & l) { return normalize_core(l, false); }
bool is_equivalent(level const & lhs, level const & rhs) {
    check_system("level constraints");
    return lhs == rhs || normalize(lhs) == normalize(rhs) ||
        normalize_core(lhs, true) == normalize_core(rhs, true);
}
```

`normalize`, `is_geq` and `normalizes_to_zero` (whose contract names `normalize`, K302) are unchanged. The max case's tail moves into the helper `normalize_max_args`, as in the first patch. Diff against 470d5ce: one file, 65 insertions, 46 deletions (the first patch: 52, 41). Against the first patch: 13 lines.

Options not taken:

- Offset-aware `is_geq_core` (peel a common minimum offset from every `max` argument). Would keep the 460 gains, but dominating the pin needs a new completeness-style argument about `is_geq_core`, not proved.
- `is_geq` trying both normal forms at every recursive call. Monotone by an easy induction, but up to `2^depth` work.
- Dropping the middle disjunct (`normalize(lhs) == normalize(rhs)`). Safe exactly when `normalize_core(normalize l, true) = normalize_core(l, true)`: true on every one of 12,163 levels enumerated (two parameters to size 7, three to size 6), not proved. Kept, so monotonicity is a disjunct. Cost: two more normalizations, only when the pinned forms differ (in `is_def_eq` on levels, K303, and the mutual-universe check, K304). Not measured beyond the timings below.

## Proofs

`Formalization/Kernel/LevelAdditive.lean`, closed library, no sorry, no omega (`tests/KernelExposure.lean`: checked 1139, exposed 0). Mirror: `normalizeFlag sort renorm` is `normalize_core`, `isGeqAdd` the revised `is_geq` (`is_geq_core` over `normalizeFlag sort false`), `isEquivalentAdd` the revised `is_equivalent`.

| theorem | says |
|---|---|
| `normalizeFlag_false` | `normalizeFlag sort false l = normalize sort l`: the refactor leaves the pinned normalizer unchanged |
| `normalizeFlag_true` | `normalizeFlag sort true l = normalizePatched sort l`: the flag's other side is the first patch's normalizer |
| `isGeqWith_normalize` | `is_geq` written over a normalizer parameter is `LevelGeq.isGeq` when given the pinned `normalize` |
| `isGeqAdd_eq` | the revised `is_geq` equals the pinned one, every pair, every fuel |
| `isGeqAdd_of_pin` | **monotonicity over the pin**: `isGeq sort n l1 l2 = true -> isGeqAdd sort n l1 l2 = true` |
| `isGeqAdd_sound` | from `isGeq_sound` (TB-K-LEVELGEQ) |
| `isEquivalentAdd_of_pin` | every pair the pinned `is_equivalent` accepts is accepted |
| `isEquivalentAdd_of_patched` | every pair the first patch's `is_equivalent` accepts is accepted |
| `isEquivalentAdd_sound` | from `eval_normalize` and `eval_normalizePatched` |
| `complete_imaxNZ_add` | complete on #12747's fragment (every imax right side passes `is_not_zero`), from `complete_imaxNZ` (TB-K-LEVELDECIDE) |
| `isGeqAddK_of_pin`, `isGeqAddK_sound`, `isEquivalentAddK_of_pin`, `isEquivalentAddK_sound`, `complete_imaxNZ_addK` | the same with the insertion sort |

All for every sort meeting `std::sort`'s postcondition. The design makes both monotonicity results short: one is an equation, the other a disjunct. The work is in `normalizeFlag_false` and `normalizeFlag_true` (well-founded induction through unfolding lemmas for the three normalizers), which tie the one C++ function with a flag to the two mirrors already proved. Non-degeneracy, by kernel evaluation in the file: `imax u 3 = max u 3` accepted, `imax u v = max u v` rejected, `isGeqAddK 8 ((imax u1 (u0+1))+1) ((imax u0 u1)+1) = true`, and the same pair `false` under `is_geq` over the first patch's normalizer.

Challenges and comparator: 15 theorems added to `challenges/comparator.json` (additive, nothing removed). `scripts/gold.sh`: PASS gold (accept, 36 s), both negative controls rejected. `scripts/check.mjs --check`: ok.

Faithfulness of the mirror to the patch is read, not proved, as for every mirror here; it is tested against the binary below.

## Real kernel

Build: the source tree of `2026-10-03-patch-compiled.md` with the additive patch applied over 470d5ce (`make -j3`; stage1 recompiled from C because `lib/temp` had been cleaned, about 26 min). `libleanshared.so` be944243...; `bin/lean` byte-identical to both earlier builds (8856bb7b...). Binaries in scratchpad `toolchains/additive`.

`tests/LevelAdditiveKernel.lean` through `tests/level-patched-kernel.sh`, three binaries:

| | pinned release | first patch | additive |
|---|---|---|---|
| gap and P1 to P5, both ways (12) | rejected | accepted | **accepted** |
| R1 to R6, both ways (12) | rejected | rejected | rejected |
| controls (equal accepted, unequal rejected) | as expected | as expected | as expected |
| `is_equivalent` differential, 2,592 pairs: accepted | 1,615 | 1,892 | **1,892** |
| disagreements with the additive mirror | 277 | 0 | **0** |
| accepted but unequal | 0 | 0 | 0 |
| `is_geq` inductive probe, all 64,116 pairs: accepted | 24,868 | 25,872 | **25,420** |
| rejected before `is_geq` | 2,340 | 0 | 0 |
| disagreements with the pin mirror (pairs reaching `is_geq`) | 0 | 468 | **0** |
| accepted but not `>=` | 0 | 0 | 0 |
| LevelGeqDiff's 1,611 random inductives: disagreements with the pin mirror | 0 | 14 | **0** |

Per pair, kernel against kernel, over the 64,116 inductives:

| from, to | lost | gained |
|---|---|---|
| pinned, first patch | 8 | 1,012 |
| pinned, additive | **0** | 552 |
| first patch, additive | 460 | 8 |

The 552 gains are the 2,340 declarations the pinned kernel rejected before `is_geq` because of the level-equivalence gap; once past it, every one gets the pin's `is_geq` answer (25,420 accepted = the pin mirror's true count). The 460 `is_geq` gains of the first patch are given up.

Also on the additive binary: tests/LevelEquivGap.lean (both gap terms accepted), reports/gap/GeqKernel.lean (GeqA, GeqB, GeqC accepted), tests/LevelPatchedKernel.lean (patched disagreements 0 on 2,592), `gap.ndjson` through `leanchecker` (accepted), tests/LevelGeqPatched.lean (kernel = pin mirror on all 400 differing pairs and 1,611 random), and the repository's differential tests: LevelGeqDiff, LevelPredDiff, InductiveGateDiff, IsPropDiff, NestedGuardDiff, LevelInstDiff all 0 disagreements, LevelGeqProp 0 violations, LevelNormalizeDiff 58 disagreements with the pin mirror, all gains (rejected but equal on 0..3: 0; unsound 0).

## Lean's test suite

`ctest -j3 -R '^(elab|elab_fail|elab_bench|compile|compile_bench|misc|misc_dir|pkg)/' --timeout 900` in `build/release/stage1`, the subset the earlier report used, 3,754 tests.

| build | passed | failed | time |
|---|---|---|---|
| unpatched | 3,751 | 3 | 927 s |
| first patch | 3,751 | 3 | 1,073 s |
| additive | 3,751 | 3 | 950 s (other jobs running) |

Per-test JUnit status identical to unpatched on all 3,754. The same 3 environmental failures on all three builds: `elab/async_tcp_server_client.lean`, `elab/async_udp_sockets.lean` (no sockets in the sandbox), `elab/file_not_found.lean` (runs as root). **No new failure.**

## Library re-check

| export | declarations | pinned release | additive |
|---|---|---|---|
| closed library (`leanexport Formalization` at a6b37b9, with `Init` and `Lean` dependencies), 6,927,002 lines | 43,365 thm, 16,161 def, 631 inductive, 244 opaque | accepted, 77 s | **accepted, 92 s** |
| Lean core (`leanexport Init Std Lean Lake`, piped) | as in the earlier report | not run | **accepted, 190 s** (export included) |

Exports built by the pinned toolchain, replayed through each binary's `leanchecker --from-export`. Timings taken with other jobs running (the ctest run overlapped), so they do not measure the extra normalizations.

## Verdicts

- **`is_geq` loses the 8 pairs because offset distribution removes the common outer offset `is_geq_core`'s last rule needs: confirmed** (all 8 have the shape; explained on the smallest).
- **The additive patch loses no pair the pinned `is_geq` accepts: proved** for the mirror (`isGeqAdd_eq`, `isGeqAdd_of_pin`) and **confirmed** on the binary (64,116 inductives, 0 lost kernel against kernel).
- **The additive `is_equivalent` keeps every pair the pin accepts and every pair the first patch accepts: proved** (`isEquivalentAdd_of_pin`, `isEquivalentAdd_of_patched`).
- **It is complete on #12747's fragment: proved** (`complete_imaxNZ_add`). P1 to P5 and the gap term accepted by the binary: **confirmed**. R1 to R6 still rejected: **confirmed**.
- **Sound: proved** (`isEquivalentAdd_sound`, `isGeqAdd_sound`); 0 unsound acceptances on the binary.
- **The binary matches the additive mirror: confirmed** on 2,592 equivalence pairs and 65,727 inductives, 0 disagreements.
- **The middle disjunct is redundant: likely** (12,163 levels, no counterexample), not proved, so it stays.
- **Lean's tests and the library re-checks are unaffected: confirmed** for the 3,754 elab, compile, misc and pkg tests (status identical per test), the closed library and Lean core. Untested: lake, server and docparse suites, Mathlib.
- **The patch costs nothing measurable: plausible, not measured.** The extra work runs only on a failed pinned comparison.
- **The first patch's 460 `is_geq` gains are worth keeping: open.** Not pursued; would need an offset-aware `is_geq_core` with its own proof.

## Not done

No stage2 build, no Mathlib re-check, no benchmark of the extra normalizations. The paranoid checkers are not part of a from-source build and were not rerun. Receipts K300 to K304 are staged, not merged into `trusted-base/receipts.js`.

## Reproduce

Scratchpad `/tmp/claude-0/-home-user-Formalization/06261f54-5017-5e9b-bc75-9b387829a756/scratchpad`: `add/run.sh <pinned|patched|additive> <tag> [tests]` wraps `tests/level-patched-kernel.sh` and saves per-pair `is_geq` verdicts to `add/geqbits-<binary>.txt`; `add/cmpbits.py` compares them; `add/check.sh` and `add/core.sh` replay exports; `add/ctest.sh` runs the ctest subset. Logs: `add/*.log`, `ctest-additive.{log,xml}`, `build-additive.log`.

## Draft OB-2 row

| OB-2 | leanprover/lean4#12747 is one of two independent incompleteness gaps in level equivalence. Its class is wider than reported (unflattened max, unsubsumed explicit universe, undistributed offset, non-idempotent normalize) and includes `(imax 1 (max u v))+1` vs `(max u v)+1`, which the issue's reading misses. An additive patch (keep `normalize`; add a flag that sends a `max` returned by `mk_imax` back through the max case; `is_equivalent` tries the flagged normal forms only after the pinned ones differ) compiles against 470d5ce. Proved for its mirror: `is_geq` unchanged, `is_equivalent` accepts every pair the pin accepts, sound, complete on #12747's fragment. The kernel built with it accepts all five classes, still rejects the six residual families (smallest `imax (max u 1) u` vs `u`), agrees with the mirror on 2,592 equivalence pairs and 65,727 inductives, loses none of 64,116 inductives the pin accepts, passes Lean's elab, compile, misc and pkg tests as unpatched, and re-checks Lean core and this library. The earlier non-additive patch is superseded. | `reports/2026-10-03-patch-additive.md`; `reports/normalize/normalize-additive.patch`; `Formalization/Kernel/LevelAdditive.lean`; `tests/LevelAdditiveKernel.lean`; `reports/2026-10-03-patch-compiled.md`; `Formalization/Kernel/LevelEquivDecide.lean` | comment on leanprover/lean4#12747 with the additive patch and the residual families | ready: awaiting sign-off on the comment text |

## Draft comment for leanprover/lean4#12747 (not posted)

> We wrote, proved (for a Lean model) and tested a fix for the C++ half of this issue against 470d5ce (v4.35.0-rc3).
>
> **Cause.** In `normalize`'s `IMax` case, `mk_imax(l1, l2)` can return a `max` (when `l2` is never zero), and that `max` is returned without the sort, explicit-universe subsumption, deduplication and offset distribution the `Max` case applies. Besides `imax u 3` vs `max u 3`, the same cause gives: `imax (u+1) 1` vs `u+1`, `imax u (max v 1)` vs `max u (max v 1)`, `(imax u 1)+1` vs `(max u 1)+1`, and `(imax 1 (max u v))+1` vs `(max u v)+1` (via `imax 1 x = x`). `normalize` is also not idempotent.
>
> **Why not just fix `normalize`.** We first sent the `max` from `mk_imax` through the max case inside `normalize`. That fixes `is_equivalent`, but `normalize` also feeds `is_geq` (the inductive field-universe check), whose offset rule needs equal outer offsets, so distributing offsets changes its answers: over all pairs of levels in two parameters up to size 5, 8 pairs the current kernel accepts are rejected (smallest `(imax v (u+1))+1 >= (imax u v)+1`), 460 others gained.
>
> **Patch (attached, `level.cpp` only, +65/-46).** Move the `Max` case's tail into a helper; turn `normalize` into `normalize_core(l, renorm_imax)` with `normalize(l) = normalize_core(l, false)` unchanged; in `is_equivalent`, after the existing test fails, compare `normalize_core(·, true)`. `is_geq` and `normalizes_to_zero` are untouched. For a Lean model of the patched functions we proved: `is_geq` is unchanged, `is_equivalent` accepts every pair it accepted before, it stays sound, and it is complete whenever every `imax` right side is `is_not_zero`. A kernel built with the patch accepts all five cases above, rejects none of 64,116 enumerated inductive declarations the current kernel accepts, gives the same results on Lean's elab, elab_fail, compile, misc and pkg tests, and re-checks core from an export. The extra normalizations run only when the old comparison fails.
>
> **Not fixed.** A second, independent gap remains: an `imax` whose right side can be zero is never rewritten, so `imax (max u 1) u` vs `u`, `imax u (max u v)` vs `max u v`, `imax u (imax v w)` vs `imax (max u v) w` are still rejected. A case split on which parameters are zero, comparing the new normal forms, decides those (also proved for the model).

## Draft node text

TB-K-LEVELDECIDE, replace "reports/normalize/normalize.patch, not compiled" and the last sentence before "No omega" with:

> The patch is now additive and compiled (reports/normalize/normalize-additive.patch): normalize stays the pinned function and is_equivalent compares the patched normal forms only after the pinned ones differ. Formalization/Kernel/LevelAdditive.lean proves for its mirror that the flag's two settings are exactly the pinned and patched normalizers, that is_geq is unchanged, that is_equivalent accepts every pair the pin accepts, and that it is sound and complete on #12747's fragment. The kernel built with it agrees with the mirror on 2,592 equivalence pairs and 65,727 inductive declarations and loses none of the 64,116 the pinned kernel accepts (reports/2026-10-03-patch-additive.md). The pinned kernel still runs neither the patch nor the case split.

Lean list addition: `Formalization.Kernel.LevelAdditive.normalizeFlag_false`, `normalizeFlag_true`, `isGeqAdd_eq`, `isGeqAdd_of_pin`, `isEquivalentAdd_of_pin`, `isEquivalentAdd_of_patched`, `isEquivalentAdd_sound`, `complete_imaxNZ_add` and their `K` forms. Receipts: K300 to K304 once landed. No new node: the result refines TB-K-LEVELDECIDE's proposed fix; TB-K-LEVELEQ (pinned kernel incomplete) and TB-K-LEVELGEQ (pinned `is_geq` sound) are unchanged in status.
