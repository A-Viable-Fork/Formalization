# The normalize patch, compiled and run

Date: 2026-10-03. Follows `2026-10-02-normalize-completeness.md` and `2026-10-03-level-decide.md`. Map node: TB-K-LEVELEQ. Outbound: OB-2.

## Question

`reports/normalize/normalize.patch` (structural variant: a `max` returned by `mk_imax` goes back through the max case) was tested only through its Lean mirror `normalizePatched`. Does it compile against the pinned C++, does the real kernel built with it behave as the mirror says, and does it break anything?

## Build

Lean 4 at 470d5ce (`git clone --filter=blob:none`, checkout 470d5ce1400764999581fd26d5d72b00d990b0f4), in the scratchpad, not in the repository. Packages added with apt: `ccache libgmp-dev libuv1-dev libzstd-dev` (cmake 3.28, clang 18 and gcc 13 present; GMP 6.3.0). Commands, as in `doc/make/index.md`:

```
cmake --preset release -DCMAKE_C_COMPILER=clang -DCMAKE_CXX_COMPILER=clang++
make -C build/release -j3            # stage0 from C, then stage1
patch -p1 < reports/normalize/normalize.patch
make -C build/release -j3            # rebuild
```

| step | time |
|---|---|
| unpatched build, stage0 + stage1 | 2,629 s (stage0 about 22 min, stage1 about 22 min) |
| patched rebuild | 104 s: `level.cpp` recompiled, `libleancpp` and `libleanshared.so` relinked; no `.olean` rebuilt (stage1's library is compiled by stage0) |

The kernel lives in `libleanshared.so`; `bin/lean` is byte-identical between the two builds (sha256 8856bb7b...). `libleanshared.so`: unpatched ffd80823..., patched c02763d1.... The binaries were copied to `toolchains/unpatched` and `toolchains/patched` in the scratchpad, sharing the stage1 `.olean` files by symlink.

**Compiled as-is.** The patch applied with no fuzz, compiled without warnings under clang (`-O3`, and `-O0 -DLEAN_DEBUG` with assertions on) and gcc `-Wall -Wextra`. `reports/normalize/normalize-compiled.patch` is `git diff 470d5ce -- src/kernel/level.cpp` of the built tree; its hunks are identical to `normalize.patch`, only the headers differ (git index line, function context). The moved block keeps the upstream typo "univierse" unchanged.

## Results

Harness: `tests/level-patched-kernel.sh <lean>` runs `tests/LevelEquivGap.lean`, `reports/gap/GeqKernel.lean`, `tests/LevelPatchedKernel.lean` (new) and the one-declaration export `reports/gap/gap.ndjson` through the binary's `leanchecker`. The repository's `.olean` files come from the pinned toolchain; the from-source binaries load them unchanged (same commit).

### 1. Unpatched from source reproduces the gap

Identical to the pinned release binary on every count: `gapMaxImax` and `gapImaxMax` rejected, control accepted; GeqB rejected with the application type mismatch; `gap.ndjson` rejected by `leanchecker`; all 24 class probes rejected; differential 0 disagreements with the pin mirror.

### 2. Patched kernel, class probes (each pair both ways)

| class | pinned | patched |
|---|---|---|
| gap `imax u 3` vs `max u 3` | rejected | **accepted** |
| P1 unsorted (also `imax u 3`) | rejected | **accepted** |
| P2 explicit not subsumed | rejected | **accepted** |
| P3 nested max not flattened | rejected | **accepted** |
| P4 offset not distributed | rejected | **accepted** |
| P5 offset over a possibly-zero branch | rejected | **accepted** |
| R1 to R6 | rejected | rejected |
| control `max u 3` vs `max 3 u` | accepted | accepted |
| control `imax u v` vs `max u v` (not equal) | rejected | rejected |

Also accepted now: GeqB (the inductive the pinned kernel rewrites and then rejects), and `gap.ndjson` through `leanchecker` ("Lean default kernel accepts the solution").

### 3. Differential against the mirror

`tests/LevelPatchedKernel.lean`, 2,592 pairs: equal pairs sampled from every semantic class (two parameters to size 6, three to size 5), every level over two parameters to size 5 against its own patched and pinned normal form, and 600 random pairs.

| binary | accepted | pin mirror disagreements | patched mirror disagreements | accepted but unequal |
|---|---|---|---|---|
| pinned release | 1,615 | 0 | 277 | 0 |
| unpatched from source | 1,615 | 0 | 277 | 0 |
| patched | 1,892 | 277 | **0** | 0 |

On the patched kernel every level is accepted against its own normal form (700 of 700; the pin rejects 30, its non-idempotence). `tests/LevelNormalizeComplete.lean` on the patched binary: patched failures 0; its pin-mirror assertions now fail as expected (equal pairs accepted 666 of 756).

### 4. Side effect: `is_geq` changes

Found by running the repository's other differential tests on the patched binary (LevelGeqProp, LevelPredDiff, NestedGuardDiff, LevelInstDiff, IsPropDiff, and after the merge InductiveGateDiff: 4,630 families, 0 disagreements): all unchanged except `LevelGeqDiff` (14 disagreements with the pin mirror, 0 before) and `LevelNormalizeDiff` (58, the expected gains).

`is_geq(l1, l2) = is_geq_core(normalize l1, normalize l2)`, used by the kernel only for an inductive type's field universe (inductive.cpp). `is_geq_core` is incomplete and shape-sensitive: its rule `succ^k a ≥ succ^k b if a ≥ b` needs both sides to carry the same outer offset. The patch distributes an outer offset into the `max` that `mk_imax` returns, so some pairs lose that rule and many more gain a decision. `tests/LevelGeqPatched.lean` (new) parameterizes the mirror by the normalizer:

- Exhaustive, two parameters to size 5, `R` never zero: 64,116 pairs. `is_geq` true under both 25,412; **pin only 8**; patched only 460; true but not `≥` under either: 0 (semantic check on `{0..B}^2`).
- Smallest pin-only pair: `R = (imax u1 (u0+1))+1`, `F = (imax u0 u1)+1`, with `R ≥ F` true. Pin normal form of `R` is `(max u1 (u0+1))+1`, which peels against `F`'s `+1`; patched is `max (u0+2) (u1+1)`, which does not. All 8 have this shape.
- Kernel: the 8 pin-only pairs are rejected by the patched kernel and accepted by the pinned one; the next 392 (patched-only) are accepted by the patched kernel. LevelGeqDiff's 3,000 random pairs: 0 disagreements with the patched mirror, 14 with the pin (gains, and at least one loss), and the 85 pairs the pinned kernel rejected before `is_geq` (the gap) now reach it.
- Surface syntax: `tests/LevelGeqPatchedSurface.lean` declares the smallest pair as an `inductive` and a `structure`. The elaborator rejects both on pinned and patched builds alike ("Invalid universe level ... max (u + 2) (v + 1)"), because it normalizes the result level before its own check. `Lean.Level.geq` called directly accepts all 8 pairs, so the elaborator's rejection here is a property of its inductive check, not of `Level.geq`.

So the patch is not monotone: it trades 8 accepted `is_geq` pairs for 460 at this size. The regression is reachable only by declarations sent to the kernel without the elaborator's inductive check (metaprograms, exports), on one probe tried.

### 5. Lean's own test suite

`ctest -j3 -R '^(elab|elab_fail|elab_bench|compile|compile_bench|misc|misc_dir|pkg)/' --timeout 900` in `build/release/stage1`, 3,754 tests (of 4,215; left out: lake, server, server_interactive, docparse, lint, bench, doc examples).

| build | passed | failed | time |
|---|---|---|---|
| unpatched | 3,751 | 3 | 927 s |
| patched | 3,751 | 3 | 1,073 s (other jobs running) |

Same 3 failures on both, environmental: `elab/async_tcp_server_client.lean` and `elab/async_udp_sockets.lean` (no sockets in the sandbox), `elab/file_not_found.lean` (runs as root, so the expected permission error does not occur). Per-test JUnit status identical on all 3,754. **No new failure.**

### 6. Kernel re-check of whole libraries

| export | declarations | pinned | unpatched | patched |
|---|---|---|---|---|
| this repository's closed library (`leanexport Formalization` at 7f34201, with its `Init` and `Lean` dependencies), 6,663,637 lines | 58,993 (42,772 thm, 15,826 def) | accepted, 76 s | accepted, 73 s | **accepted, 74 s** |
| Lean core (`leanexport Init Std Lean Lake`, piped) | 170,912 (80,082 thm, 85,154 def) | not run | accepted, 175 s | **accepted, 173 s** |

`lake check` runs `leanchecker --silent --from-export` on the export it builds (Lake `CLI/Check.lean`); here the export was built by the pinned toolchain and replayed through each binary's `leanchecker`. The paranoid checkers are external projects not in a from-source build, so `--paranoid` was not rerun.

## Verdicts

- **The patch compiles against 470d5ce as written: confirmed** (clang release and debug, gcc).
- **The unpatched from-source kernel reproduces the gap: confirmed**, identical to the release on every probe.
- **The patched kernel accepts P1 to P5 and the gap term: confirmed**, both directions, plus GeqB and `gap.ndjson`.
- **R1 to R6 are still rejected: confirmed.** The second gap is untouched, as the mirror says.
- **The patched kernel's `is_equivalent` agrees with `normalizePatched`: confirmed** on 2,592 pairs, 0 disagreements, 0 unsound acceptances.
- **The patch breaks something in Lean's test suite: dead** for the 3,754 elab, compile, misc and pkg tests (identical results). Untested: lake, server and docparse suites, Mathlib.
- **The closed library and Lean core still check: confirmed** (59k and 171k declarations).
- **The patch only adds acceptances: dead.** `is_geq` loses 8 of 64,116 exhaustively enumerated pairs (gains 460); the patched kernel rejects an inductive the pinned one accepts. Sound either way (both are proved or checked sound); it is a completeness trade. Reachable from the elaborator: not seen (one probe, rejected by the elaborator on both builds).

## Not done

No stage2 build (the core library was re-checked through the exporter instead). Mathlib not re-checked. The `is_geq` regression is measured to size 5 over two parameters only, and no fix for it is proposed or tested; a candidate is to make `is_geq_core` try the pin-shaped form when the patched one fails, or to peel a common minimum offset from every `max` argument. `tests/LevelGeqDiff.lean` and `tests/LevelNormalizeDiff.lean` assert the pin and would need their expectations changed if the patch lands upstream.

## Reproduce

Scratchpad `/tmp/claude-0/-home-user-Formalization/06261f54-5017-5e9b-bc75-9b387829a756/scratchpad`: source tree `lean4/` (patched working tree), binaries `toolchains/patched/bin/lean` and `toolchains/unpatched/bin/lean`, logs `build-*.log`, `ctest-*.log`, `ctest-*.xml`, `probe-*.log`, `geq-*.log`, `libcheck.log`, `stdcheck-*.log`. Cleaned up: `build/release/stage1/lib/temp` (1.6 GB of C and object files) and the two library exports; a rebuild of stage1 therefore recompiles from the C sources. Kept: stage0 (1.1 GB) and stage1's `.olean` files (3.2 GB), which the two `toolchains/` share by symlink. From the repository: `lake build Formalization`, then `tests/level-patched-kernel.sh <lean>` and `tests/level-patched-kernel.sh <lean> tests/LevelGeqPatched.lean`.

## Draft OB-2 row

| OB-2 | leanprover/lean4#12747 is one of two independent incompleteness gaps in level equivalence. Its class is wider than reported (unflattened max, unsubsumed explicit universe, undistributed offset, non-idempotent normalize) and includes `(imax 1 (max u v))+1` vs `(max u v)+1`, which the issue's reading misses. A structural patch (a `max` returned by `mk_imax` goes back through the max case) compiles against 470d5ce unchanged; the kernel built with it accepts all five classes, still rejects the six residual families (smallest `imax (max u 1) u` vs `u`), agrees with its proved Lean mirror on 2,592 pairs, passes 3,754 of Lean's elab, compile, misc and pkg tests exactly as unpatched, and re-checks Lean core and this library. Side effect: `is_geq` (inductive field universes) loses 8 and gains 460 of 64,116 pairs, so one directly built inductive the pin accepts is rejected; the elaborator rejected it first on the probe tried. | `reports/2026-10-03-patch-compiled.md`; `reports/normalize/normalize-compiled.patch`; `tests/LevelPatchedKernel.lean`, `tests/LevelGeqPatched.lean`, `tests/level-patched-kernel.sh`; `reports/2026-10-02-normalize-completeness.md`; `Formalization/Kernel/LevelEquivDecide.lean` | comment on leanprover/lean4#12747 with the patch, the residual families and the `is_geq` side effect | ready: awaiting sign-off on the comment text |

## Draft comment for leanprover/lean4#12747 (not posted)

> We compiled and tested a fix for the C++ half of this issue against 470d5ce (v4.35.0-rc3).
>
> **Cause.** In `normalize`'s `IMax` case, `mk_imax(l1, l2)` can return a `max` (when `l2` is never zero), and that `max` is returned without the sort, explicit-universe subsumption, deduplication and offset distribution the `Max` case applies. Besides the unsorted case reported here (`imax u 3` vs `max u 3`), the same cause gives: `imax (u+1) 1` vs `u+1` (explicit not subsumed), `imax u (max v 1)` vs `max u (max v 1)` (not flattened), `(imax u 1)+1` vs `(max u 1)+1` (offset not distributed), and `(imax 1 (max u v))+1` vs `(max u v)+1`, via the `imax 1 x = x` branch, where the right side can be zero. `normalize` is also not idempotent, so `is_equivalent(l, normalize l)` can fail.
>
> **Patch.** Move the `Max` case's body after `push_max_args` into a helper and send a `max` from `mk_imax` through it (diff attached, about 50 lines, behaviour of the `Max` case unchanged). With it, all five cases above are accepted, `normalize` is idempotent on every level we enumerated, and the patched normalizer's `is_equivalent` is complete whenever every `imax` right side is `is_not_zero` (proved for a Lean model of the patched function). Lean's elab, elab_fail, compile, misc and pkg tests (3,754) give identical results with and without it, and core re-checks from an export.
>
> **Side effect to weigh.** `is_geq` is shape-sensitive (`succ^k a ≥ succ^k b` needs equal outer offsets), and the patch distributes offsets, so `is_geq((imax v (u+1))+1, (imax u v)+1)` goes from true to false while many other pairs go from false to true (8 lost, 460 gained over all pairs of levels in two parameters up to size 5). The elaborator rejected the lost pair before the kernel in the one surface declaration we tried.
>
> **Not fixed.** A second, independent gap remains: an `imax` whose right side can be zero is never rewritten, so e.g. `imax (max u 1) u` vs `u`, `imax u (max u v)` vs `max u v`, `imax u (imax v w)` vs `imax (max u v) w` are still rejected. A case split on which parameters are zero, comparing patched normal forms, decides those; lean4lean decides them with Géran's canonical form.
