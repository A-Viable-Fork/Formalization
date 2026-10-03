# Cached level data, level equality and is_lt, proved on the level model

Date: 2026-10-03. Target #9 (level-basics) of `reports/2026-10-03-kernel-coverage.md`: "operator== on levels is structural equality, is_lt is a strict order, and the cached has_param / has_mvar / depth data are exact". It turns three assumptions of the level nodes into theorems: structural level equality (TB-K-LEVELNORM), the has_param flag (TB-K-LEVELINST) and, implicitly, the depth that mk_max reads (TB-K-LEVELGEQ).

Files: `Formalization/Kernel/LevelData.lean` (closed library, 983 lines, 64 theorems), `challenges/Challenges/Kernel/LevelData.lean` (27 claims added to `challenges/comparator.json`, no definition holes), `tests/LevelDataDiff.lean` (in CI), staged receipts `reports/leveldata/receipts-pending.json` (K200 to K220).

## Source

level.cpp, level.h, Level.lean, hash.h and hash.cpp were fetched at 470d5ce. The git blob hashes of level.cpp (8171e16), level.h (bc551a6), hash.h (105ec6c) and hash.cpp (526411a) match `trusted-base/kernel-inventory.json`. The sha256 of level.cpp and Level.lean match their existing `meta.json`. Level.lean is outside the inventory (it is under src/Lean); its sha256 matches the landed source `lean4-470d5ce-Level_lean`. New excerpts: `lean4-470d5ce-level/excerpt-5.txt`, `lean4-470d5ce-Level_lean/excerpt-2.txt`, and a new source, `lean4-470d5ce-level_h`.

## What the C++ does

The C++ does not compute the cached fields. `hash`, `get_depth`, `has_param` and `has_mvar` call functions exported from Lean (K200, K201, K215). `Level` is the Lean inductive whose computed field `data` is set by every constructor (K214). The C++ builds levels only through the exported constructors (K216), so every level the kernel holds carries the field. The field is one 64-bit word packed by the C++ `lean_level_mk_data` (K202, K213). It holds the low 32 bits of the hash, hasMVar at bit 32, hasParam at bit 33 and the depth from bit 40, and it panics when the depth exceeds 16777215. The Lean accessors unpack it (K211, K212).

`operator==` (K203 to K205) answers false on different kinds, then on different cached hashes. It answers true on pointer equality, then compares names. For the other kinds it answers false on different cached depths before it compares the children. `is_lt(a, b, use_hash)` (K207, K208) compares pointer, depth, kind and (with use_hash) hash, then answers false on equal levels, then compares names or the children left to right. Its list version is K209. `mk_max` reads `get_depth` on two explicit levels (K146). `mk_imax` reads `is_one`, which is `operator==` against one (K210, K092).

## Mirror and theorems

Namespace `Formalization.Kernel.LevelData`. `LevelM` is `Level` with metavariables. Its constructors are in the `level_kind` order (K218), and names are `Nat`. `ofLevel` embeds the metavariable-free levels of the earlier files. Shifts are products and quotients by the literals 2^32, 2^33 and 2^40. No proof computes a power or a literal of 2^63 or more, so no kernel GMP call is added. `mixHash`, the name hashes and pointer equality are parameters: `mix`, `hn`, `hm` and `eqp`. Signatures below are abbreviated; the exact statements are in the challenge file.

```lean
-- packing (K202, K211, K212)
theorem dHash_mkData (h d : Nat) (m p : Bool) : dHash (mkData h d m p) = h % b32
theorem dHasMVar_mkData (h d : Nat) (m p : Bool) : dHasMVar (mkData h d m p) = m
theorem dHasParam_mkData (h d : Nat) (m p : Bool) : dHasParam (mkData h d m p) = p
theorem dDepth_mkData (h : Nat) {d : Nat} (m p : Bool) (hd : d < b32) : dDepth (mkData h d m p) = d
theorem mkData_lt (h : Nat) {d : Nat} (m p : Bool) (hd : d ≤ maxDepth) :
    mkData h d m p < b40 * 16777216                                -- 2^64: no wrap
-- the computed field (K214), for every mix, hn, hm
theorem hasParam_data : ∀ l, dHasParam (data mix hn hm l) = occParam l
theorem hasMVar_data : ∀ l, dHasMVar (data mix hn hm l) = occMVar l
theorem occParam_iff : ∀ l, occParam l = true ↔ ∃ n, n ∈ params l
theorem depth_data : ∀ l, sdepth l ≤ maxDepth → dDepth (data mix hn hm l) = sdepth l
theorem panics_iff (l : LevelM) : ¬ Panics mix hn hm l ↔ sdepth l ≤ maxDepth
theorem ne_of_hash_ne {a b} (h : dHash (data mix hn hm a) ≠ dHash (data mix hn hm b)) : a ≠ b
theorem ne_of_depth_ne {a b} (h : dDepth (data mix hn hm a) ≠ dDepth (data mix hn hm b)) : a ≠ b
-- operator== (K203-K205), for every hash and depth function
theorem levelEq_iff {hs ds eqp} (he : EqpSoundM eqp) (a b : LevelM) :
    levelEq hs ds eqp a b = true ↔ a = b
-- is_lt (K207-K209), both values of use_hash, every hash and depth function
theorem isLt_irrefl (heq : ∀ a b, eq a b = true ↔ a = b) (a) : isLt useHash hs ds eqp eq a a = false
theorem isLt_trans (he) (heq) {a b c} : isLt .. a b = true → isLt .. b c = true → isLt .. a c = true
theorem isLt_total (he) (heq) {a b} : isLt .. a b = false → isLt .. b a = false → a = b
theorem isLtList_irrefl / isLtList_trans / isLtList_total   -- the same for lists
theorem isLtK_strictTotal (useHash) (he) :    -- on the cached hash, depth and operator==
    let lt := isLt useHash (hashK mix hn hm) (depthK mix hn hm) eqp (eqK mix hn hm eqp)
    (∀ a, lt a a = false) ∧ (∀ a b c, lt a b → lt b c → lt a c) ∧ (∀ a b, ¬lt a b → ¬lt b a → a = b)
-- where the earlier files assumed these facts
theorem hpK_eq : hpK mix hn hm = hasParam
theorem hpK_sound : HpSound (hpK mix hn hm)
theorem eval_instantiate_data {eqp} (he : EqpSound eqp) (σ ps ls l) :
    eval σ (instantiate (hpK mix hn hm) eqp ps ls l) = eval (substAssign σ ps ls) l
theorem eqK_iff {eqp} (he : EqpSoundM eqp) (a b) : eqK mix hn hm eqp a b = true ↔ a = b
theorem eqK_ofLevel {eqp} (he : EqpSoundM eqp) (a b : Level) :
    eqK mix hn hm eqp (ofLevel a) (ofLevel b) = (a == b)
theorem mkMaxC_kernel {eqp} (he) {l1 l2} (h1 : sdepth (ofLevel l1) ≤ maxDepth) (h2 : ...) :
    mkMaxC (fun l => depthK mix hn hm (ofLevel l)) (fun a b => eqK mix hn hm eqp (ofLevel a) (ofLevel b))
      l1 l2 = mkMax2 l1 l2
theorem mkImaxC_kernel ... = mkImax l1 l2
```

Crux record. Hard step: transitivity of `is_lt`. Disposition: bypassed, as for `is_norm_lt`. `isLt_iff` shows `isLt` is lexicographic order on a prefix-free code (depth, kind, optional hash, then names or children), and the laws follow from lexicographic order. Second hard step: the `operator==` shortcuts. Disposition: pre-empted by choice of object. Hash and depth enter as functions of the level, so a shortcut can only answer false on unequal levels, whatever the hash is. The packing step is proved, not pre-empted: `(uint32_t) h` is what keeps hash bits out of the flags (non-degeneracy example `dHasParam (0 + b33) = true`).

Non-degeneracy. A pointer test that never answers true is sound, and so is structural equality (`eqpFalse_sound`, `eqpBeq_sound`). With a constant hash, `levelEq` still separates `param 0` and `param 1`. `use_hash` changes the order (two `rfl` examples), so there are two different strict total orders. On `max u v` the depth is 1 and the offset is 0, which is why `mk_max` may read the depth only on explicit levels.

The proofs avoid omega: `tests/KernelExposure.lean` reports `checked 548, exposed 0`. Axioms: propext, Quot.sound and Classical.choice at most (`#print axioms` on six theorems; `panics_iff` and `mkData_lt` use propext only).

## Differential test

`tests/LevelDataDiff.lean` (in CI, about 30 s):

| Check | Result |
|---|---|
| 3000 random levels over u0..u3 and m0..m2, depth up to 7 (1951 with a parameter, 1930 with a metavariable): whole 64-bit `Level.data` word, `Level.hash`, `depth`, `hasParam`, `hasMVar`, and the exported `hashEx`, `depthEx` against the mirror with the runtime's `mixHash` and name hashes | data disagreements 0 |
| the same levels: flags against occurrence, depth against structural depth | exactness failures 0 |
| `Level.beq` (extern `lean_level_eq`, the C++ `operator==`) on 3002 pairs (1000 random, 1000 equal levels rebuilt as separate objects, 1000 one-leaf mutations, 2 found pairs with equal kind, 32-bit hash and depth and different structure, out of 600,000 random levels) against structural equality and against `levelEq` with the real hash and depth | operator== disagreements 0 |
| wrong mirrors caught | untruncated hash 2714 of 3000, depth as succ offset 1794, operator== from kind and hash only 2 (both collision pairs) |

The two collision pairs pass the C++ kind, hash and depth shortcuts, so the answer came from the structural comparison. Both were answered false, correctly. Example: `(max ((imax (imax (max u1 u3) 0) 0) + 1) u0) + 2` and `(max (imax (u3 + 1) (m0 + 2) (max u1 u3)) u1) + 2`, hash 1053956745.

Not reached:
- `is_lt` and `level_quick_cmp`. No function in src/kernel calls either at the pin (grep over all 38 kernel files), and no `@[extern]` binds them, so no FFI path reaches them.
- The depth panic. A level of depth 16777216 needs about 16.8 million nodes, and a panic aborts the process. The bound is proved, not tested.
- Pointer equality is exercised only on distinct objects: each test level is built twice.
- Names: the mirror's names are `Nat`, and the test maps u0..u3 and m0..m2 to them, so `name::operator==` and `name::operator<` on general names are not tested.

## Verdicts

- **has_param flag exact: proved (mirror), tested (fidelity).** For every level and every hash function, the flag is the occurrence of a parameter. This does not need the depth bound, because the flag bit sits below the depth field. LevelInst's `HpSound` holds for the real flag (`hpK_sound`). `eval_instantiate_data` is the substitution lemma with no flag hypothesis. `EqpSound` remains: pointer identity is a property of memory, not of the mirror. For the kernel's actual pointer behaviour, `eval_instantiateK` already needs neither oracle. The has_mvar flag is exact by the same proof. The kernel reads it only through the expression flags, which `Expr.mkData` computes in Lean (target #8, expr-flags, not covered).
- **operator== is structural equality: proved (mirror), tested (fidelity).** Every `==` on levels in the mirrors of Level, LevelGeq, LevelNormalize and LevelInst is `operator==` (`eqK_ofLevel`). TB-K-LEVELNORM's sentence "Level equality is structural, as the C++ operator== is" becomes a theorem. It rests on three things. Name equality is exact. `is_eqp` is sound. The cached word is the computed field of the level it sits in. The last holds because Lean objects are immutable and the field is written only by the constructor. An .olean stores fields computed by the same function under the same toolchain. That is reasoning, not proof.
- **Depth exact: proved below the panic bound.** The construction panics iff the structural depth exceeds 16777215 (`panics_iff`), so every level the kernel holds is below it. `mk_max` reads `get_depth` where `mkMax2` reads the offset, and the two agree on explicit levels (`mkMaxC_kernel`, `mkImaxC_kernel`). This closes a silent modelling step in LevelGeq.lean.
- **Hash: no claim about its value.** Only the fact that it is a function of the level is used. That is true by construction (`ne_of_hash_ne` is one line). The hash value matches the compiled code on 3000 levels.
- **is_lt is a strict total order: proved; trust impact none.** It holds with and without the hash, and for lists. The header comment calls it "monotonic". That is not proved and not needed. The kernel never calls `is_lt` at the pin, so this removes no assumption from the trusted path.

Not mirrored: `levels_has_param` and `levels_has_mvar` (an any-loop over a list), `for_each` and `occurs`, `to_explicit`, `lparams_to_levels`.

## Checks run

`lake build Formalization Blueprint` (ok), `node scripts/check.mjs --check` (144 receipts, 24 nodes, 13 bugs; ok), `scripts/gold.sh` at HEAD (gold accepted with `--paranoid` in 21 s, both negative controls rejected), `lake env lean tests/KernelExposure.lean` (exposed 0), `lake env lean tests/LevelDataDiff.lean` (0 and 0). `node scripts/receipt.mjs reports/leveldata/receipts-pending.json` lands all 21 cleanly. I ran it and restored `trusted-base/receipts.js`. The receipts are staged because `check.mjs` rejects uncited receipts. If K200 onward is taken, renumber them in the JSON; offsets and hashes do not depend on the ids. `trusted-base/coverage.json` is not regenerated. After the node lands, `scripts/coverage.py` should mark `lean_level_mk_data`, `operator==`, both `is_lt`, `is_one`, `level::hash`, `get_depth`, `has_param` and `has_mvar` (level.cpp) as proved.

## Draft node text (not applied)

New child of TB-K-PROP:

```js
{
  id: "TB-K-LEVELDATA", parent: "TB-K-PROP", status: "proved",
  title: "Cached level data is exact and level equality is structural",
  claim: "The has_param and has_mvar flags cached in every level are true iff a parameter (metavariable) occurs, the cached depth is the structural depth, operator== on levels is structural equality despite its kind, hash, pointer and depth shortcuts, and is_lt is a strict total order.",
  residual: "Proved for a Lean mirror (Formalization/Kernel/LevelData.lean) of lean_level_mk_data, the Level.Data accessors and the computed field data of Level.lean, operator==, is_lt and its list version, with mixHash, name hashes and pointer equality as parameters. The C++ does not compute these fields: it reads them through functions exported from Lean, and builds levels only through the Lean constructors. The packing is lossless and fits in 64 bits; the truncation of the hash to 32 bits is what keeps it out of the flags. The flags are exact for every level, so LevelInst's has_param oracle holds for the real flag (hpK_sound, eval_instantiate_data). The depth is exact below 16777215, and construction panics exactly above it. mk_max and mk_imax read the cached depth and operator==, and equal the mkMax2 and mkImax mirrors (mkMaxC_kernel, mkImaxC_kernel). operator== is structural equality for every hash and depth function and every sound pointer test, so every == on levels in the level mirrors is the C++ operator== (eqK_ofLevel). is_lt is a strict total order with and without the hash, but no function in src/kernel calls it at the pin. Assumed: name equality and order are exact (names are Nat), is_eqp is sound, and the cached word belongs to the level it sits in (objects are immutable; the field is written only by the constructor). Faithfulness is tested, not proved: tests/LevelDataDiff.lean (in CI) compares the whole data word and the four exported accessors with the mirror on 3000 random levels, and lean_level_eq (Level.beq) with structural equality on 3002 pairs, including two same-kind, same-hash, same-depth pairs that reach the structural comparison: 0 disagreements. An untruncated hash would be caught 2714 times, depth read as the offset 1794 times, equality by hash alone twice. is_lt and the depth panic are not reachable from a test. The proofs avoid omega (tests/KernelExposure.lean). Report: reports/2026-10-03-level-data.md.",
  receipts: ["K200", "K201", "K202", "K203", "K204", "K205", "K206", "K207", "K208", "K209", "K210", "K211", "K212", "K213", "K214", "K215", "K216", "K217", "K218", "K219", "K220", "K146", "K092", "K141"],
  lean: ["Formalization.Kernel.LevelData.dHash_mkData", "Formalization.Kernel.LevelData.dHasMVar_mkData", "Formalization.Kernel.LevelData.dHasParam_mkData", "Formalization.Kernel.LevelData.dDepth_mkData", "Formalization.Kernel.LevelData.mkData_lt", "Formalization.Kernel.LevelData.hasParam_data", "Formalization.Kernel.LevelData.hasMVar_data", "Formalization.Kernel.LevelData.occParam_iff", "Formalization.Kernel.LevelData.depth_data", "Formalization.Kernel.LevelData.panics_iff", "Formalization.Kernel.LevelData.ne_of_hash_ne", "Formalization.Kernel.LevelData.ne_of_depth_ne", "Formalization.Kernel.LevelData.levelEq_iff", "Formalization.Kernel.LevelData.hpK_eq", "Formalization.Kernel.LevelData.hpK_sound", "Formalization.Kernel.LevelData.eval_instantiate_data", "Formalization.Kernel.LevelData.eqK_iff", "Formalization.Kernel.LevelData.eqK_ofLevel", "Formalization.Kernel.LevelData.mkMaxC_kernel", "Formalization.Kernel.LevelData.mkImaxC_kernel", "Formalization.Kernel.LevelData.isLt_irrefl", "Formalization.Kernel.LevelData.isLt_trans", "Formalization.Kernel.LevelData.isLt_total", "Formalization.Kernel.LevelData.isLtList_irrefl", "Formalization.Kernel.LevelData.isLtList_trans", "Formalization.Kernel.LevelData.isLtList_total", "Formalization.Kernel.LevelData.isLtK_strictTotal"],
},
```

Parent and sibling edits:
- TB-K-LEVELNORM: replace "Level equality is structural, as the C++ operator== is." with "Level equality is structural: the C++ operator== is proved to be structural equality (TB-K-LEVELDATA)."
- TB-K-LEVELINST: replace "The has_param flag and pointer equality are oracles constrained only by soundness, so the lemma covers every pointer behaviour;" with "The has_param flag and pointer equality are oracles constrained only by soundness, so the lemma covers every pointer behaviour; the real flag is proved exact, which discharges the flag oracle (TB-K-LEVELDATA, eval_instantiate_data);"
- TB-K-LEVELGEQ: after "Modelling:", add "mk_max reads the cached depth where the mirror reads the offset; the two agree on explicit levels (TB-K-LEVELDATA, mkMaxC_kernel);"
