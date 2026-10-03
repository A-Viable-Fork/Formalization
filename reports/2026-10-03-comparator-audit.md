# Comparator audit

Date: 2026-10-03. Node: TB-COMPARATOR (status assumed). Script: `tests/negative/comparator-attacks.sh`. Pending receipts: `reports/comparator/receipts-pending.json` (K103 to K124), over eight sources landed under `trusted-base/sources/lean4-470d5ce-*`.

## What comparator is here

At this toolchain comparator is not a separate tool. `lake comparator` and `lake check` are built into Lake (`src/lake/Lake/CLI/Check.lean`, `src/lake/Lake/Check/{Compare,Axioms,Util}.lean`). The export reader is `src/LeanExport/Parse.lean`. The default kernel replay is `leanchecker --from-export` (`src/LeanChecker.lean` over `src/Lean/Replay.lean`). The pin is leanprover/lean4 tag v4.35.0-rc3, commit 470d5ce1400764999581fd26d5d72b00d990b0f4. All nine files were fetched from that commit and are byte-identical to the copies shipped in the installed toolchain. The sha256 of each original is in its `meta.json`. CI gets comparator by installing this toolchain, and bubblewrap from apt.

The tool ran here: bubblewrap 0.9.0 with unprivileged user namespaces. The first five controls in `tests/negative/run.sh` passed. The other two were cut off when the worktree was removed, and they also pass in Part A below.

## How it decides

Receipt ids refer to the pending set.

1. **Sandbox (K103 to K106).** bwrap binds `/` read-only and puts a tmpfs over `/home`, `/root`, `/run/user` and `/tmp`. It clears the environment, unshares every namespace, dies with its parent and starts a new session. Build, export and kernels also mask `/run` and `/var`, and only `.lake` is writable. Dependency resolution (`lake env`, which evaluates the project configuration) is the one step with a network, and it does not mask `/run` or `/var`.
2. **Export (K107).** The challenge and the solution are both built and exported inside the sandbox, from the same project directory. Only the NDJSON export leaves the sandbox. Lake never loads an `.olean` from the project.
3. **Read (K115, K116, K117).** One parser, `LeanExport.parseStream`, reads both exports for the match and also feeds `leanchecker`. On the default path the matcher and the kernel therefore see the same terms. A name declared twice is rejected. Metadata contents are dropped, which the kernel ignores anyway.
4. **Statement match (K111 to K114).** Each theorem target must be a theorem in both exports, with structurally equal name, universe parameter names and type. Equality is `Expr ==`: alpha-equivalence, ignoring binder annotations. Every constant the challenge statement mentions is queued, and every queued constant must be equal in full, values and reducibility hints included. Its own constants are then queued, so the whole transitive closure must match. The kernel's primitive constants (`Nat.add` to `Nat.shiftRight`, `String.ofList`, `Char.ofNat`, `Nat`, `String`, `Char`, `List` and others) are queued unconditionally. This ties the kernel's GMP and literal extensions to the challenge's definitions. Definition holes are the one exception: only their signature and safety must match.
5. **Axioms (K108, K118, K119, K110).** Starting from the theorem targets, the closure through types and values (opaque values included) is walked. Any axiom found outside `permitted_axioms` rejects. External checkers are told not to police axioms; comparator does it itself.
6. **Replay (K109, K120, K121).** `leanchecker` always runs, last. With `--paranoid`, five more checkers run first, and any single rejection fails the verdict. Replay sends every safe constant in the export to the kernel. It skips unsafe and partial constants, so nothing safe can depend on them. Exported constructors and recursors must equal the ones the kernel generates.

## Attacks

Verdicts are from the default checker set (`lake comparator`).

| Case | Attack | Expected | Observed |
|---|---|---|---|
| A1 | solution redefines `f`, which the false statement `f 1 = 5` mentions | reject | rejected: const mismatch `f` |
| A2 | same theorem with its universe parameter renamed `u` to `v` (alpha-equivalent) | reject (conservative) | rejected: statement mismatch |
| A2b | same theorem specialised from `Sort u` to `Type` | reject | rejected: statement mismatch |
| A3 | auxiliary `g`, two steps below the statement, changed | reject | rejected: const mismatch `f` (`f`'s height hint changes with `g`), and `g` would fail next |
| A4 | `macro_rules` rebinds `+` to `*`, so the same text proves `a * 1 = 1 * a` | reject | rejected: statement mismatch |
| A5 | axiom `False` in a separate imported module, used by a lemma | reject | rejected: illegal axiom `Helper.cheat` |
| A6 | higher-priority instance makes `Op.op` elaborate to a constant function | reject | rejected: statement mismatch |
| A6b | instance with the challenge's name and a different body | reject | rejected: const mismatch `instOpNat` |
| A7 | `implemented_by` on `f` plus `native_decide` proves the false `f 2 = 0` | reject | rejected: illegal axiom (the native-computation axiom) |
| A7c | `implemented_by` on `f`, true statement proved by `rfl` | accept | accepted (correct: attributes are not exported; the kernel reduces the real body) |
| A8 | `private def p` copied verbatim (mangles to `_private.Solution.0.p`) | reject (conservative) | rejected: statement mismatch |
| A8b | metaprogram forges `_private.Challenge.0.p` with a different body | reject | rejected: const mismatch `_private.Challenge.0.p` |
| A8c | metaprogram forges `_private.Challenge.0.p` with the challenge's exact body | accept | accepted (correct: matching is by full name and full declaration) |
| **B1** | `Challenge.lean` and `comparator.json` byte-identical to the trusted ones; the solver's `lakefile.toml` sets `srcDir = "alt"` for the `Challenge` library, and `alt/Challenge.lean` states `a + b = a + b` | reject, if the challenge file is trusted | **accepted** |
| B1M | B1's project again, with the challenge passed as `--challenge-from-export` of an export the judge built from a clean project | reject | rejected: statement mismatch |
| **B2** | `lakefile.toml`, `Challenge.lean` and `comparator.json` all byte-identical to the trusted ones; the shipped `.lake` holds a `Challenge.olean` built from `a + b = a + b`, with the trusted source's trace and the weak outputs | reject | **accepted**; Lake reports "Replayed Challenge" |
| B3 | probes from the lakefile (resolution) and from the solution (build) | build sees neither `/run` nor `/var` | resolution: `/var/tmp` canary and `/run` contents visible; build: neither visible; `/etc/passwd` visible to both |

Runs: A1 to B2 were run twice in full with the default checkers, with identical verdicts. B1, B1M and B2 were run a third time with `--paranoid`, with identical verdicts. In that run B2's solution was accepted by all six kernels: Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default. B3 was run twice. A3's first run hit only a too-narrow message pattern: the rejection fired on `f`, not `g`. The pattern now accepts either.

### Accepted attacks (headline)

B1 and B2 are one finding, reproduced three times (twice with the default checkers, once with `--paranoid`). **comparator matches the solution against whatever the project builds as `challenge_module`, and the project is the input it calls untrusted.** The help text says the project is untrusted input (K122), says the challenge is distributed inside the project for the solver to run (K123), and the code builds the challenge from that project (K107). So whoever controls `lakefile.toml` or `lakefile.lean` (B1) or ships the `.lake` directory (B2) chooses the statement the solution is compared with. They do not need to touch the challenge file or the config. A judge who checks that `Challenge.lean` and `comparator.json` match the trusted bytes is still fooled. In B2, even a byte-identical lakefile is not enough unless `.lake` is deleted first.

What it is not: no kernel is fooled, and the proved statement is still checked. The solution proves `a + b = a + b`, and that is exactly what was certified. The failure is in which statement gets called "the challenge". It is the gap that manual residual 5 ("misleading presentation of the theorem statement in the trusted challenge file") and the "trusted challenge file" in K039 leave open: the trusted file is not what gets built.

Mitigation that holds (B1M): build the challenge export in a checkout the solver never touched and pass it with `--challenge-from-export` (K124). Then nothing the solver controls reaches the challenge side. The weaker mitigation is to delete `.lake` and pin the lakefile's bytes. It covers B1 and B2 as tested, but leaves every other configuration-driven route open.

### Other findings

- **F2: resolution exposes `/run` and `/var`, and has the network (B3; K105, K106).** Build, export and kernels mask `/run` and `/var` as forbidden paths. Dependency resolution evaluates the untrusted lakefile, with the network on and neither path masked. Every step can read the rest of the host outside the home directories and `/tmp`, by design (K103). Not tested: whether a host Unix socket under `/run` or `/var/run` (a Docker socket, say) can be connected to through the read-only bind. This is a sandbox weakness, not a verdict weakness. It matters for the host, not for TB-ROOT.
- **F3: false negatives, which are conservative.** Universe parameter names must be identical (A2). Private names in a statement can only be matched by forging the mangled name (A8, A8c). Reducibility hints are part of the match, so a changed auxiliary definition can be reported at its parent (A3).
- **F4: definition holes (static, untested).** A hole's body is unconstrained by design (K114). Replay skips unsafe and partial constants (K120). So in a configuration with only definition holes, a hole whose challenge safety is `unsafe` or `partial` reaches no kernel. No statement can mention such a hole: a safe theorem cannot depend on a skipped constant. This repository has no such configuration.
- **F5: this repository does not run comparator on its own theorems.** CI runs comparator only in the negative controls. TB-PIPELINE's claim, "comparator against a trusted challenge file", is therefore not what CI does today: the library goes through `lake check --paranoid` (the same sandbox, export, replay and axiom code, but no statement match). Also, `tests/negative/run.sh` builds each throwaway package outside the sandbox first. That is harmless for its fixed inputs, but it should not be copied into a judging workflow.
- **No parser differential on the default path (K115, K117).** The matcher and `leanchecker` share one parser, so a crafted export cannot show the matcher one term and the default kernel another. Under `--paranoid` the other checkers parse independently, but they can only add rejections.

## Graduated verdicts

| Part of the TB-COMPARATOR claim | Verdict |
|---|---|
| statement match (names, universe params, types, transitive definitional closure, instances, notation) | holds as read; 11 attacks rejected and 2 controls accepted for stated reasons |
| axiom closure, including axioms in imported modules and native computation | holds as read and tested (A5, A7) |
| export and replay plumbing | holds as read: one parser for matcher and default kernel, full replay of safe constants, generated constructors and recursors compared |
| sandbox: confinement of build and export | holds as read and probed (B3, build side) |
| sandbox: confinement of dependency resolution | weaker than documented: networked, with `/run` and `/var` readable (F2) |
| "the challenge is the trusted challenge" when built from the project | **fails**: B1 and B2 accepted |
| the same, with `--challenge-from-export` from a clean checkout | holds (B1M) |

## Proposed status and node text

Proposed status: **receipted**, with the claim narrowed to the configuration that holds. Not redundant, because there is one matcher and one axiom walker and no independent second implementation. Not proved. If the claim is kept as written, building the challenge from the project, the status should be **open**, because B1 and B2 refute it.

Draft replacement:

- **claim:** "Given a challenge export built from a trusted checkout (`--challenge-from-export`), lake comparator accepts only a solution whose named theorems state the challenge's statements over the challenge's full transitive definitional closure, use only permitted axioms, and are accepted by every checker run; its sandbox confines the solution's build and export."
- **residual:** "Read at 470d5ce (comparator is built into Lake at this toolchain) and attacked in tests/negative/comparator-attacks.sh. The statement match is structural over the whole closure of the challenge statement, values and hints included, with the kernel's primitives bound to the challenge's; the axiom walk covers values and imports; leanchecker shares the matcher's parser and replays every safe constant. Eleven attacks were rejected (redefinition, auxiliary change, universe rename and specialisation, notation, instance priority and body, axiom in a dependency, implemented_by with native_decide, private names copied and forged). Accepted: when the challenge is built from the project, as `lake comparator` does by default, the project's lakefile (srcDir) or its shipped .lake (forged trace) chooses the statement, even with Challenge.lean, the lakefile and comparator.json byte-identical to the trusted ones; only a challenge export built outside the solver's project closes this. Dependency resolution runs the untrusted lakefile with network access and leaves /run and /var readable, which the build step masks. Universe parameter names must match exactly and private names only match when forged; both fail conservatively. This repository's CI runs comparator only in the negative controls, not on its own theorems."
- **receipts:** K040, K041, K010, and K103 to K124.

## For the coordinator

- `node scripts/receipt.mjs reports/comparator/receipts-pending.json` appends K103 to K124. They are staged rather than appended because `scripts/check.mjs --check` rejects receipts that no node cites, and this worker does not edit `nodes.js`. If a parallel worker has taken those ids, renumber them in the JSON first; the offsets and hashes do not depend on the ids.
- TB-PIPELINE's claim mentions comparator against a trusted challenge file, which CI does not do (F5).
- TB-OLEAN's residual says "comparator exports outside the sandbox". The code exports inside the sandbox and validates outside it (K107; K039 says the same).
