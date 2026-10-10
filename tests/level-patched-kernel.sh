#!/bin/bash
# Role: runs the level-equivalence kernel probes against a given lean binary (a from-source build with the patch; not in CI).
# Run the level-equivalence kernel probes against a given `lean` binary.
# Usage: tests/level-patched-kernel.sh <path/to/lean> [test.lean ...]
# Default: tests/LevelEquivGap.lean, reports/gap/GeqKernel.lean and tests/LevelPatchedKernel.lean,
# then, if a `leanchecker` sits next to the binary, the one-declaration gap export
# reports/gap/gap.ndjson through it.
# The binary loads its own core library from <bin>/../lib/lean; this repository's oleans must be
# built with the pinned toolchain first (`lake build Formalization`), at the same commit
# the binary was built from (470d5ce), since .olean files are not portable across versions.
# Report: reports/2026-10-03-patch-compiled.md.
set -uo pipefail
lean="$1"; shift
repo="$(cd "$(dirname "$0")/.." && pwd)"
tests=("$@")
if [ ${#tests[@]} -eq 0 ]; then
  tests=(tests/LevelEquivGap.lean reports/gap/GeqKernel.lean tests/LevelPatchedKernel.lean)
  run_export=1
else
  run_export=0
fi
cd "$repo" || exit 1
"$lean" --version
rc=0
for t in "${tests[@]}"; do
  echo "== $t"
  LEAN_PATH="$repo/.lake/build/lib/lean" "$lean" "$t" || rc=1
done
checker="$(dirname "$lean")/leanchecker"
if [ "$run_export" = 1 ] && [ -x "$checker" ]; then
  echo "== leanchecker --from-export reports/gap/gap.ndjson"
  "$checker" --from-export reports/gap/gap.ndjson 2>&1 | tail -3
  echo "leanchecker exit ${PIPESTATUS[0]}"
fi
exit $rc
