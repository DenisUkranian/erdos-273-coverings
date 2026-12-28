#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lean=${LEAN:-lean}
# Original source registry dependencies must already be compiled.
export LEAN_PATH="$here/lean:$here/pilot5381:$here/../masks/lean${BASE_LEAN_PATH:+:$BASE_LEAN_PATH}${LEAN_PATH:+:$LEAN_PATH}"
for module in SignedGroupedTree SignedGroupedCheck SignedGroupedPaths SignedGroupedCompact SignedCompressedState SignedCompressedLiteralState SignedGroupedSplit SignedGroupedCachedForce SignedGroupedLiteralSplit SignedMemoVector SignedMemoState SignedMemoLiteralState SignedGroupedMemoSplit; do
  "$lean" -o "$here/lean/$module.olean" "$here/lean/$module.lean"
done
for module in SignedTreeStatic5381 SignedGroupedCompressed5381; do
  "$lean" -o "$here/pilot5381/$module.olean" "$here/pilot5381/$module.lean"
done
