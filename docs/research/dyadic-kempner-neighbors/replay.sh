#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    printf '%s\n' 'Usage: sh replay.sh /path/to/pinned/topic-checkout' >&2
    exit 2
fi

export LC_ALL=C LANG=C
source_dir=$(cd "$(dirname "$0")" && pwd)
topic=$(cd "$1" && pwd)
target="$topic/lean/targets/proposition/Target.lean"
environment="$topic/lean/environment"
expected=94e64f590ed7f0019a7265dab3f378670a8182c17593bb7fb9b6147caf2c04ec

if command -v sha256sum >/dev/null 2>&1; then
    actual=$(sha256sum "$target")
else
    actual=$(shasum -a 256 "$target")
fi
if [ "${actual%% *}" != "$expected" ]; then
    printf '%s\n' 'The target SHA-256 differs from the admitted target.' >&2
    exit 1
fi

proof_tmp=$(mktemp -d "${TMPDIR:-/tmp}/lean4human-4330.XXXXXXXX")
trap 'rm -rf "$proof_tmp"' EXIT
cp "$target" "$proof_tmp/Target.lean"
cp "$source_dir/DyadicKempner.lean" "$proof_tmp/"
elan run "$(cat "$environment/lean-toolchain")" lake -d "$environment" env sh -ec '
    cd "$1"
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    set -- Target DyadicKempner
    for module in "$@"; do
        lean --trust=0 -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
    done
    leanchecker -v "$@"
' sh "$proof_tmp"
