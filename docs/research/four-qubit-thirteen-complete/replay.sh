#!/bin/sh
set -eu
LC_ALL=C
LC_CTYPE=C
LANG=C
export LC_ALL LC_CTYPE LANG
if [ "$#" -ne 2 ]; then
  printf '%s\n' 'usage: sh replay.sh PINNED_LAKE_ENV FRESH_WORK_DIR' >&2
  exit 2
fi
bundle_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$bundle_dir/../../.." && pwd -P)
lake_env=$(CDPATH= cd -- "$1" && pwd -P)
cmp "$checkout/lean/environment/lake-manifest.json" "$lake_env/lake-manifest.json"
[ "$(cat "$lake_env/lean-toolchain")" = 'leanprover/lean4:v4.35.0' ]
[ "$(git -C "$lake_env/.lake/packages/mathlib" rev-parse HEAD)" = '56a005855ea17e0b0958f73ec801ae140b0a1679' ]
(cd "$checkout" && shasum -a 256 -c "$bundle_dir/sources.sha256")
mkdir -- "$2"
work_dir=$(CDPATH= cd -- "$2" && pwd -P)
tab=$(printf '\t')
while IFS="$tab" read -r module source; do
  cp "$checkout/$source" "$work_dir/$module.lean"
done < "$bundle_dir/modules.tsv"
cd "$lake_env"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  tab=$(printf "\t")
  while IFS="$tab" read -r module _source; do
    lean --root="$1" --trust=0 -j1 -DwarningAsError=true \
      -o "$module.olean" "$module.lean" > "$module.compile.log" 2>&1 || {
      compile_exit=$?
      cat "$module.compile.log" >&2
      exit "$compile_exit"
    }
    leanchecker -v "$module" > "$module.replay.log" 2>&1 || {
      replay_exit=$?
      cat "$module.replay.log" >&2
      exit "$replay_exit"
    }
    printf "Verified %s\n" "$module"
  done < "$2"
' sh "$work_dir" "$bundle_dir/modules.tsv"
