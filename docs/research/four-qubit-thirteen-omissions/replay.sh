#!/bin/sh
set -eu
LC_ALL=C
LC_CTYPE=C
LANG=C
export LC_ALL LC_CTYPE LANG

if [ "$#" -ne 3 ]; then
  printf 'usage: sh replay.sh PUBLIC_GIT_REPO PINNED_LAKE_ENV FRESH_WORK_DIR\n' >&2
  exit 2
fi

bundle_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
public_repo=$(CDPATH= cd -- "$1" && pwd)
lake_env=$(CDPATH= cd -- "$2" && pwd)
mkdir -- "$3"
work_dir=$(CDPATH= cd -- "$3" && pwd)
public_revision=839501dacabce374a35ff38cbb105d9f4d005a8a
public_sources=docs/research/four-qubit-omission-bound

[ "$(git -C "$public_repo" rev-parse "$public_revision^{commit}")" = "$public_revision" ]
[ "$(cat "$lake_env/lean-toolchain")" = 'leanprover/lean4:v4.35.0' ]
[ "$(git -C "$lake_env/.lake/packages/mathlib" rev-parse HEAD)" = '56a005855ea17e0b0958f73ec801ae140b0a1679' ]
git -C "$public_repo" archive --output="$work_dir/base.tar" "$public_revision" "$public_sources"
tar -xf "$work_dir/base.tar" -C "$work_dir"
base_dir="$work_dir/$public_sources"
(cd "$base_dir" && LC_ALL=C LC_CTYPE=C LANG=C shasum -a 256 Target.lean) > "$work_dir/target.sha256"
printf '%s  Target.lean\n' '245975ee620dda70addacaaeef59ac0610d5a82723080afdac0c735dadbca2ec' | cmp "$work_dir/target.sha256" -
(cd "$bundle_dir" && LC_ALL=C LC_CTYPE=C LANG=C shasum -a 256 -c sources.sha256)

proof_dir="$work_dir/lean"
mkdir "$proof_dir"
for source in "$base_dir"/*.lean; do cp "$source" "$proof_dir/"; done
for source in "$bundle_dir"/lean/*.lean; do cp "$source" "$proof_dir/"; done

cd "$lake_env"
lake env sh -ec '
  proof_dir=$1
  work_dir=$2
  bundle_dir=$3
  cd "$proof_dir"
  export LEAN_PATH="$proof_dir${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r module; do
    printf "%s\n" "$module"
    if [ "$module" = FourQubitThirteenOmissionBoundary ]; then
      set -- -DmaxRecDepth=1024
    else
      set --
    fi
    lean --root="$proof_dir" --trust=0 -j1 -DwarningAsError=true "$@" \
      -o "$proof_dir/$module.olean" "$proof_dir/$module.lean" > "$work_dir/$module.compile.log" 2>&1
    leanchecker -v "$module" > "$work_dir/$module.replay.log" 2>&1
  done < "$bundle_dir/modules.txt"
' sh "$proof_dir" "$work_dir" "$bundle_dir"
