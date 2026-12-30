#!/bin/sh
set -eu
LC_ALL=C
export LC_ALL
if [ "$#" -ne 4 ]; then
  printf 'usage: sh replay.sh PINNED_LAKE_ENV REPLAYED_BOUNDARY CHECKED_SUPPLEMENT FRESH_WORK_DIR\n' >&2
  exit 2
fi
bundle_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
lake_env=$(CDPATH= cd -- "$1" && pwd)
base_dir=$(CDPATH= cd -- "$2" && pwd)
supplement_dir=$(CDPATH= cd -- "$3" && pwd)
[ "$(cat "$lake_env/lean-toolchain")" = 'leanprover/lean4:v4.35.0' ]
[ "$(git -C "$lake_env/.lake/packages/mathlib" rev-parse HEAD)" = '56a005855ea17e0b0958f73ec801ae140b0a1679' ]
if [ -d "$base_dir/lean" ]; then base_dir="$base_dir/lean"; fi
[ -f "$base_dir/FourQubitThirteenOmissionBoundary.olean" ]
[ -f "$supplement_dir/RetainedCentreThirteen.olean" ]
[ -f "$supplement_dir/ThirteenOmissionRank.olean" ]
printf '%s  %s\n' '245975ee620dda70addacaaeef59ac0610d5a82723080afdac0c735dadbca2ec' "$base_dir/Target.lean" |
  shasum -a 256 -c -
(cd "$bundle_dir" && shasum -a 256 -c sources.sha256)
mkdir -- "$4"
work_dir=$(CDPATH= cd -- "$4" && pwd)
cp "$bundle_dir"/lean/*.lean "$work_dir/"
cd "$lake_env"
lake env sh -ec '
  cd "$1"
  work_dir=$1
  base_dir=$2
  supplement_dir=$3
  modules=$4
  export LEAN_PATH="$work_dir:$supplement_dir:$base_dir${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r module; do
    printf "%s\n" "$module"
    lean --root="$work_dir" --trust=0 -j1 -DwarningAsError=true \
      -o "$module.olean" "$module.lean" > "$module.compile.log" 2>&1
    leanchecker -v "$module" > "$module.replay.log" 2>&1
  done < "$modules"
' sh "$work_dir" "$base_dir" "$supplement_dir" "$bundle_dir/modules.txt"
