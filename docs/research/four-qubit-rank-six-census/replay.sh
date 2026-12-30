#!/bin/sh
set -eu
LC_ALL=C
LC_CTYPE=C
LANG=C
export LC_ALL LC_CTYPE LANG
if [ "$#" -ne 7 ]; then
  printf '%s\n' 'usage: sh replay.sh PINNED_LAKE_ENV REPLAYED_BOUNDARY CHECKED_SUPPLEMENT CHECKED_MATCHING CHECKED_RANK_EIGHT CHECKED_RANK_FOUR FRESH_WORK_DIR' >&2
  exit 2
fi
bundle_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
lake_env=$(CDPATH= cd -- "$1" && pwd)
base_dir=$(CDPATH= cd -- "$2" && pwd)
supplement_dir=$(CDPATH= cd -- "$3" && pwd)
matching_dir=$(CDPATH= cd -- "$4" && pwd)
rank_eight_dir=$(CDPATH= cd -- "$5" && pwd)
rank_four_dir=$(CDPATH= cd -- "$6" && pwd)
[ "$(cat "$lake_env/lean-toolchain")" = 'leanprover/lean4:v4.35.0' ]
[ "$(git -C "$lake_env/.lake/packages/mathlib" rev-parse HEAD)" = '56a005855ea17e0b0958f73ec801ae140b0a1679' ]
if [ -d "$base_dir/lean" ]; then base_dir="$base_dir/lean"; fi
[ -f "$base_dir/FourQubitThirteenOmissionBoundary.olean" ]
[ -f "$supplement_dir/RetainedCentreThirteen.olean" ]
[ -f "$matching_dir/RankSixThreePairs.olean" ]
[ -f "$rank_eight_dir/RankEightBoundary.olean" ]
[ -f "$rank_four_dir/ThirteenOmissionRankSixOnly.olean" ]
printf '%s  %s\n' '245975ee620dda70addacaaeef59ac0610d5a82723080afdac0c735dadbca2ec' "$base_dir/Target.lean" |
  shasum -a 256 -c -
(cd "$bundle_dir" && shasum -a 256 -c sources.sha256)
mkdir -- "$7"
work_dir=$(CDPATH= cd -- "$7" && pwd)
cp "$bundle_dir"/lean/*.lean "$work_dir/"
cd "$lake_env"
lake env sh -ec '
  cd "$1"
  modules=$2
  export LEAN_PATH="$1:$3:$4:$5:$6:$7${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r module; do
    lean --root="$1" --trust=0 -j1 -DwarningAsError=true \
      -o "$module.olean" "$module.lean" > "$module.compile.log" 2>&1
    leanchecker -v "$module" > "$module.replay.log" 2>&1
    printf "%s\n" "$module"
  done < "$modules"
' sh "$work_dir" "$bundle_dir/modules.txt" "$rank_four_dir" "$rank_eight_dir" "$matching_dir" "$supplement_dir" "$base_dir"
