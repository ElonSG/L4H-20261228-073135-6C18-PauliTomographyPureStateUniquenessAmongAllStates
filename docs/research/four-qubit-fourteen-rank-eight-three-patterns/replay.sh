#!/bin/sh
set -eu
LC_ALL=C
LC_CTYPE=C
LANG=C
export LC_ALL LC_CTYPE LANG

if [ "$#" -ne 8 ]; then
  printf '%s\n' 'usage: sh replay.sh PINNED_LAKE_ENV REPLAYED_THIRTEEN REPLAYED_FOURTEEN REPLAYED_AXIS_ZERO REPLAYED_STANDARD_CUBE REPLAYED_INDEPENDENT_FLIPS REPLAYED_FOUR_PATTERNS FRESH_DIR' >&2
  exit 2
fi

bundle=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
lake_env=$(CDPATH= cd -- "$1" && pwd -P)
thirteen=$(CDPATH= cd -- "$2" && pwd -P)
fourteen=$(CDPATH= cd -- "$3" && pwd -P)
axis_zero=$(CDPATH= cd -- "$4" && pwd -P)
standard_cube=$(CDPATH= cd -- "$5" && pwd -P)
basis=$(CDPATH= cd -- "$6" && pwd -P)
four_patterns=$(CDPATH= cd -- "$7" && pwd -P)

[ -f "$thirteen/RankEightSingleActive.olean" ]
[ -f "$fourteen/FourteenFrozenBoundary.olean" ]
[ -f "$axis_zero/FourteenWalshSignCoverage.olean" ]
[ -f "$standard_cube/FourteenStandardCoordinateCube.olean" ]
[ -f "$basis/FourteenIndependentFlipCube.olean" ]
[ -f "$four_patterns/FourteenRankEightFourPatterns.olean" ]
(cd "$bundle" && shasum -a 256 -c sources.sha256)
(cd "$lake_env" && shasum -a 256 -c "$bundle/environment.sha256")

mkdir -- "$8"
work=$(CDPATH= cd -- "$8" && pwd -P)
cp "$bundle"/lean/*.lean "$work/"

cd "$lake_env"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1:$2:$3:$4:$5:$6:$7${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r module; do
    lean --root="$1" --trust=0 -j1 -DwarningAsError=true \
      -o "$module.olean" "$module.lean" > "$module.compile.log" 2>&1 || {
      rc=$?
      cat "$module.compile.log" >&2
      exit "$rc"
    }
    leanchecker -v "$module" > "$module.replay.log" 2>&1 || {
      rc=$?
      cat "$module.replay.log" >&2
      exit "$rc"
    }
    printf "Verified %s\n" "$module"
  done < "$8"
' sh "$work" "$four_patterns" "$basis" "$axis_zero" "$fourteen" "$thirteen" \
  "$standard_cube" "$bundle/modules.txt"
