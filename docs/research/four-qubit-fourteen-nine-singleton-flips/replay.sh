#!/bin/sh
set -eu
LC_ALL=C
LC_CTYPE=C
LANG=C
export LC_ALL LC_CTYPE LANG

if [ "$#" -ne 8 ]; then
  printf '%s\n' 'usage: sh replay.sh LAKE_ENV THIRTEEN FOURTEEN AXIS_ZERO STANDARD_CUBE INDEPENDENT_FLIPS FOUR_PATTERNS FRESH_DIR' >&2
  exit 2
fi

bundle=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
lake_env=$(CDPATH= cd -- "$1" && pwd -P)
thirteen=$(CDPATH= cd -- "$2" && pwd -P)
fourteen=$(CDPATH= cd -- "$3" && pwd -P)
axis_zero=$(CDPATH= cd -- "$4" && pwd -P)
standard=$(CDPATH= cd -- "$5" && pwd -P)
independent=$(CDPATH= cd -- "$6" && pwd -P)
four_patterns=$(CDPATH= cd -- "$7" && pwd -P)
[ -f "$thirteen/RankEightPauliEntries.olean" ]
[ -f "$fourteen/FourteenFrozenBoundary.olean" ]
[ -f "$axis_zero/CubeCommonOddExclusion.olean" ]
[ -f "$standard/FourteenStandardCoordinateCube.olean" ]
[ -f "$independent/FourteenIndependentFlipCube.olean" ]
[ -f "$four_patterns/FourteenRankEightCommutingClass.olean" ]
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
    printf "%s\t0\t0\n" "$module"
  done < "$8"
' sh "$work" "$four_patterns" "$independent" "$standard" "$axis_zero" "$fourteen" "$thirteen" "$bundle/modules.txt"
