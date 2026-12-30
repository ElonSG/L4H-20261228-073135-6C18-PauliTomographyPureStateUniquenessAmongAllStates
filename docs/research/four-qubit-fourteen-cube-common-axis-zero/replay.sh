#!/bin/sh
set -eu
LC_ALL=C
LC_CTYPE=C
LANG=C
export LC_ALL LC_CTYPE LANG
if [ "$#" -ne 4 ]; then
  printf '%s\n' 'usage: sh replay.sh PINNED_LAKE_ENV REPLAYED_THIRTEEN REPLAYED_FOURTEEN FRESH_CUBE_DIR' >&2
  exit 2
fi
bundle=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
checkout=$(CDPATH= cd -- "$bundle/../../.." && pwd -P)
lake_env=$(CDPATH= cd -- "$1" && pwd -P)
thirteen=$(CDPATH= cd -- "$2" && pwd -P)
fourteen=$(CDPATH= cd -- "$3" && pwd -P)
cmp "$checkout/lean/environment/lake-manifest.json" "$lake_env/lake-manifest.json"
[ "$(cat "$lake_env/lean-toolchain")" = 'leanprover/lean4:v4.35.0' ]
[ -f "$thirteen/RankSixOrbitCheckedCoverage.olean" ]
[ -f "$fourteen/FourteenFrozenBoundary.olean" ]
(cd "$bundle" && shasum -a 256 -c sources.sha256)
mkdir -- "$4"
work=$(CDPATH= cd -- "$4" && pwd -P)
cp "$bundle"/lean/*.lean "$work/"
cd "$lake_env"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$1:$2:$3${LEAN_PATH:+:$LEAN_PATH}"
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
  done < "$4"
' sh "$work" "$fourteen" "$thirteen" "$bundle/modules.txt"
