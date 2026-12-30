#!/bin/sh
set -eu
input=$1
output=$2
mkdir -p "$output"
awk -v output="$output" '
function hex_number(s,   i, j, n) {
  for (i=1; i<=length(s); i++) {
    j=index("0123456789abcdef", substr(s,i,1))
    if (j == 0) exit 2
    n=16*n+j-1
  }
  return n
}
function open_module(id,   path) {
  path=sprintf("%s/RankSixFallbackChunk%02d.lean",output,id)
  print "import RankSixFallbackCertificate\n\nnamespace PauliTomography\n" > path
  print "set_option maxRecDepth 6000\nset_option maxHeartbeats 0\n" >> path
  printf "def fallbackRows%02d : List RankSixFallbackRow := [\n",id >> path
  return path
}
function close_module(id, path) {
  printf "\n]\n\ntheorem fallbackRows%02d_checked : fallbackRows%02d.all RankSixFallbackRow.checked = true := by\n", id, id >> path
  print "  decide +kernel\n\nend PauliTomography" >> path
  close(path)
}
$1 == "fallback" {
  if (n % 24 == 0) {
    id = int(n/24)
    path = open_module(id)
  } else {
    printf ",\n" >> path
  }
  prefix=$1 " " $2 " " $3 " "
  labels=substr($0,length(prefix)+1)
  if (labels !~ /^\[[0-9, ]+\]$/) exit 2
  printf "  ⟨%d, %d, %s⟩",hex_number($2),$3,labels >> path
  n++
  if (n % 24 == 0) close_module(id,path)
}
END {
  if (n == 0) exit 2
  if (n % 24 != 0) close_module(id,path)
  if (n != 189) exit 2
}
' "$input"
