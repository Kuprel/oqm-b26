#!/bin/sh
# From the repository root, run scripts/search_sectors.sh.
# Compile to a temporary directory. A candidate witness, if found, is
# written in the caller's directory and exits with code 2.
set -eu
build=$(mktemp -d)
trap 'rm -f "$build/sectors"; rmdir "$build"' EXIT
"${CXX:-c++}" -O3 -std=c++17 "$(dirname "$0")/search_sectors.cpp" -o "$build/sectors"
export B26_SECTOR_LIMIT=16000000
for d in 13 15 17 19 21 23 25 27 29;do
 "$build/sectors" $d 4 4 $d 0 0 6
 "$build/sectors" $d 4 4 $d 0 1 4
done
for t in '14 5 5' '16 5 5' '16 4 6' '17 4 6' '18 5 5' '18 6 6' '19 6 6' '20 5 7' '20 6 6' '21 6 6' '22 5 7' '22 7 7' '23 6 6' '24 8 8' '26 9 9';do
 set -- $t
 "$build/sectors" "$@" $1 0 0 6
 "$build/sectors" "$@" $1 0 1 4
 "$build/sectors" "$@" -16 0 0 4
done
for d in 13 15 17; do "$build/sectors" $d 4 4 1 0 0 6;done

export B26_SECTOR_LIMIT=4000000
for t in '24 8 8 191' '26 9 9 431' '26 8 8 383' '28 9 9 1171' '30 10 10 3187' '32 11 11 11657' '34 10 10 21961' '36 8 8 3631'; do
 set -- $t
 v=$(((58*58*58+157*58+14)%$4))
 if [ $(($2%2)) = 0 ]; then v=0; fi
 "$build/sectors" "$@" $v $(( ($4-v)%$4 )) 5 100
 "$build/sectors" "$@" 0 1 3 90
done
for t in '34 10 10 62003' '36 8 8 23003' '38 8 8 30011' '40 8 8 40009' '42 6 6 4507'; do
 set -- $t
 "$build/sectors" "$@" 0 0 4 75
 "$build/sectors" "$@" 0 1 2 75
done

export B26_SECTOR_LIMIT=17000000
for t in '34 10 10 62003' '36 8 8 23003' '38 8 8 30011' '40 8 8 40009'; do
 "$build/sectors" $t 0 0 2 70
done
