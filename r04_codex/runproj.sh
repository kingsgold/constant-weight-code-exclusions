#!/usr/bin/env bash
set -euo pipefail
d="$1"
g++ -std=c++20 -O3 -Wall -Wextra -Werror proj.cpp -o "$d/primary"
g++ -std=c++20 -O3 -Wall -Wextra -Werror lead_audit/dual.cpp -o "$d/dual"
for mode in 5 0 1 2; do
  budget=150000
  if [[ "$mode" == 5 ]]; then budget=1200000; fi
  "$d/primary" "$mode" "$budget" > "$d/proj$mode.txt"
  "$d/dual" "$mode" "$budget" > "$d/dual$mode.txt"
  diff -u "$d/proj$mode.txt" "$d/dual$mode.txt"
  tail -1 "$d/proj$mode.txt"
done
