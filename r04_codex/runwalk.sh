#!/usr/bin/env bash
set -euo pipefail
d="$1"
g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra -Werror walk.cpp -o "$d/walk"
head -n 31 inputs | "$d/walk" 1 5000 > "$d/control.jsonl"
python3 -c 'from verify import verify,read,check;import sys;check(verify(read(sys.argv[1])[0])==0,"control failed")' "$d/control.jsonl"
"$d/walk" 4 60000 < inputs > "$d/walk.jsonl"
python3 verify.py "$d/walk.jsonl"
