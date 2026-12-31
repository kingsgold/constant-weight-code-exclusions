#!/usr/bin/env bash
set -euo pipefail
d="$1"
g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra -Werror cover.cpp -o "$d/cover"
{ printf 'AG 25 28 30\n'; sed -n '4,31p;31q' inputs; sed -n '2,3p;3q' inputs; } > "$d/recovery.in"
"$d/cover" 100 < "$d/recovery.in" > "$d/recovery.jsonl"
"$d/cover" 1 < "$d/recovery.in" > "$d/cap.jsonl"
python3 -c 'from verify import read,verify,check;import sys;check(verify(read(sys.argv[1])[0])==0 and read(sys.argv[2])[0]["state"]=="BUDGET","exact control")' "$d/recovery.jsonl" "$d/cap.jsonl"
"$d/cover" 120000 < inputs > "$d/cover.jsonl"
python3 -c 'from verify import read,verify;import sys
for r in read(sys.argv[1]):
 print(r["name"],r["state"],r["nodes"],r["depth"],verify(r) if r["state"]=="FOUND" else "")' "$d/cover.jsonl"
