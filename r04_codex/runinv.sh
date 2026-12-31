#!/usr/bin/env bash
set -euo pipefail
d="$1"
g++ -std=c++20 -O2 -Wall -Wextra -Werror involution.cpp -o "$d/involution"
"$d/involution" > "$d/profiles.txt"
python3 lead_audit/profiles.py > "$d/reverse.txt"
diff -u <(sort "$d/profiles.txt") <(sort "$d/reverse.txt")
grep '^C ' "$d/profiles.txt"
