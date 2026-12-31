#!/usr/bin/env bash
set -euo pipefail
d="$1"
g++ -std=c++20 -O2 -Wall -Wextra -Werror six.cpp -o "$d/six"
"$d/six" < inputs > "$d/six.txt"
python3 lead_audit/six.py < inputs > "$d/six.reverse"
diff -u "$d/six.txt" "$d/six.reverse"
cat "$d/six.txt"
