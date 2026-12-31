#!/usr/bin/env bash
set -euo pipefail
d=$(mktemp -d work/build_XXXXXXXX)
python3 lock.py
python3 verify.py test
bash runsix.sh work
bash runinv.sh work
bash checklean.sh "$d"
bash runwalk.sh work
bash runcover.sh work
bash runproj.sh work
python3 -IB lead_audit/cold.py
