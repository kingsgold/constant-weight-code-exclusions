#!/usr/bin/env bash
set -euo pipefail
d="$1/lean"
mkdir "$d"
cp lean/{Cuts.lean,lakefile.toml,lean-toolchain} "$d/"
cd "$d"
unset LEAN_PATH
export MIMALLOC_ARENA_RESERVE=65536K MIMALLOC_MAX_VABITS=40
lean --version | grep 'version 4.36.0,' | cut -d, -f1
lake build Cuts >build.log 2>&1 || { tail -30 build.log; exit 1; }
lake env leanchecker -v Cuts >checker.log 2>&1 || { tail -15 checker.log; exit 1; }
grep -Fx 'replaying Cuts' checker.log
