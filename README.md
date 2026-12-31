# Structural Reductions and Audited Witness Censuses for Constant-Weight and Quaternary Linear Codes

Author: Zining Li (Independent Researcher)
Version: 1.0.0
License: MIT (code) / CC-BY-4.0 (documentation and data)

This package collects audited structural reductions, dual-engine witness verifiers, and pure-`Init` Lean 4.36.0 arithmetic/bitplane certificates covering two coding-theory tracks:

1. Binary constant-weight codes $A(52,14,8)$ (target 28 words) and $A(53,14,8)$ (target 32 words), including defect-skeleton classifications, single-six elimination for length 52, and order-2 involution fixed-word restrictions for length 53.
2. Quaternary 5-dimensional linear codes around $[61,5,44]_4$, including the projective reduction $4 \le f \le 12$ with 9 candidate weight spectra, the 58-column shared-subcode obstruction against the $[65,8,44]_4$ cyclic mother code, and dual-verified censuses of fixed witnesses including a length-61 projective matrix of minimum distance 43.

## Honest Scope and Non-Claims

- No new coding-theory records are claimed.
- `[61,5,44]_4` is neither found nor proved nonexistent. `data/q4/projective61.txt` has minimum distance 43; it is not an upper bound on all length-61 quaternary codes.
- No exhaustive search is claimed for general constant-weight codes $A(52,14,8) = 28$ or $A(53,14,8) = 32$. Defect skeletons and involution fixed-word restrictions are necessary conditions only.
- All 7 Lean 4.36.0 modules check fixed bitplane weight censuses and arithmetic consequences of stated counting and incidence hypotheses. They are not end-to-end formalizations from codes to incidence structures or projective geometry.

## Layout

- `lean/`: 7 pure-`Init` Lean 4.36.0 files (`Trade.lean`, `Trade/Gate.lean`, `Orbit.lean`, `Profiles.lean`, `Cuts.lean`, `Section.lean`, `Dual.lean`), totaling 103 explicit theorems with zero `set_option` directives, zero `sorry`, and zero `native_decide`.
- `checks/`: 2 standalone C++20 enumerators (`six.cpp`, `involution.cpp`).
- `data/cw/`: baseline binary constant-weight codes (`a51_26.txt`, `seed52_27.txt`, `seed53_31.txt`) and canonical skeleton inputs (`frames_inputs.txt`).
- `data/q4/`: fixed quaternary generator matrices (`mother65.txt`, `code62.txt`, `code61.txt`, `projective61.txt`, `alternative61.txt`, `witness46.txt`, `witness44.txt`) and audited triple-point histogram (`triple_lift_histogram.txt`).
- `verify_all.py` and `reproduce_all.sh`: single-command cold verification suite (8 fail-closed gates, 32 built-in negative controls).
- `lakefile.toml`, `lean-toolchain`: pinned Lean 4.36.0 build manifest.

## Reproduction

Requirements: Python 3.12+ (stdlib only), `g++` (C++20), and Lean 4.36.0 (`leanprover/lean4:v4.36.0`).

```bash
python3 -IB verify_all.py
```

The verifier checks hygiene and Lean bitplane parity, validates all constant-weight baselines and 16 canonical skeletons, compiles and cross-checks `six.cpp` and `involution.cpp` against Python, regenerates and dual-checks `[65,8,44]_4` and all 6 quaternary 5D witnesses, checks projective incidence identities and the 9 candidate spectra, cold-compiles and replays all 7 Lean 4.36.0 modules through `lake env leanchecker -v`, and verifies all 32 destructive negative controls.
