# Unconditional Constant-Weight (52,28) Two-Class Elimination and (53,32) Involution Reduction

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/constant-weight-code-exclusions>  
**Release:** `v1.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Audited constant-weight code structural eliminations (`r04_codex`):
- **Length 52, 28 words**: unconditionally eliminates classes `52-26-0` and `52-36-1` (reducing 8 candidate classes to 6) via two independent algorithms checking 7,125 candidates with 0 survivors.
- **Length 53, 32 words**: eliminates involutions with 8 fixed points (reducing fixed-point counts from `{2,4,6,8}` to `{2,4,6}`); M1 and M3 allow no involution.

## Honest Scope & Open Boundaries

No new code and no global impossibility proof is claimed; involution-free branches and remaining classes stay open.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `24` (109,084 bytes uncompressed; `1` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=3 err=0, json_checked=1 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
