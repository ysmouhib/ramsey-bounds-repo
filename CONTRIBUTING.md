# Contributing to `ramsey-bounds-repo`

Contributions, independent verifications, and additional formalized Ramsey bounds are welcome.

## Standards Before Opening a Pull Request

1. **Lean 4 Pure-Kernel Hygiene:**
   - Must compile cleanly under `lean/lean-toolchain` (`leanprover/lean4:v4.35.0`) with zero Mathlib dependencies.
   - Zero `sorry`, `admit`, `native_decide`, `@[extern]`, `@[csimp]`, `unsafe`, or custom `axiom` declarations.
   - Add any new exported theorem to `lean/CheckAxioms.lean` and re-verify `lake env lean CheckAxioms.lean`.

2. **Certificate & Verifier Checks:**
   - Every witness certificate must pass both `python scripts/verify_all.py` and `python scripts/audit_from_scratch.py`.
   - All tests in `PYTHONPATH=src pytest tests/test_ramsey_lab.py -v` must pass after your final edit.

3. **Repository Hygiene:**
   - Keep line endings LF (`\n`) via `.gitattributes`.
   - Never commit personal user home paths, `.lake/`, `__pycache__/`, or secrets.
