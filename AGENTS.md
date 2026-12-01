# Agent & Developer Guide (`ramsey-bounds-repo`)

## Canonical Architecture & Trust Model

- `lean/RamseyProofs/`: Pure Lean 4.35.0 formal core (zero Mathlib, zero `sorry`, zero `native_decide`).
- `lean/CheckAxioms.lean`: Prints `#print axioms` for all 22 exported theorems.
- `certificates/`: 27 verified JSON witness certificates (`books/`, `classical/`, `nearly_classical/`) plus diagnostic summaries (`summaries/`).
- `scripts/verify_all.py` & `scripts/audit_from_scratch.py`: Independent verification scripts checking every witness JSON via bitmasks, matrix arithmetic, naive triple loops, and CaDiCaL SAT, plus exact mathematical cross-checks.
- `tests/test_ramsey_lab.py`: 21 unit, Hypothesis property, exact upper-bound, switching, EPS/Taylor, and optional CUDA PTX parity tests.

## Non-Negotiable Invariants

1. **Zero cheat tokens in `lean/`:** Never introduce `sorry`, `admit`, `native_decide`, `@[extern]`, `@[csimp]`, `unsafe`, or custom `axiom` declarations anywhere under `lean/`.
2. **Textbook definitional fidelity:** `SimpleGraph` enforces `symm` and `loopless`, preventing directed/self-loop artifacts; all `HasBook`, `HasK5`, `HasK8`, `HasJ4` bounds are proved over `SimpleGraph N`.
3. **Zero personal paths or credentials:** Never commit machine-specific home-directory paths, `.lake/`, `__pycache__/`, or `.env` files. Resolve paths via `Path(__file__).resolve().parent.parent`.

## Verification Commands

```bash
cd lean && lake build && lake env lean CheckAxioms.lean && cd ..
python scripts/verify_all.py
python scripts/audit_from_scratch.py
PYTHONPATH=src pytest tests/test_ramsey_lab.py -v
```
