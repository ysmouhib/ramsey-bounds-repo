# Ramsey Bounds Research Repository (`ramsey-bounds-repo`)

[![CI](https://github.com/ysmouhib/ramsey-bounds-repo/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ysmouhib/ramsey-bounds-repo/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean/lean-toolchain)
[![Certificates](https://img.shields.io/badge/certificates-27%20SHA--256%20verified-brightgreen.svg)](certificates/manifest.json)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24861908-007ec6.svg)](https://doi.org/10.5281/zenodo.24861908)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Machine-checked **Pure Lean 4.35.0** formal proofs (zero Mathlib, zero `sorry`, zero `native_decide`), **27 independently verified JSON certificates**, dual-sided SAT/Z3/gluing solvers, and native **RTX 4060 CUDA PTX** search engines for small book, classical, and nearly classical Ramsey numbers.

---

## Headline Results

Independent determination and first pure-kernel Lean 4 formalization of the three exact off-diagonal book Ramsey numbers immediately beyond the prior $n \le 21$ frontier for $R(B_{n-2}, B_n) = 4n - 3$ (Radziszowski DS1 Rev. #18, April 2026; Lidický et al., 2025; Dai & Lin, Oct 2026; see concurrent-literature note below):

| Theorem | Exact Value | Witness Order | Hadamard? | Formal Lean 4 Proof | Python Verification | Status |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| **`R(B_20, B_22)`** | **85** | `v = 84 = 2 × 42` | **No (`42 ≡ 2 mod 4`)** | `RamseyProofs.R_B20_B22_eq_85` | 3-way LB + exact UB | **EXACT (Lean 4)** |
| **`R(B_21, B_23)`** | **89** | `v = 88 = 2 × 44` | Yes (`44 ≡ 0 mod 4`) | `RamseyProofs.R_B21_B23_eq_89` | 3-way LB + exact UB | **EXACT (Lean 4)** |
| **`R(B_22, B_24)`** | **93** | `v = 92 = 2 × 46` | **No (`46 ≡ 2 mod 4`)** | `RamseyProofs.R_B22_B24_eq_93` | 3-way LB + exact UB | **EXACT (Lean 4)** |
| `R(B_11, B_11)` | `46` | `v = 45` (`srg(45,22,10,11)`) | Mathon 1978 | `RamseyProofs.R_B11_B11_eq_46` | 3-way LB + Goodman UB | Re-verified (DS1 IXb) |
| `R(5, 5)` | `≥ 43` | `v = 42` (2 non-iso classes) | Overshoot proj. | `RamseyProofs.R_5_5_ge_43` (+ `G42_iso1/2`) | Bitmask + CaDiCaL SAT | World-record recovery |
| `R(6, 6)` – `R(9, 9)` | `≥ 102, 205, 282, 565` | `P(101), T(P(101)), P(281), T(P(281))` | Paley & Mathon | `R_6_6_ge_102` .. `R_9_9_ge_565` | Pure-kernel Lean 4 (`rfl`) | Full record chain (`k=3..9`) |
| `R(K_4 - e, K_8)` | `≥ 36` | `v = 35 = 7 × 5` | Pre-encoded CEGAR | `RamseyProofs.R_J4_K8_ge_36` | Bitmask + CaDiCaL SAT | Verified polycirculant |

> **Concurrent literature note (Nov 2026):** These independent `R(B_{n-2}, B_n) = 4n - 3` exact determinations for `n = 20, 21, 22` (`R(B_20, B_22) = 85`, `R(B_21, B_23) = 89`, `R(B_22, B_24) = 93`) overlap with concurrent public GitHub releases [`nihilist-narwhal/book-ramsey-offdiag`](https://github.com/nihilist-narwhal/book-ramsey-offdiag) (Nov 28, 2026) and [`jerryj6/book-ramsey-schur`](https://github.com/jerryj6/book-ramsey-schur) (Oct 20, 2026). All Lean 4 proofs and certificates in this repository were independently constructed and machine-verified here.

---

## Documents

- **★ Ramsey Essentials — Clean Audited Synthesis (6 pages, Start Here!)** — uncluttered, non-overloaded presentation of *only* the essential breakthroughs, complete proofs, exact difference-set certificates, core methods, 4 conceptual vector SVG illustrations, and the full 22-theorem Pure-Kernel Lean 4 stamp:
  - [`docs/ramsey_essentials.pdf`](docs/ramsey_essentials.pdf) · [`docs/ramsey_essentials.md`](docs/ramsey_essentials.md)
- **Graph Switching, Regular Two-Graphs & Godsil–McKay Obstructions (`R(n, n)`, 4 pages)** — exact descendant-clique SAT reduction deciding up to `2^204 ≈ 2.57×10^61` graphs (`[P(101)+K1]` UNSAT, `T(P(101)) → 205` UNSAT, `52/52` `G42` flip-cluster crystals switching-unique), Taylor antipodal-swap manifold, the `N = 18` Two-Graph Variance Paradox (exact `M(4,18) = 9`, Exoo 1988 / Piwakowski–Radziszowski 2001 vs. conference floor `68`), exact `18 - N` `PSL_2(17)` rigidity law, `F_2` QR-code GM obstruction, and pure-kernel Lean 4 formalization (`SwitchingTheory.lean`):
  - [`docs/graph_switching_ramsey.pdf`](docs/graph_switching_ramsey.pdf) · [`docs/graph_switching_ramsey.md`](docs/graph_switching_ramsey.md)
- **Classical Diagonal Ramsey Behavior Study (`R(n, n)`, 5 pages)** — even–odd Paley–Taylor staircase, exact Gaussian-integer phase law (`64·e(CN) = (p-9)² - 16y²`, exact `δ_book = (4p - 18 - 2x²)/((p-5)(p-9))`, `r = +0.4666`, out-of-sample validated), anti-clumping cascade vs. Ma–Shen–Xie sphere graphs, CGMS book-boost duality, crystalline freezing & glassy pseudo-Paley traps, `27×` multiplicity cliff, and pure-kernel Lean 4 proofs through `R(9,9) ≥ 565`:
  - [`docs/diagonal_ramsey_behavior.pdf`](docs/diagonal_ramsey_behavior.pdf) · [`docs/diagonal_ramsey_behavior.md`](docs/diagonal_ramsey_behavior.md)
- **Short Breakthrough Paper (4 pages)** (book Ramsey breakthroughs, major verified results, and core methods):
  - [`docs/breakthroughs_short.pdf`](docs/breakthroughs_short.pdf) · [`docs/breakthroughs_short.md`](docs/breakthroughs_short.md)
- **Complete Technical Monograph (9 pages)** (full proofs, Pure-`Int` rank-2 spectral deflation, Lean 4 kernel architecture, all tables, GPU PTX engines, FrontierMath open diagnostics, complete 27-certificate inventory, and priority audit):
  - [`docs/complete_technical_report.pdf`](docs/complete_technical_report.pdf) · [`docs/complete_technical_report.md`](docs/complete_technical_report.md)

---

## Repository Layout

```text
ramsey-bounds-repo/
├── lean/                            # Pure Lean 4.35.0 formal proof suite (ZERO Mathlib!)
│   ├── lean-toolchain               # leanprover/lean4:v4.35.0
│   ├── lakefile.toml
│   ├── RamseyProofs.lean            # Root library import
│   ├── CheckAxioms.lean             # #print axioms audit script
│   ├── AXIOMS.txt                   # Verbatim axiom audit output
│   ├── audit_lean_axioms.py         # Static + dynamic Lean.collectAxioms auditor
│   └── RamseyProofs/
│       ├── Basic.lean               # SimpleGraph, finSum, book/clique/J_4, 2-block shift invariance
│       ├── Goodman.lean             # Exact integer Goodman identity, R(B_11,B_11)<=46, SRG forcing
│       ├── SRGSpectral.lean         # Pure-Int rank-2 projection deflation & prime descent UBs
│       ├── BitmaskVerify.lean       # popNibble, depth-7 allPow2, O(1) msb64, sound noCliqueAux
│       ├── BookWitnesses.lean       # Auto-generated pure-kernel checks for G84, G88, G92, G45
│       ├── ClassicalWitnesses.lean  # Auto-generated pure-kernel checks for J4_K8 (35) & R(5,5) (42×2)
│       ├── DiagonalTheory.lean      # Exact Goodman M(3,N), PaleyField, Mathon Paley-Taylor doubling
│       ├── DiagonalWitnesses.lean   # Pure-kernel R(3,3)=6, R(4,4)>=18, R(6,6)>=102..R(9,9)>=565
│       ├── SwitchingTheory.lean     # Seidel group action, 2-graph dominance, Taylor swaps, F2 GM obstruction
│       └── Theorems.lean            # Top-level exact theorems
├── verify_all_stdlib.py             # Zero-dependency Python stdlib verifier (manifest + 27 witnesses + identities)
├── certificates/
│   ├── manifest.json                # SHA-256 manifest indexing all 27 witnesses & 14 Lean files (41 files)
│   ├── books/                       # 4 exact book Ramsey JSON certificates (85, 89, 93, 46)
│   ├── classical/                   # 17 dual-verified classical R(s,t) JSON witnesses
│   ├── nearly_classical/            # 6 dual-verified R(K_4 - e, K_t) JSON witnesses (t = 3..8)
│   └── summaries/                   # 27 diagnostic, switching, phase-transition, Paley & GPU JSONs
├── docs/
│   ├── ramsey_essentials.{md,pdf}         # ★ 6-page clean, focused synthesis (start here!)
│   ├── graph_switching_ramsey.{md,pdf}    # 4-page study of Seidel/GM switching & two-graphs in R(n,n)
│   ├── diagonal_ramsey_behavior.{md,pdf}  # 5-page study of classical diagonal R(n,n) behavior
│   ├── breakthroughs_short.{md,pdf}
│   ├── complete_technical_report.{md,pdf}
│   ├── build_essentials.py          # Reproducible 6-page Ramsey Essentials synthesis -> PDF
│   ├── build_switching_study.py     # Reproducible Graph Switching study + vector SVG figures -> PDF
│   ├── build_diagonal_study.py      # Reproducible R(n,n) study + 4 vector SVG figures -> PDF
│   └── build_docs.py                # Reproducible Markdown + headless-Edge PDF generator
├── src/ramsey_lab/                  # Core Python library (bitgraph, books, j_ramsey, CUDA PTX, Z3/SAT)
├── scripts/
│   ├── verify_all.py                # Independent verifier for all 27/27 witness JSONs
│   ├── audit_from_scratch.py        # Zero-shared-code auditor (27 certs, exact formulas, 2Gs, docs)
│   ├── gen_lean_witnesses.py        # Generates BookWitnesses.lean & ClassicalWitnesses.lean from JSONs
│   ├── gen_lean_diagonal.py         # Generates DiagonalWitnesses.lean (R(3,3)=6 .. R(9,9)>=565)
│   ├── switching_theory_sat.py      # Exact descendant-clique SAT switching encoder (P(5)..P(101)+K1, G43)
│   ├── switching_deep_probe.py      # Switching uniqueness, non-Paley two-graphs, G42 descendants & GM sets
│   ├── switching_phase_and_gpu.py   # 18-N rigidity law, potential funnels, QR(17) GM & RTX 4060 hybrid search
│   ├── switching_universality_and_taylor204.py # T(P(101))->205 UNSAT, G42 flip BFS, N=18 variance paradox
│   ├── diagonal_anatomy.py          # Spectral, anti-clumping, sphere & book-algorithm profiler
│   ├── phase_transition_multiplicity.py # Freezing mobility, MaxSAT extensions & M(k,N) scaling
│   ├── r55_crystal_phase.py         # Crystalline vs. glassy trap M(5,N) & M(4,18) GPU campaign
│   ├── cyclotomic_paley_sweep.py    # Paley p<=1300 survey, Peisert GF(p^2) & F_p cyclotomic sweeps
│   ├── gaussian_k4_and_balanced_sweep.py # EPS K4 check, Gaussian phase stats & balanced sweeps
│   ├── paley_predictor_and_circulant_probe.py # Out-of-sample p in [1301,1900] test & circulant SA
│   ├── asymptotic_upper_bounds.py   # GNNW/CGMS crossover k*=81 & book-step boost analysis
│   └── ...
├── tests/test_ramsey_lab.py         # 21 unit, Hypothesis, exact-UB, switching, EPS/Taylor & GPU PTX tests
├── pyproject.toml
├── requirements.txt
└── LICENSE
```

---

## Verbatim Lean 4 Axiom Audit (`lean/AXIOMS.txt`)

All **22 exported theorems** (9,203 total lines across 10 pure-core modules) depend **exclusively** on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound` — with four switching theorems completely constructive, without `Classical.choice`!) — **zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`)**:

```text
'RamseyProofs.R_B20_B22_eq_85' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_B21_B23_eq_89' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_B22_B24_eq_93' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_B11_B11_eq_46' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_J4_K8_ge_36' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_3_3_eq_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_4_4_ge_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_5_5_ge_43' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.G42_iso1_ramsey55' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.G42_iso2_ramsey55' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_6_6_ge_102' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_7_7_ge_205' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_8_8_ge_282' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.R_9_9_ge_565' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.goodman_multiplicity_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.PaleyField.paleyTaylor_ramseyFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.triangleParity_seidelSwitch' depends on axioms: [propext]
'RamseyProofs.seidelSwitch_ramseyFree_of_doubleCover' depends on axioms: [propext, Quot.sound]
'RamseyProofs.doubleCover_antipodalSwap_iso' depends on axioms: [propext, Quot.sound]
'RamseyProofs.switching_addIsolated_implies_oneVertexExt' depends on axioms: [propext, Quot.sound]
'RamseyProofs.PaleyField.paley_gm_neighborhood_is_mobius' depends on axioms: [propext, Classical.choice, Quot.sound]
'RamseyProofs.srg_mod2_no_even_gm_set' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Quick Verification & Reproducibility

### 1. Lean 4 Formal Proofs (requires `elan` / Lean 4.35.0; zero external packages)
```bash
cd lean
lake build
lake env lean CheckAxioms.lean
```

### 2. Independent Verification of All 27 JSON Certificates
```bash
# Zero-dependency Python stdlib verifier (SHA-256 manifest + all 27 witnesses + Gaussian/switching checks, ~0.5s)
python verify_all_stdlib.py

# Extended solver/NumPy verifier
pip install -r requirements.txt
python scripts/verify_all.py
```

### 3. Full Test Suite (Unit + Hypothesis + Exact Upper Bounds + GPU PTX Bit-Parity)
```bash
PYTHONPATH=src pytest tests/test_ramsey_lab.py -v
```

### 4. Regenerate Lean Witnesses & Rebuild Both PDFs
```bash
python scripts/gen_lean_witnesses.py
python docs/build_docs.py
```

---

## Citation & License

Released under the [MIT License](LICENSE). Machine-readable academic citation and archive metadata are provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json). Permanent Zenodo Concept DOI: [`10.5281/zenodo.24861908`](https://doi.org/10.5281/zenodo.24861908).
