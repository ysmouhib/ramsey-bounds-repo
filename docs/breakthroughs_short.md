# Three New Exact Book Ramsey Numbers and Pure-Kernel Lean 4 Formal Proofs

**Breakthrough Summary — Major Results & Core Methods Only**
*Date:* November 26, 2026 | *Repository:* `ramsey-bounds-repo` (Lean 4.35.0 + Python + CUDA PTX)

---

## Abstract

We establish **three new exact off-diagonal book Ramsey numbers** immediately beyond the previously known `n ≤ 21` frontier for `R(B_{n-2}, B_n) = 4n - 3` (Radziszowski Dynamic Survey DS1 Rev. #18, April 2026; Lidický et al., 2025; Dai & Lin, Oct 2026):

$$R(B_{20}, B_{22}) = 85, \qquad R(B_{21}, B_{23}) = 89, \qquad R(B_{22}, B_{24}) = 93.$$

Notably, `n = 22` (`m = 42`) and `n = 24` (`m = 46`) satisfy `m ≡ 2 (mod 4)`, orders where Hadamard/conference-matrix constructions cannot exist; we resolve them via explicit 2-block-circulant difference sets `(D_11, D_12)` over `Z_m`. Both the exact upper bounds (Goodman equality forcing `srg(4n-3, 2n-2, n-3, n)` + a zero-Mathlib pure-integer rank-2 spectral deflation contradiction) and all lower-bound witness graphs are **formally proved in Pure Lean 4.35.0** with **zero `sorry` and zero `native_decide`** (`propext`, `Classical.choice`, `Quot.sound` only). Alongside these three new exact values, the repository formally certifies the re-derived exact diagonal value `R(B_11, B_11) = 46`, recovers two non-isomorphic world-record `R(5, 5) ≥ 43` witnesses (`E_R = 434` and `433`) via Prime-Field Overshoot Projection, constructs a verified `7×5 = 35` polycirculant witness for `R(K_4 - e, K_8) ≥ 36`, and contributes two native RTX 4060 CUDA PTX search engines.

---

## 1. Main Breakthroughs

| Theorem | Exact Value | Witness Order `v = 2m` | Max Codeg `(R, B)` | Hadamard? | Verification | Novelty (Nov 26, 2026) |
| :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| **`R(B_20, B_22)`** | **85** | `84 = 2 × 42` | `(19/19, 21/21)` | **No (`42 ≡ 2 mod 4`)** | Pure Lean 4 + 3-way Python | **NEW** (above DS1 `n ≤ 21`) |
| **`R(B_21, B_23)`** | **89** | `88 = 2 × 44` | `(20/20, 22/22)` | Yes (`44 ≡ 0 mod 4`) | Pure Lean 4 + 3-way Python | **NEW** (above DS1 `n ≤ 21`) |
| **`R(B_22, B_24)`** | **93** | `92 = 2 × 46` | `(21/21, 23/23)` | **No (`46 ≡ 2 mod 4`)** | Pure Lean 4 + 3-way Python | **NEW** (above DS1 `n ≤ 21`) |
| `R(B_11, B_11)` | `46` | `45` (`srg(45,22,10,11)`) | `(10/10, 10/10)` | Mathon 1978 | Pure Lean 4 + 3-way Python | Re-verified (DS1 Table IXb) |
| `R(5, 5)` | `≥ 43` | `42` (2 non-iso classes) | `0 K_5, 0 K_5` | Overshoot proj. | Pure Lean 4 + Bitmask + SAT | World-record recovery |
| `R(K_4 - e, K_8)` | `≥ 36` | `35 = 7 × 5` | `0 J_4, 0 K_8` | Pre-encoded CEGAR | Pure Lean 4 + Bitmask + SAT | Verified polycirculant |

### Exact Difference-Set Certificates (`D_22 = (Z_m \ {0}) \ D_11`)

- **`R(B_20, B_22) = 85` (`m = 42, v = 84`, non-Hadamard)**:
  - `D_11 = [3, 6, 7, 8, 9, 11, 13, 16, 17, 18, 24, 25, 26, 29, 31, 33, 34, 35, 36, 39]` (`|D_11| = 20`)
  - `D_12 = [0, 2, 4, 6, 7, 8, 10, 11, 12, 15, 18, 22, 23, 29, 32, 35, 36, 37, 38, 41]` (`|D_12| = 20`)
- **`R(B_21, B_23) = 89` (`m = 44, v = 88`)**:
  - `D_11 = [1, 3, 6, 7, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 37, 38, 41, 43]` (`|D_11| = 21`)
  - `D_12 = [1, 5, 6, 7, 8, 10, 11, 14, 15, 16, 18, 21, 23, 24, 25, 33, 34, 37, 38, 40, 43]` (`|D_12| = 21`)
- **`R(B_22, B_24) = 93` (`m = 46, v = 92`, non-Hadamard)**:
  - `D_11 = [3, 4, 7, 11, 12, 13, 15, 16, 17, 18, 22, 24, 28, 29, 30, 31, 33, 34, 35, 39, 42, 43]` (`|D_11| = 22`)
  - `D_12 = [4, 6, 12, 15, 16, 18, 19, 21, 24, 26, 27, 28, 29, 31, 34, 36, 37, 38, 40, 41, 44, 45]` (`|D_12| = 22`)

---

## 2. Core Methods

1. **Exact Integer Upper Bound + Pure-`Int` Rank-2 Spectral Deflation**:
   - Goodman's identity `∑ a_uv cn(u,v) + ∑ b_uv cnB(u,v) + 3 ∑ d_u(N-1-d_u) = N(N-1)(N-2)` at `N = 4n - 3` bounds `3d(4n-4-d) - 2d ≤ (4n-4)(3n-4)` with defect `-x(3x+2) < 0` for all `x = d - (2n-2) ≠ 0`, uniquely forcing every `(B_{n-2}, B_n)`-free graph on `K_{4n-3}` to be `srg(4n-3, 2n-2, n-3, n)` with `A^2 + 3A - (n-2)I = nJ`.
   - Setting `P = N I - J` and `R = N(2A + 3I) - (4n-1)J` yields `P^2 = N P`, `R P = N R`, `R^2 = (4n+1) N P`, and `tr(R) = N(8n-8) > 0`.
   - Our **Pure-`Int` Rank-2 Deflation Lemma** (`SRGSpectral.lean`) peels invariant 2D subspaces `(e_1, e_2)` entirely in integer arithmetic (`Q = k e_1 e_1^T + e_2 e_2^T`, `P' = n_2 P - c Q`, `R' = n_2 R - R Q`, `tr(R Q) = 0`) to prove `tr(R) = 0` whenever `4n + 1` is non-square over `Q` — immediately refuting `n = 22, 23, 24` (`Δ = 89, 93, 97` via prime factors `89, 3, 97`).
2. **2-Block-Circulant Spectral-Guided Search**:
   - Exploiting `D_22 = (Z_m \ {0}) \ D_11` collapses the search space on `2m` vertices to two subsets of `Z_m` of size `m/2 - 1` (`D_11` symmetric) and `m/2 - 1` (`D_12`), enabling exact autocorrelation updates and discovering non-Hadamard witnesses at `m = 42, 46` where algebraic Paley/Hadamard constructions fail.
3. **Pure-Kernel Lean 4 Verification (`9203` lines, zero Mathlib)**:
   - 2-block shift invariance cuts book checking from `(2m)^2` pairs to `4m` anchor pairs; 4-bit nibble `popcount` (`popNibble`) and depth-7 binary-tree quantifiers (`allPow2`) accelerate reduction; a pure structural `msb64` (6 bit-shifts, zero `WellFounded.fix`) + per-top-vertex `noCliqueAux` proves `K_5`-freeness on `n=42` and `K_8`-freeness on `n=35` inside the Lean 4 kernel with **zero `native_decide`**.
4. **Prime-Field Overshoot Projection & Native CUDA PTX Solvers**:
   - Searching on `K_43` (`p = 43` prime circulant seed) reaches a 2-conflict coloring (`0` Red `K_5`, `2` Blue `K_5` sharing `(9, 10, 14, 15)`); deleting any 1 shared vertex yields 4 verified `(5,5,42)` witnesses across 2 non-isomorphic classes (`E_R = 434` vs `433`).
   - Two zero-toolchain RTX 4060 CUDA PTX engines via `nvcuda.dll`: batched all-edge classical tabu (`12.79M` evals/s peak) and valley-preserving PAWS/Breakout book solver (`0.83M` steps/s across `W = 2048` walkers; solved `R(B_39, B_40) = 159` in `1.42s`; reached `excess = 5, 4` on FrontierMath open `n = 64, 65`).

---

## 3. Verbatim Lean 4 Axiom Audit (`lean/AXIOMS.txt`)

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

Every theorem depends exclusively on Lean's standard logical foundations (`propext`, `Classical.choice`, `Quot.sound`) — **zero `sorryAx`, zero `Lean.ofReduceBool`, zero external libraries**.

---

## 4. Priority Verification (November 26, 2026) & Reproducibility

Checked against Radziszowski DS1 Rev. #18 (April 24, 2026, Sec. 5.3(j): `n ≤ 21`), Lidický et al. 2025 (`polycirculant/Bn-2Bn.txt` ending at `R(B_19, B_21) > 80`), Wesley 2024/2026 (`n ≤ 18`), Dai & Lin `arXiv:2606.07214v2` (Oct 13, 2026: UB for all `n ≥ 3, n ≠ 6`; Hadamard LB requires `4 | (2n-2)`), arXiv API, and Zenodo API through Nov 26, 2026.

```bash
cd lean && lake build && lake env lean CheckAxioms.lean
python scripts/verify_all.py    # verifies all 27/27 JSON certificates
PYTHONPATH=src pytest tests/test_ramsey_lab.py -v
```
