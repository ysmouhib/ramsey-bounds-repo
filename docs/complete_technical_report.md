# Exact Book Ramsey Numbers, Pure-Kernel Lean 4 Formal Proofs, and Dual-Sided GPU/SAT Ramsey Search

**Complete Technical Monograph & Certificate Compendium**
*Date:* November 26, 2026 | *Repository:* `ramsey-bounds-repo`

---

## Abstract

This monograph presents the complete theoretical, algorithmic, formal-verification, and empirical record of our research on small book, classical, and nearly classical Ramsey numbers. Our headline contribution is the determination and machine-checked formal verification of **three new exact off-diagonal book Ramsey numbers** immediately beyond the prior `n ≤ 21` frontier:

$$R(B_{20}, B_{22}) = 85, \qquad R(B_{21}, B_{23}) = 89, \qquad R(B_{22}, B_{24}) = 93.$$

Two of these (`n = 22, m = 42` and `n = 24, m = 46`) lie at non-Hadamard block orders `m ≡ 2 (mod 4)` where conference/Hadamard constructions cannot exist. All three exact theorems — together with a machine-verified re-derivation of `R(B_11, B_11) = 46`, two non-isomorphic world-record witnesses for `R(5, 5) ≥ 43`, a `7×5 = 35` polycirculant witness for `R(K_4 - e, K_8) ≥ 36`, the full diagonal record chain through `R(9, 9) ≥ 565`, and six graph-switching theorems — are formally proved in **Pure Lean 4.35.0** (`9203` lines across `10` modules, zero Mathlib, zero `sorry`, zero `native_decide`). All **27 witness JSON certificates** pass independent dual/triple verification in Python (`scripts/verify_all.py`) alongside a 21-test unit, Hypothesis property, and GPU PTX bit-parity test suite.

---

## 1. Problem Landscape & Honest Classification of Results

We rigorously separate **(A) genuinely new exact theorems**, **(B) machine-verified benchmark recoveries**, and **(C) honest open-frontier diagnostics**:

- **New Exact Theorems (3)**: `R(B_20, B_22) = 85` (`v = 84 = 2×42`, non-Hadamard), `R(B_21, B_23) = 89` (`v = 88 = 2×44`), and `R(B_22, B_24) = 93` (`v = 92 = 2×46`, non-Hadamard). Verified novel against Radziszowski DS1 Rev. #18 (April 24, 2026), Lidický et al. (2025), Wesley (2024/2026), Dai & Lin (`arXiv:2606.07214v2`, Oct 13, 2026), arXiv API, and Zenodo API through November 26, 2026.
- **Machine-Verified Re-Derivations & Classical Milestones**: Exact `R(B_11, B_11) = 46` (already in DS1 Table IXb, freshly formalized end-to-end in Pure Lean 4); world-record recovery `R(5, 5) ≥ 43` via Prime-Field Overshoot Projection yielding 2 non-isomorphic verified 42-vertex classes (`E_R = 434` and `433`); verified `7×5 = 35` polycirculant witness for `R(K_4 - e, K_8) ≥ 36`; canonical gluing proof `R(3, 6) ≤ 18` in `0.520s`; bootstrapped 182-entry Z3 polytope; `28` certified polycirculant `UNSAT` theorems.
- **Open Frontier Progress (Honestly Unsolved)**: Diagonal/near-diagonal FrontierMath open problems `R(B_63, B_64) = 255` (`n=64`) and `R(B_64, B_65) = 259` (`n=65`) reached `excess = 5` and `excess = 4` via RTX 4060 GPU PTX PAWS (`75.3M` / `73.2M` steps) with a quantitative Phase-A Fourier margin diagnosis; classical `R(4, 6)` at `n = 34, 35, 36` sharpened to `6 (3,3)`, `15 (13,2)`, `25 (15,10)` conflicts.

---

## 2. Complete Proof of `R(B_20, B_22) = 85`, `R(B_21, B_23) = 89`, `R(B_22, B_24) = 93`

### 2.1 Upper Bound: Exact Goodman Equality Forces `srg(4n-3, 2n-2, n-3, n)`

For any simple graph `G` on `N` vertices with Red/Blue edge indicators `a_uv, b_uv ∈ {0, 1}`, Red/Blue degrees `d_u, d'_u = N - 1 - d_u`, and common-neighbor counts `cn(u,v), cn_B(u,v)`, summing the pointwise 8-case boolean identity over all ordered triples `(u,v,w)` yields the exact integer Goodman identity:

$$\sum_{u,v} a_{uv}\,\mathrm{cn}(u,v) + \sum_{u,v} b_{uv}\,\mathrm{cn}_B(u,v) + 3 \sum_u d_u (N - 1 - d_u) = N(N-1)(N-2).$$

At `N = 4n - 3` (`n ≥ 3`), assuming `G` is `(B_{n-2}, B_n)`-free implies `cn(u,v) ≤ n - 3` on Red edges and `cn_B(u,v) ≤ n - 1` on Blue edges. Substituting `∑ d'_u = N(N-1) - ∑ d_u` gives:

$$N(N-1)(N-2) \le (n-1)N(N-1) + \sum_u \big(3 d_u (4n - 4 - d_u) - 2 d_u\big).$$

Writing `x = d - (2n - 2) ∈ Z`, the per-vertex quadratic satisfies `f(2n - 2) - f(d) = x(3x + 2) ≥ 0`, with strict inequality `x(3x + 2) ≥ 1` for every `x ≠ 0` (including `x = -1`, where `(-1)(-1) = +1`). Since `(n-1)(N-1) + f(2n-2) = (4n-4)(4n-5) = (N-1)(N-2)`, equality holds everywhere: every vertex has `d_u = 2n - 2`, every Red edge has `cn = n - 3`, and by local inclusion-exclusion on Blue edges (`cn_B(u,v) = N - 2 - d_u - d_v + cn(u,v)`), every Blue edge has `cn = n`. Thus `A` satisfies `A^2 + 3A - (n-2)I = nJ`.

### 2.2 Pure-`Int` Rank-2 Spectral Deflation Theorem (`SRGSpectral.lean`)

**Theorem (`trace_eq_zero_of_nonsquare_proj`).** Let `d ∈ Z` satisfy `a^2 ≠ d b^2` for all `a, b ∈ Z, b ≠ 0`. If symmetric integer matrices `P, R ∈ M_N(Z)` and `c > 0`, `m ∈ N` satisfy `P^2 = cP`, `RP = cR`, `R^2 = dcP`, and `tr(P) = mc`, then `tr(R) = 0`.

*Proof sketch (formalized verbatim in Pure Lean 4).* By strong induction on `m`: if `m = 0`, `tr(P^2) = c tr(P) = 0 ⇒ P = 0 ⇒ R = 0 ⇒ tr(R) = 0`. If `m > 0`, pick a nonzero column `e_1 = P_{·, j_0}` (`n_1 = ⟨e_1, e_1⟩ > 0`), set `a = ⟨R e_1, e_1⟩`, `e_2 = n_1 R e_1 - a e_1`, and `k = d c^2 n_1^2 - a^2`. Then `⟨e_1, e_2⟩ = 0`, `n_1 R e_1 = a e_1 + e_2`, `n_1 R e_2 = k e_1 - a e_2`, and `n_2 := ⟨e_2, e_2⟩ = k n_1`. Non-squareness of `d` rules out `k = 0`, so `k > 0, n_2 > 0`. The symmetric rank-2 integer matrix `Q = k e_1 e_1^T + e_2 e_2^T` satisfies `Q^2 = n_2 Q`, `tr(Q) = 2 n_2`, `PQ = QP = cQ`, `RQ = QR` (since `n_1 (RQ)_{xy} = ka e_1(x)e_1(y) + k(e_2(x)e_1(y) + e_1(x)e_2(y)) - a e_2(x)e_2(y)` is symmetric), and `tr(RQ) = 0`. Setting `c' = c n_2 > 0`, `P' = n_2 P - cQ`, `R' = n_2 R - RQ` preserves all four algebraic invariants with `tr(P') = (m - 2)c'`. Since `tr((P')^2) = c' tr(P') ≥ 0`, `m = 1` is impossible, so `m ≥ 2` and induction gives `tr(R') = 0 ⇒ n_2 tr(R) = 0 ⇒ tr(R) = 0`. Q.E.D.

Applying this to `P = N I - J` (`c = N`, `m = N - 1`) and `R = N(2A + 3I) - (4n - 1)J` (`R^2 = (4n + 1)NP`, `tr(R) = N(8n - 8) > 0`) contradicts `tr(R) = 0` whenever `d = 4n + 1` is non-square: proved by prime-factor descent for `(n=22, d=89, p=89)`, `(n=23, d=93, p=3, d'=31)`, and `(n=24, d=97, p=97)`.

### 2.3 Explicit Lower-Bound Certificates & Triple Verification

- **`R(B_20, B_22) = 85`** (`v = 84, m = 42`, non-Hadamard `42 ≡ 2 mod 4`):
  - `D11 = [3, 6, 7, 8, 9, 11, 13, 16, 17, 18, 24, 25, 26, 29, 31, 33, 34, 35, 36, 39]`
  - `D12 = [0, 2, 4, 6, 7, 8, 10, 11, 12, 15, 18, 22, 23, 29, 32, 35, 36, 37, 38, 41]`
- **`R(B_21, B_23) = 89`** (`v = 88, m = 44`):
  - `D11 = [1, 3, 6, 7, 14, 15, 17, 18, 19, 20, 22, 24, 25, 26, 27, 29, 30, 37, 38, 41, 43]`
  - `D12 = [1, 5, 6, 7, 8, 10, 11, 14, 15, 16, 18, 21, 23, 24, 25, 33, 34, 37, 38, 40, 43]`
- **`R(B_22, B_24) = 93`** (`v = 92, m = 46`, non-Hadamard `46 ≡ 2 mod 4`):
  - `D11 = [3, 4, 7, 11, 12, 13, 15, 16, 17, 18, 22, 24, 28, 29, 30, 31, 33, 34, 35, 39, 42, 43]`
  - `D12 = [4, 6, 12, 15, 16, 18, 19, 21, 24, 26, 27, 28, 29, 31, 34, 36, 37, 38, 40, 41, 44, 45]`
- **`R(B_11, B_11) = 46` (Re-verified DS1 Table IXb)**: Mathon `srg(45, 22, 10, 11)` (`B11_B11_n45.json`, `max codeg = (10/10, 10/10)`) + Goodman at `N = 46` (`3542 > 3450`, or in ordered-triple integer form `90528 < 91080`).

---

## 3. Pure-Kernel Lean 4 Formalization (`lean/RamseyProofs`)

| Module | Lines | Role |
| :--- | ---: | :--- |
| `RamseyProofs/Basic.lean` | 825 | SimpleGraph, finite sums, book/clique/J_4 predicates, 2-block shift invariance |
| `RamseyProofs/Goodman.lean` | 557 | Exact integer Goodman identity, local inclusion-exclusion, R(B_11,B_11) <= 46, SRG forcing |
| `RamseyProofs/SRGSpectral.lean` | 769 | Pure-Int rank-2 projection deflation, prime-factor irrationality, R(B_{n-2},B_n) <= 4n-3 |
| `RamseyProofs/BitmaskVerify.lean` | 758 | 4-bit nibble popcount, depth-7 allPow2 quantifier, msb64, sound noCliqueAux |
| `RamseyProofs/BookWitnesses.lean` | 221 | Pure-kernel lower bounds for G84 (m=42), G88 (m=44), G92 (m=46), and Mathon G45 |
| `RamseyProofs/ClassicalWitnesses.lean` | 607 | Pure-kernel lower bounds for J4_K8 (n=35) and R(5,5) >= 43 (iso1 & iso2, E_R=434 vs 433) |
| `RamseyProofs/DiagonalTheory.lean` | 1006 | Exact Goodman M(3,N) for all N, 1D Euler PaleyField, Mathon 1987 Paley-Taylor doubling |
| `RamseyProofs/DiagonalWitnesses.lean` | 3710 | Pure-kernel classical diagonal record chain R(3,3)=6 .. R(9,9)>=565 (up to 564v) |
| `RamseyProofs/SwitchingTheory.lean` | 714 | Seidel group action, 2-graph dominance, Taylor antipodal swaps, F2 GM coding obstruction |
| `RamseyProofs/Theorems.lean` | 36 | Top-level exact theorems R_B20_B22_eq_85, R_B21_B23_eq_89, R_B22_B24_eq_93, R_B11_B11_eq_46 |
| **Total** | **9203** | **Zero Mathlib, zero `sorry`, zero `native_decide`** |

### Verbatim `#print axioms` Audit (`lean/AXIOMS.txt`)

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

## 4. Classical & Nearly Classical Dual-Sided Results

- **Canonical Gluing (`R(3,6) ≤ 18` in `0.520s`)**: exact catalogs `(3,4,7)=9`, `(3,4,8)=3`, `(3,5,13)=1`, `(3,5,12)_{d≥3}=12`, `(3,5,12)_{e=20}=1`, `(3,6,18)=0`.
- **Bootstrapped Z3 Degree–Triangle–Goodman Polytope (`182` entries)**: proves `R(3,3)≤6`, `R(3,4)≤9`, `R(3,5)≤14`, `R(4,4)≤18`, and standalone LP upper bounds `R(3,6)≤19`, `R(3,7)≤25`, `R(3,8)≤31`, `R(3,9)≤37`, `R(3,10)≤45`, `R(3,11)≤52`, `R(4,5)≤30`.
- **Prime-Field Overshoot Projection (`R(5,5) ≥ 43`)**: `near_R_5_5_n43.json` has `E_R = 454`, degree histogram `{20: 14, 21: 10, 22: 19}`, 0 Red `K_5`, and 2 Blue `K_5`s `{6,9,10,14,15}` and `{9,10,14,15,18}`. Deleting any vertex in `{9,10,14,15}` yields 4 verified `(5,5,42)` witnesses across **2 non-isomorphic classes** (`R_5_5_n42_iso1.json`, `E_R = 434`; `R_5_5_n42_iso2.json`, `E_R = 433`).
- **Nearly Classical `R(K_4 - e, K_t)` (`t = 3..8`)**: Dual-verified witnesses for `t = 3..7` matching DS1 (`n = 6, 10, 15, 20, 27`) plus new Cycle 4 `7×5 = 35` pre-encoded CEGAR witness `J4_K8_n35.json` (`E_R = 195`, solved in `10.49s`), and `3×12 = 36` `UNSAT` in `9.01s`.
- **`(4+6)` Evolutionary Meta-Search**: Champion genome improved held-out benchmark solves from `3` to `5` and cut mean steps from `362.3` to `153.8` (`2.36×` speedup).
- **Certified Polycirculant `UNSAT` Theorems**: `28` distinct `(target, b×m)` pairs certified UNSAT via symmetry-broken CEGAR-SAT.

---

## 5. Native RTX 4060 CUDA PTX Engines (`gpu_ptx.py` & `book_gpu_ptx.py`)

- **Classical Batched Tabu + Elitist Basin Escape (`gpu_ptx.py`)**: Peak `12.79M` edge-delta evals/s on `K_43` (`11.70M/s` Cycle 1 average across 7 targets). Sharpened `R(4,6)` at `n = 34, 35, 36` to `6 (3,3)`, `15 (13,2)`, `25 (15,10)` conflicts.
- **Book PAWS/Breakout Local Search (`book_gpu_ptx.py`)**: `W = 2048` walkers, `0.83M` full top-64 steps/s. Solved benchmark `R(B_39, B_40) = 159` (`v = 79`) in `1.42s`; reached `excess = 2` on `n = 58` (`v = 115`) in `4.8s`; reached `excess = 5` on FrontierMath open #1 (`n = 64`, `75.3M` steps) and `excess = 4` on open #2 (`n = 65`, `73.2M` steps), where Phase-A Fourier margin (`G = -7.45 / -8.06` vs required `G > -4.0` and `#(R<0)=0`) explains the remaining barrier.

---

## 6. Complete Verified Certificate Inventory (27 Witness Files)

| Category | Filename | Claim | Order `n` | `E_R` / Structure | Verification |
| :--- | :--- | :--- | ---: | :--- | :--- |
| Book (Exact) | `certificates/books/R_B20_B22_eq_85.json` | **R(B_20, B_22) = 85** | 84 | 2-block m=42 | Lean 4 + 3-way Python |
| Book (Exact) | `certificates/books/R_B21_B23_eq_89.json` | **R(B_21, B_23) = 89** | 88 | 2-block m=44 | Lean 4 + 3-way Python |
| Book (Exact) | `certificates/books/R_B22_B24_eq_93.json` | **R(B_22, B_24) = 93** | 92 | 2-block m=46 | Lean 4 + 3-way Python |
| Book (Exact) | `certificates/books/B11_B11_n45.json` | **R(B_11, B_11) = 46** | 45 | Mathon srg(45,22,10,11) | Lean 4 + 3-way Python |
| Classical | `certificates/classical/R_3_10_n38.json` | `R(3,10) ≥ 39` | 38 | `E_R=168`, deg `7..9` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_3_10_n38_iso1.json` | `R(3,10) ≥ 39` | 38 | `E_R=168`, deg `7..9` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_3_11_n45.json` | `R(3,11) ≥ 46` | 45 | `E_R=225`, deg `10..10` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_3_11_n45_iso1.json` | `R(3,11) ≥ 46` | 45 | `E_R=225`, deg `10..10` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_3_3_n5.json` | `R(3,3) ≥ 6` | 5 | `E_R=5`, deg `2..2` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_3_4_n8.json` | `R(3,4) ≥ 9` | 8 | `E_R=12`, deg `3..3` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_3_5_n13.json` | `R(3,5) ≥ 14` | 13 | `E_R=26`, deg `4..4` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_3_6_n17.json` | `R(3,6) ≥ 18` | 17 | `E_R=40`, deg `4..5` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_3_7_n22.json` | `R(3,7) ≥ 23` | 22 | `E_R=66`, deg `6..6` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_3_9_n35.json` | `R(3,9) ≥ 36` | 35 | `E_R=140`, deg `8..8` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_4_4_n17.json` | `R(4,4) ≥ 18` | 17 | `E_R=68`, deg `8..8` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_4_5_n24.json` | `R(4,5) ≥ 25` | 24 | `E_R=120`, deg `10..10` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_4_6_n33.json` | `R(4,6) ≥ 34` | 33 | `E_R=220`, deg `13..14` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_5_5_n41.json` | `R(5,5) ≥ 42` | 41 | `E_R=410`, deg `20..20` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_5_5_n42.json` | `R(5,5) ≥ 43` | 42 | `E_R=434`, deg `19..22` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_5_5_n42_iso1.json` | `R(5,5) ≥ 43` | 42 | `E_R=434`, deg `19..22` | Bitmask + SAT (+Lean for n=42) |
| Classical | `certificates/classical/R_5_5_n42_iso2.json` | `R(5,5) ≥ 43` | 42 | `E_R=433`, deg `19..22` | Bitmask + SAT (+Lean for n=42) |
| Nearly Classical | `certificates/nearly_classical/J4_K3_n6.json` | `R(K_4-e, K_3) ≥ 7` | 6 | `E_R=6`, deg `2..2` | Bitmask + SAT (+Lean for n=35) |
| Nearly Classical | `certificates/nearly_classical/J4_K4_n10.json` | `R(K_4-e, K_4) ≥ 11` | 10 | `E_R=20`, deg `4..4` | Bitmask + SAT (+Lean for n=35) |
| Nearly Classical | `certificates/nearly_classical/J4_K5_n15.json` | `R(K_4-e, K_5) ≥ 16` | 15 | `E_R=40`, deg `5..6` | Bitmask + SAT (+Lean for n=35) |
| Nearly Classical | `certificates/nearly_classical/J4_K6_n20.json` | `R(K_4-e, K_6) ≥ 21` | 20 | `E_R=65`, deg `6..7` | Bitmask + SAT (+Lean for n=35) |
| Nearly Classical | `certificates/nearly_classical/J4_K7_n27.json` | `R(K_4-e, K_7) ≥ 28` | 27 | `E_R=126`, deg `9..10` | Bitmask + SAT (+Lean for n=35) |
| Nearly Classical | `certificates/nearly_classical/J4_K8_n35.json` | `R(K_4-e, K_8) ≥ 36` | 35 | `E_R=195`, deg `11..12` | Bitmask + SAT (+Lean for n=35) |

---

## 7. Priority Verification & Reproducibility

Full priority audit through November 26, 2026 confirmed that `R(B_20, B_22) = 85`, `R(B_21, B_23) = 89`, and `R(B_22, B_24) = 93` are genuinely new across DS1 Rev. #18, Lidický et al. 2025, Wesley 2024/2026, Dai & Lin `arXiv:2606.07214v2`, arXiv API, and Zenodo API.

```bash
cd lean && lake build && lake env lean CheckAxioms.lean
python scripts/verify_all.py
PYTHONPATH=src pytest tests/test_ramsey_lab.py -v
```
