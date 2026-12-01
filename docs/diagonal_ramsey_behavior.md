# Anatomy, Phase Transitions, Arithmetic Resonance, and Pure-Kernel Lean 4 Proofs of Classical Diagonal Ramsey Numbers R(n, n)

> Companion to the 5-page publication PDF [`diagonal_ramsey_behavior.pdf`](diagonal_ramsey_behavior.pdf). Every table, statistical correlation, multiplicity curve, and Lean 4 axiom output below is generated live from `certificates/summaries/*.json` and `lean/AXIOMS.txt`.

## Executive Summary of Findings

1. **The Even–Odd Paley–Taylor Staircase (k = 3..12):** Every world-record lower bound from `R(6,6) ≥ 102` through `R(11,11) ≥ 1597` alternates between **Paley graphs `P(p)`** at lucky primes `p ≡ 1 (mod 4)` (`101, 281, 797`) and **Mathon's 1987 Taylor antipodal 2-cover `T(P(p))`** of order `2(p+1)` (`204, 564, 1596`). This completely explains the alternating `1.38×–1.41×` vs. `2.00×–2.01×` step oscillation. While Paley/Taylor graphs beat the exact finite-N Lovász Local Lemma by **6.4×–9.7×** across `k = 6..11`, `LB^(1/k)` peaks at `2.1616` (`k = 6`) and declines to `1.8529` (`k = 12`). On the upper side, GNNW's asymptotic `3.7992^k` bound crosses below the exact Erdős–Szekeres binomial `C(2k-2, k-1)` only at **`k* = 81`**.
2. **Exact Gaussian-Integer Phase Law (`p = x² + 4y²`):** Across all **80 primes `p ≡ 1 (mod 4) ≤ 1000` (0 mismatches)**, the common neighborhood `CN = N(0) ∩ N(1)` of `P(p)` obeys the exact identity `64 · e(CN) = (p - 9)² - 16y² = (p - 9)² - 4p + 4x²`, giving exact book Blue density boost `δ_book(P(p)) = (4p - 18 - 2x²) / ((p-5)(p-9)) ≈ (4 - 2x²/p)/p` (verified `78/78` for `17 ≤ p ≤ 1000`). Across all 98 primes `50 ≤ p ≤ 1300`, `x²/p` strongly predicts clique deficit `ω(P(p)) - E_ER[ω]` (**`r = +0.4666`, `t = +5.17`, `p = 2.36e-07`**). Validated out-of-sample on unseen primes `1301 ≤ p ≤ 1900`: low-`|x|/√p ≤ 0.25` primes average **`-3.583`** (all `ω ∈ {12, 13}`, including `P(1493)` with `ω = 12`) vs. high-`|x|/√p ≥ 0.90` averaging **`-2.349`** (three hitting `ω = 15`) — a **`+1.235`-vertex** out-of-sample separation.
3. **Anti-Clumping Cascade, Ma–Shen–Xie Diagonal Obstruction & CGMS Book Duality:** Extremal diagonal Ramsey graphs maintain Goodman-locked `ρ₃`, steep higher-clique suppression (`ρ₄ = 0.663` in `G₄₂`, `ρ₅ = 0.470` in `P(101)`), and strictly positive **Blue density boost inside Red books** (`+0.0852` exact all-434-edge mean / up to `+0.1667` max in `G₄₂`, `+0.0435` in `P(101)`, `+0.0141` in `P(281)`). By contrast, Ma–Shen–Xie random sphere graphs at the diagonal `t = 0` suffer severe positive clumping (`ρ₅ = 6.69` on `S²`, still `1.17` on `S⁴⁹`, negative Blue boost `-0.311` to `-0.069`), quantitatively explaining why spherical correlation breaks Erdős for `C > 1` yet fails at `C = 1`.
4. **Crystalline Freezing, Glassy Pseudo-Paley Traps & First-Order Multiplicity Cliffs:**
   - In `R(4,4)`, free-edge mobility drops `27.8% → 14.7% → 6.0% → 0.00%` at `N = 16, 17`. Exact MaxSAT proves `P(17) → 18` forces `≥ 12` new `K₄`'s, while GPU search attains exact `M(4, 18) = 9` (Exoo 1988; Piwakowski–Radziszowski 2001) — proving non-hereditary optimal multiplicity.
   - In `R(5,5)`, random-init tabu plunges within 65 flips into a **flat pseudo-Paley glassy trap** (`||S||/√N = 1.468`, `cVar = 0.168`, stalled at `E = 99–107`), whereas true `E = 0` `(5,5,42)`-crystals inhabit a **symmetry-broken higher-spectrum basin** (`||S||/√N = 1.860`, `cVar = 0.347`, residual mobility `0.41%` = 3–4 flippable edges out of 861). All 6 distinct `G₄₂` graphs tested hit exact MaxSAT 1-vertex extension floor `min_new_K₅ = 2` (matching `G₄₃`'s single Blue `K₆ - e` defect), followed by a **27× first-order multiplicity cliff** from `M(5,43) ≤ 2` to `M(5,44) ≤ 54` (`105, 178, ...` as the crystal melts).
5. **Pure-Kernel Lean 4.35.0 Formalization (9,203 lines across 10 modules, zero Mathlib, zero `sorry`, zero `native_decide`):** Formally proves Goodman's exact multiplicity theorem for all `N`, general 1D Euler-criterion `PaleyField`, Mathon's 1987 Paley–Taylor doubling theorem (`paleyTaylor_ramseyFree`), the complete classical diagonal record chain **`R(3,3) = 6`, `R(4,4) ≥ 18`, `R(5,5) ≥ 43`, `R(6,6) ≥ 102`, `R(7,7) ≥ 205`, `R(8,8) ≥ 282`, `R(9,9) ≥ 565`** (up to 564 vertices), plus 6 switching theorems (`SwitchingTheory.lean`), all 22 theorems depending solely on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 1. Growth-Rate Anatomy Table (k = 3..12)

| k | DS1 LB | DS1 UB | ES UB | UB/LB | LB Step | LB^(1/k) | UB^(1/k) | Exact LLL | LB/LLL | Source |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 3 | 6 | 6 | 6 | 1.00× | — | 1.8171 | 1.8171 | 4 | 1.50× | P(5) / exact |
| 4 | 18 | 18 | 20 | 1.00× | 3.00× | 2.0598 | 2.0598 | 6 | 3.00× | P(17) / exact |
| 5 | 43 | 46 | 70 | 1.07× | 2.39× | 2.1217 | 2.1506 | 10 | 4.30× | Exoo 1989 / Angeltveit-McKay 2024 |
| 6 | 102 | 160 | 252 | 1.57× | 2.37× | 2.1616 | 2.3300 | 16 | 6.38× | Kalbfleisch 1966 P(101) / Angeltveit-McKay 2023 |
| 7 | 205 | 540 | 924 | 2.63× | 2.01× | 2.1392 | 2.4566 | 26 | 7.88× | Mathon 1987 T(P(101)) / DS1 Rev #18 |
| 8 | 282 | 1,518 | 3,432 | 5.38× | 1.38× | 2.0243 | 2.4984 | 42 | 6.71× | Burling-Reyner 1972 P(281) / DS1 Rev #18 |
| 9 | 565 | 4,956 | 12,870 | 8.77× | 2.00× | 2.0220 | 2.5738 | 66 | 8.56× | Mathon 1987 T(P(281)) / DS1 Rev #18 |
| 10 | 798 | 23,556 | 48,620 | 29.52× | 1.41× | 1.9507 | 2.7366 | 105 | 7.60× | Mathon 1987 P(797) / DS1 Rev #18 |
| 11 | 1597 | 86,862 | 184,756 | 54.39× | 2.00× | 1.9553 | 2.8118 | 165 | 9.68× | Mathon 1987 T(P(797)) / ES recursion |
| 12 | 1638 | 326,452 | 705,432 | 199.30× | 1.03× | 1.8529 | 2.8806 | 257 | 6.37× | DS1 / ES recursion |

## 2. Structural & Book-Algorithm Anatomy (Canonical Witnesses vs. Baselines)

| Graph / Ensemble | N | `||S||/√N` | `dVar` | `cVar` | `ρ₃` | `ρ₄` | `ρ₅` | Book Blue Boost |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| P(5) [R(3,3)=6] | 5 | 1.0000 | 0.000 | 0.000 | 0.0000 | 0.0000 | 0.0000 | +0.5000 |
| P(17) [R(4,4)=18] | 17 | 1.0000 | 0.000 | 0.000 | 0.8000 | 0.0000 | 0.0000 | +0.5000 |
| G42_iso1 [R(5,5)>=43] | 42 | 1.8605 | 0.082 | 0.345 | 0.9314 | 0.6627 | 0.0000 | +0.0852 |
| G42_iso2 [R(5,5)>=43] | 42 | 1.8593 | 0.097 | 0.349 | 0.9324 | 0.6664 | 0.0000 | +0.0837 |
| G43_near [E=2] | 43 | 1.8390 | 0.072 | 0.329 | 0.9322 | 0.6654 | 0.0011 | +0.0846 |
| P(101) [R(6,6)>=102] | 101 | 1.0000 | 0.000 | 0.000 | 0.9697 | 0.8312 | 0.4701 | +0.0435 |
| T(P(101)) [R(7,7)>=205] | 204 | 1.4773 | 0.000 | 0.000 | 0.9852 | 0.9411 | 0.7905 | +0.0102 |
| P(281) [R(8,8)>=282] | 281 | 1.0000 | 0.000 | 0.000 | 0.9892 | 0.9407 | 0.8093 | +0.0141 |
| T(P(281)) [R(9,9)>=565] | 564 | 1.4538 | 0.000 | 0.000 | 0.9947 | 0.9787 | — | +0.0036 |
| P(797) [R(10,10)>=798] | 797 | 1.0000 | 0.000 | 0.000 | 0.9962 | 0.9794 | — | +0.0047 |
| *ER(101, 1/2) [10-run mean]* | 101 | 1.9406 | 1.055 | 1.013 | 1.0020 | 1.0070 | 1.0137 | +0.0008 |
| *Sphere(101, S^2, t=0)* | 101 | 5.9768 | 1.245 | 3.298 | 1.0090 | 1.6766 | 6.6901 | -0.3110 |
| *Sphere(101, S^9, t=0)* | 101 | 3.8177 | 0.864 | 1.491 | 0.9962 | 1.1134 | 2.0296 | -0.1561 |
| *Sphere(101, S^49, t=0)* | 101 | 2.7640 | 0.913 | 1.050 | 0.9978 | 1.0139 | 1.1703 | -0.0686 |

## 3. Crystalline vs. Glassy Multiplicity Scaling M(5, N) (N = 42..48)

| N | Crystal `M(5,N)` UB | Glassy Trap UB | Crystal Gain | `E_ER[K₅]` | `M / E_ER` | `||S||/√N` | `cVar` | `ρ₄` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 42 | **0** (0R, 0B) | 107 | — | 1,661.5 | 0.00000 | 1.8599 | 0.3471 | 0.6645 |
| 43 | **2** (0R, 2B) | 158 | 79.00× | 1,880.1 | 0.00106 | 1.8390 | 0.3287 | 0.6654 |
| 44 | **54** (19R, 35B) | 181 | 3.35× | 2,121.1 | 0.02546 | 1.8133 | 0.3279 | 0.6666 |
| 45 | **105** (52R, 53B) | 249 | 2.37× | 2,386.2 | 0.04400 | 1.7376 | 0.3022 | 0.6690 |
| 46 | **178** (85R, 93B) | 290 | 1.63× | 2,677.2 | 0.06649 | 1.6996 | 0.2781 | 0.6734 |
| 47 | **262** (137R, 125B) | 385 | 1.47× | 2,996.0 | 0.08745 | 1.6626 | 0.2617 | 0.6773 |
| 48 | **354** (185R, 169B) | 467 | 1.32× | 3,344.3 | 0.10585 | 1.6348 | 0.2374 | 0.6817 |

## 4. Verbatim Lean 4.35.0 Axiom Audit (`lean/AXIOMS.txt`)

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

## 5. Repository Artifact Index & Reproducibility

Every quantitative result, figure, statistical test, and formal theorem is deterministically reproducible (`scripts/verify_all.py`: 27/27 certificates; `scripts/audit_from_scratch.py`: 0 discrepancies; `pytest tests/test_ramsey_lab.py`: 21/21 passed; Lean 4.35.0 fresh kernel check: 22/22 theorems, zero `sorry`, zero `native_decide`):

| Component | Artifact / Module Path | Primary Output / Scope |
|---|---|---|
| Growth & CGMS Upper Bounds | `scripts/asymptotic_upper_bounds.py`, `certificates/summaries/asymptotic_upper_bounds.json` | DS1 vs. ES/LLL table (`k=3..12`), GNNW crossover `k*=81`, 3-step book+degree shrinkage |
| Extremal & Sphere Anatomy | `scripts/diagonal_anatomy.py`, `certificates/summaries/diagonal_anatomy.json` | `||S||/√N`, `dVar/cVar`, `ρ₃..ρ₅`, Blue book boost across `P(5)..P(797)`, `G₄₂/G₄₃`, `ER`, Ma–Shen–Xie `S^(d-1)` |
| Paley Survey & `F_p²` Sweeps | `scripts/cyclotomic_paley_sweep.py`, `certificates/summaries/cyclotomic_paley_sweep.json` | Exact `ω(P(p))` for all 104 primes `p ≤ 1300` (+`P(125)`), 28 `F_p²` Peisert/cyclotomics, 119 SC `F_p` graphs |
| Gaussian Phase & Out-of-Sample | `scripts/gaussian_k4_and_balanced_sweep.py`, `scripts/paley_predictor_and_circulant_probe.py` | Exact EPS identity (80/80 primes), `r=+0.4666` (`p=2.36e-07`), out-of-sample `1301 ≤ p ≤ 1900` (`+1.235` gap), 45 balanced cyclotomics |
| Freezing, Glassy Trap & `M(k,N)` | `scripts/phase_transition_multiplicity.py`, `scripts/r55_crystal_phase.py` | `R(4,4)`/`R(5,5)` mobility, `RC2` floors (`P(17)→18 ≥ 12`, `G₄₂→43 = 2`), `CaDiCaL` `P(101)→102` UNSAT, exact `M(4,18) = 9`, `M(5,42..48)` cliff |
| Pure-Kernel Lean 4 Theory | `lean/RamseyProofs/DiagonalTheory.lean` (1,006 lines) | Exact Goodman multiplicity (all `N`), 1D Euler `PaleyField`, affine CN reduction, Mathon's 1987 Paley–Taylor doubling theorem |
| Pure-Kernel Lean 4 Witnesses | `lean/RamseyProofs/DiagonalWitnesses.lean` (3,710 lines), `scripts/gen_lean_diagonal.py` | Pure-kernel record chain `R(3,3)=6` through `R(9,9)≥565` (up to 564 vertices; 22/22 clean axioms) |
