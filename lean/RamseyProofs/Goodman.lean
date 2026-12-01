/-
  RamseyProofs.Goodman
  Exact integer Goodman triangle identity, local inclusion-exclusion, and
  extremal characterization theorems:
    1. `R_B11_B11_le_46`: Every 2-coloring of `K_46` has a monochromatic `B_11`.
    2. `nm2_forces_srg`: Any `(B_{n-2}, B_n)`-free 2-coloring of `K_{4n-3}`
       must be a `(2n-2)`-regular strongly regular graph with parameters
       `λ = n - 3`, `μ = n`, satisfying `A^2 + 3A - (n-2)I = nJ`.
-/
import RamseyProofs.Basic

namespace RamseyProofs

/-- Indicator `{0, 1}` of a Red edge `(u, v)` in `G`. -/
def redInd {N : Nat} (G : SimpleGraph N) (u v : Fin N) : Int :=
  if G.adj u v then 1 else 0

/-- Indicator `{0, 1}` of a Blue edge `(u, v)` in `G.compl`. -/
def blueInd {N : Nat} (G : SimpleGraph N) (u v : Fin N) : Int :=
  if G.compl.adj u v then 1 else 0

/-- Red degree of vertex `u` in `G` (as `Int`). -/
def redDeg {N : Nat} (G : SimpleGraph N) (u : Fin N) : Int :=
  finSum (fun v => redInd G u v)

/-- Blue degree of vertex `u` in `G` (as `Int`). -/
def blueDeg {N : Nat} (G : SimpleGraph N) (u : Fin N) : Int :=
  finSum (fun v => blueInd G u v)

/-- Common Red neighbors of `u` and `v` (as `Int`). -/
def redCN {N : Nat} (G : SimpleGraph N) (u v : Fin N) : Int :=
  finSum (fun w => redInd G u w * redInd G v w)

/-- Common Blue neighbors of `u` and `v` (as `Int`). -/
def blueCN {N : Nat} (G : SimpleGraph N) (u v : Fin N) : Int :=
  finSum (fun w => blueInd G u w * blueInd G v w)

theorem redInd_symm {N : Nat} (G : SimpleGraph N) (u v : Fin N) :
    redInd G u v = redInd G v u := by
  simp [redInd, G.symm u v]

theorem blueInd_symm {N : Nat} (G : SimpleGraph N) (u v : Fin N) :
    blueInd G u v = blueInd G v u := by
  simp [blueInd, G.compl.symm u v]

theorem redInd_self {N : Nat} (G : SimpleGraph N) (u : Fin N) :
    redInd G u u = 0 := by
  simp [redInd, G.loopless u]

theorem blueInd_self {N : Nat} (G : SimpleGraph N) (u : Fin N) :
    blueInd G u u = 0 := by
  simp [blueInd, G.compl.loopless u]

theorem redInd_add_blueInd {N : Nat} (G : SimpleGraph N) (u v : Fin N) :
    redInd G u v + blueInd G u v = if u = v then 0 else 1 := by
  unfold redInd blueInd SimpleGraph.compl
  by_cases huv : u = v
  · subst huv; simp [G.loopless u]
  · cases h : G.adj u v <;> simp [huv, h]

theorem redInd_mul_blueInd {N : Nat} (G : SimpleGraph N) (u v : Fin N) :
    redInd G u v * blueInd G u v = 0 := by
  unfold redInd blueInd SimpleGraph.compl
  by_cases huv : u = v
  · subst huv; simp [G.loopless u]
  · cases h : G.adj u v <;> simp [huv, h]

theorem redDeg_add_blueDeg {N : Nat} (G : SimpleGraph N) (u : Fin N) :
    redDeg G u + blueDeg G u = (N : Int) - 1 := by
  unfold redDeg blueDeg
  rw [← finSum_add]
  have h1 : finSum (fun v : Fin N => redInd G u v + blueInd G u v) =
      finSum (fun v : Fin N => (1 : Int) - (if u = v then 1 else 0)) := by
    apply finSum_congr
    intro v
    rw [redInd_add_blueInd]
    split <;> omega
  rw [h1, finSum_sub, finSum_const, finSum_ite_eq_symm u (fun _ => (1 : Int))]
  omega

theorem redCN_eq_commonNeighbors {N : Nat} (G : SimpleGraph N) (u v : Fin N) :
    redCN G u v = (commonNeighbors G u v : Int) := by
  unfold redCN commonNeighbors
  rw [finSumNat_toInt]
  apply finSum_congr
  intro w
  unfold redInd
  cases G.adj u w <;> cases G.adj v w <;> simp

theorem blueCN_eq_commonNeighbors {N : Nat} (G : SimpleGraph N) (u v : Fin N) :
    blueCN G u v = (commonNeighbors G.compl u v : Int) := by
  unfold blueCN commonNeighbors
  rw [finSumNat_toInt]
  apply finSum_congr
  intro w
  unfold blueInd
  cases G.compl.adj u w <;> cases G.compl.adj v w <;> simp

/-- Pointwise boolean identity for Goodman's theorem on any ordered triple `(u, v, w)`. -/
theorem goodman_pointwise {N : Nat} (G : SimpleGraph N) (u v w : Fin N) :
    2 * (redInd G u v * redInd G u w * redInd G v w +
         blueInd G u v * blueInd G u w * blueInd G v w) +
    (redInd G u v * blueInd G u w + blueInd G u v * redInd G u w +
     redInd G v u * blueInd G v w + blueInd G v u * redInd G v w +
     redInd G w u * blueInd G w v + blueInd G w u * redInd G w v) =
    if u ≠ v ∧ u ≠ w ∧ v ≠ w then 2 else 0 := by
  by_cases huv : u = v
  · subst huv
    simp [redInd_self, blueInd_self, redInd_symm G u w, blueInd_symm G u w]
    have h1 := redInd_mul_blueInd G w u
    have h2 : blueInd G w u * redInd G w u = 0 := by rw [Int.mul_comm]; exact h1
    omega
  · by_cases huw : u = w
    · subst huw
      simp [huv, redInd_self, blueInd_self, redInd_symm G u v, blueInd_symm G u v]
      have h1 := redInd_mul_blueInd G v u
      have h2 : blueInd G v u * redInd G v u = 0 := by rw [Int.mul_comm]; exact h1
      omega
    · by_cases hvw : v = w
      · subst hvw
        simp [huv, redInd_self, blueInd_self]
        have h1 := redInd_mul_blueInd G u v
        have h2 : blueInd G u v * redInd G u v = 0 := by rw [Int.mul_comm]; exact h1
        omega
      · simp only [huv, huw, hvw, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hba1 : blueInd G u v = 1 - redInd G u v := by
          have := redInd_add_blueInd G u v; simp [huv] at this; omega
        have hba2 : blueInd G u w = 1 - redInd G u w := by
          have := redInd_add_blueInd G u w; simp [huw] at this; omega
        have hba3 : blueInd G v w = 1 - redInd G v w := by
          have := redInd_add_blueInd G v w; simp [hvw] at this; omega
        rw [redInd_symm G v u, blueInd_symm G v u,
            redInd_symm G w u, blueInd_symm G w u,
            redInd_symm G w v, blueInd_symm G w v,
            hba1, hba2, hba3]
        unfold redInd
        cases G.adj u v <;> cases G.adj u w <;> cases G.adj v w <;> decide

/-- Number of ordered distinct triples in `Fin N` is `N * (N - 1) * (N - 2)`. -/
theorem finSum_distinct_triples (N : Nat) :
    finSum (fun u : Fin N => finSum (fun v : Fin N => finSum (fun w : Fin N =>
      if u ≠ v ∧ u ≠ w ∧ v ≠ w then (1 : Int) else 0))) =
    (N : Int) * ((N : Int) - 1) * ((N : Int) - 2) := by
  have hinner : ∀ u v : Fin N,
      finSum (fun w : Fin N => if u ≠ v ∧ u ≠ w ∧ v ≠ w then (1 : Int) else 0) =
        if u = v then 0 else (N : Int) - 2 := by
    intro u v
    by_cases huv : u = v
    · simp [huv, finSum_zero]
    · simp only [huv, ↓reduceIte]
      have hrew : ∀ w : Fin N,
          (if u ≠ v ∧ u ≠ w ∧ v ≠ w then (1 : Int) else 0) =
            1 - (if u = w then 1 else 0) - (if v = w then 1 else 0) := by
        intro w
        by_cases huw : u = w <;> by_cases hvw : v = w
        · exfalso; exact huv (huw.trans hvw.symm)
        · simp [huw, hvw]
        · simp [huw, hvw]
        · simp [huv, huw, hvw]
      rw [finSum_congr hrew, finSum_sub, finSum_sub, finSum_const,
          finSum_ite_eq_symm u (fun _ => (1 : Int)),
          finSum_ite_eq_symm v (fun _ => (1 : Int))]
      omega
  have hmid : ∀ u : Fin N,
      finSum (fun v : Fin N => finSum (fun w : Fin N =>
        if u ≠ v ∧ u ≠ w ∧ v ≠ w then (1 : Int) else 0)) =
      ((N : Int) - 1) * ((N : Int) - 2) := by
    intro u
    rw [finSum_congr (fun v => hinner u v)]
    have hrew : ∀ v : Fin N,
        (if u = v then (0 : Int) else (N : Int) - 2) =
          ((N : Int) - 2) - (if u = v then (N : Int) - 2 else 0) := by
      intro v; split <;> omega
    rw [finSum_congr hrew, finSum_sub, finSum_const, finSum_ite_eq_symm u (fun _ => (N : Int) - 2)]
    grind
  rw [finSum_congr hmid, finSum_const]
  grind

/-- Exact integer Goodman triangle identity for every finite simple graph `G`. -/
theorem goodman_identity {N : Nat} (G : SimpleGraph N) :
    finSum (fun u => finSum (fun v => redInd G u v * redCN G u v)) +
    finSum (fun u => finSum (fun v => blueInd G u v * blueCN G u v)) +
    3 * finSum (fun u => redDeg G u * blueDeg G u) =
    (N : Int) * ((N : Int) - 1) * ((N : Int) - 2) := by
  -- Sum the pointwise identity over all (u, v, w)
  have hsum := finSum_congr (fun u : Fin N =>
    finSum_congr (fun v : Fin N =>
      finSum_congr (fun w : Fin N => goodman_pointwise G u v w)))
  -- Simplify RHS = 2 * N * (N-1) * (N-2)
  have hrhs : finSum (fun u : Fin N => finSum (fun v : Fin N => finSum (fun w : Fin N =>
      if u ≠ v ∧ u ≠ w ∧ v ≠ w then (2 : Int) else 0))) =
      2 * ((N : Int) * ((N : Int) - 1) * ((N : Int) - 2)) := by
    have h2 : ∀ u v w : Fin N,
        (if u ≠ v ∧ u ≠ w ∧ v ≠ w then (2 : Int) else 0) =
          2 * (if u ≠ v ∧ u ≠ w ∧ v ≠ w then (1 : Int) else 0) := by
      intro u v w; split <;> omega
    rw [finSum_congr (fun u => finSum_congr (fun v => finSum_congr (fun w => h2 u v w)))]
    simp only [finSum_mul_left]
    rw [finSum_distinct_triples]
  -- Helper: ∑_{u,v,w} f u v * g u w = ∑_u (∑_v f u v) * (∑_w g u w)
  have hprod_u : ∀ (f g : Fin N → Fin N → Int),
      finSum (fun u => finSum (fun v => finSum (fun w => f u v * g u w))) =
        finSum (fun u => finSum (fun v => f u v) * finSum (fun w => g u w)) := by
    intro f g
    apply finSum_congr; intro u
    have h1 : ∀ v : Fin N, finSum (fun w => f u v * g u w) = f u v * finSum (fun w => g u w) :=
      fun v => finSum_mul_left (f u v) (fun w => g u w)
    rw [finSum_congr h1, finSum_mul_right]
  have hS_ab : finSum (fun u => finSum (fun v => finSum (fun w => redInd G u v * blueInd G u w))) =
      finSum (fun u => redDeg G u * blueDeg G u) := by
    rw [hprod_u]; rfl
  have hS_ba : finSum (fun u => finSum (fun v => finSum (fun w => blueInd G u v * redInd G u w))) =
      finSum (fun u => redDeg G u * blueDeg G u) := by
    rw [hprod_u]
    apply finSum_congr; intro u; exact Int.mul_comm _ _
  have hS_vab : finSum (fun u => finSum (fun v => finSum (fun w => redInd G v u * blueInd G v w))) =
      finSum (fun u => redDeg G u * blueDeg G u) := by
    rw [finSum_comm]
    exact hS_ab
  have hS_vba : finSum (fun u => finSum (fun v => finSum (fun w => blueInd G v u * redInd G v w))) =
      finSum (fun u => redDeg G u * blueDeg G u) := by
    rw [finSum_comm]
    exact hS_ba
  have hS_wab : finSum (fun u => finSum (fun v => finSum (fun w => redInd G w u * blueInd G w v))) =
      finSum (fun u => redDeg G u * blueDeg G u) := by
    have hstep1 : finSum (fun u => finSum (fun v => finSum (fun w => redInd G w u * blueInd G w v))) =
        finSum (fun u => finSum (fun w => finSum (fun v => redInd G w u * blueInd G w v))) :=
      finSum_congr (fun u => finSum_comm _)
    rw [hstep1, finSum_comm]
    exact hS_ab
  have hS_wba : finSum (fun u => finSum (fun v => finSum (fun w => blueInd G w u * redInd G w v))) =
      finSum (fun u => redDeg G u * blueDeg G u) := by
    have hstep1 : finSum (fun u => finSum (fun v => finSum (fun w => blueInd G w u * redInd G w v))) =
        finSum (fun u => finSum (fun w => finSum (fun v => blueInd G w u * redInd G w v))) :=
      finSum_congr (fun u => finSum_comm _)
    rw [hstep1, finSum_comm]
    exact hS_ba
  have hTR : finSum (fun u => finSum (fun v => finSum (fun w => redInd G u v * redInd G u w * redInd G v w))) =
      finSum (fun u => finSum (fun v => redInd G u v * redCN G u v)) := by
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    unfold redCN
    rw [← finSum_mul_left]
    apply finSum_congr; intro w; grind
  have hTB : finSum (fun u => finSum (fun v => finSum (fun w => blueInd G u v * blueInd G u w * blueInd G v w))) =
      finSum (fun u => finSum (fun v => blueInd G u v * blueCN G u v)) := by
    apply finSum_congr; intro u
    apply finSum_congr; intro v
    unfold blueCN
    rw [← finSum_mul_left]
    apply finSum_congr; intro w; grind
  -- Expand LHS of hsum cleanly without firing finSum_mul_left inside products
  simp only [finSum_add] at hsum
  have h2_pull :
      finSum (fun u : Fin N => finSum (fun v : Fin N => finSum (fun w : Fin N =>
        2 * (redInd G u v * redInd G u w * redInd G v w +
             blueInd G u v * blueInd G u w * blueInd G v w)))) =
      2 * (finSum (fun u : Fin N => finSum (fun v : Fin N => redInd G u v * redCN G u v)) +
           finSum (fun u : Fin N => finSum (fun v : Fin N => blueInd G u v * blueCN G u v))) := by
    simp only [finSum_mul_left, finSum_add]
    rw [hTR, hTB]
  rw [hrhs, h2_pull, hS_ab, hS_ba, hS_vab, hS_vba, hS_wab, hS_wba] at hsum
  omega

/-- Local inclusion-exclusion for Blue vs Red common neighbors on any Blue edge `(u, v)`. -/
theorem blueCN_of_blue_edge {N : Nat} (G : SimpleGraph N) {u v : Fin N}
    (huv : G.compl.adj u v = true) :
    blueCN G u v = (N : Int) - 2 - redDeg G u - redDeg G v + redCN G u v := by
  have hne : u ≠ v := by
    intro h; subst h; simp [G.compl.loopless u] at huv
  have hred0 : G.adj u v = false := by
    unfold SimpleGraph.compl at huv
    simp [hne] at huv
    exact huv
  have hred0' : G.adj v u = false := by rw [G.symm]; exact hred0
  have hpt : ∀ w : Fin N,
      blueInd G u w * blueInd G v w =
        1 - (if u = w then 1 else 0) - (if v = w then 1 else 0) -
        redInd G u w - redInd G v w + redInd G u w * redInd G v w := by
    intro w
    by_cases huw : u = w
    · subst huw; simp [blueInd_self, redInd, hred0', G.loopless u, hne.symm]
    · by_cases hvw : v = w
      · subst hvw; simp [blueInd_self, redInd, hred0, G.loopless v, hne]
      · have h1 : blueInd G u w = 1 - redInd G u w := by
          have := redInd_add_blueInd G u w; simp [huw] at this; omega
        have h2 : blueInd G v w = 1 - redInd G v w := by
          have := redInd_add_blueInd G v w; simp [hvw] at this; omega
        simp only [huw, hvw, ↓reduceIte, h1, h2]
        grind
  unfold blueCN redDeg redCN
  rw [finSum_congr hpt, finSum_add, finSum_sub, finSum_sub, finSum_sub, finSum_sub,
      finSum_const,
      finSum_ite_eq_symm u (fun _ => (1 : Int)),
      finSum_ite_eq_symm v (fun _ => (1 : Int))]
  have hu : finSum (redInd G u) = finSum (fun w => redInd G u w) := rfl
  have hv : finSum (redInd G v) = finSum (fun w => redInd G v w) := rfl
  omega

/-- Upper bound `R(B_11, B_11) ≤ 46`: every 2-coloring of `K_46` has a monochromatic `B_11`. -/
theorem R_B11_B11_le_46 : ∀ G : SimpleGraph 46, ¬ BookRamseyFree G 11 11 := by
  intro G ⟨hR, hB⟩
  have hred_le : ∀ u v : Fin 46, redInd G u v * redCN G u v ≤ 10 * redInd G u v := by
    intro u v
    by_cases huv : G.adj u v = true
    · have hlt : commonNeighbors G u v < 11 :=
        Nat.lt_of_not_ge (fun hge => hR ⟨u, v, huv, hge⟩)
      have hcn : redCN G u v ≤ 10 := by rw [redCN_eq_commonNeighbors]; omega
      simp only [redInd, huv, ↓reduceIte]
      omega
    · have hf : G.adj u v = false := Bool.eq_false_iff.mpr huv
      simp [redInd, hf]
  have hblue_le : ∀ u v : Fin 46, blueInd G u v * blueCN G u v ≤ 10 * blueInd G u v := by
    intro u v
    by_cases huv : G.compl.adj u v = true
    · have hlt : commonNeighbors G.compl u v < 11 :=
        Nat.lt_of_not_ge (fun hge => hB ⟨u, v, huv, hge⟩)
      have hcn : blueCN G u v ≤ 10 := by rw [blueCN_eq_commonNeighbors]; omega
      simp only [blueInd, huv, ↓reduceIte]
      omega
    · have hf : G.compl.adj u v = false := Bool.eq_false_iff.mpr huv
      simp [blueInd, hf]
  have hTR_le : finSum (fun u => finSum (fun v => redInd G u v * redCN G u v)) ≤
      10 * finSum (fun u => redDeg G u) := by
    have h1 := finSum_le (fun u => finSum_le (fun v => hred_le u v))
    simp only [finSum_mul_left] at h1
    exact h1
  have hTB_le : finSum (fun u => finSum (fun v => blueInd G u v * blueCN G u v)) ≤
      10 * finSum (fun u => blueDeg G u) := by
    have h1 := finSum_le (fun u => finSum_le (fun v => hblue_le u v))
    simp only [finSum_mul_left] at h1
    exact h1
  have hdeg_sum : finSum (fun u : Fin 46 => redDeg G u) + finSum (fun u : Fin 46 => blueDeg G u) =
      46 * 45 := by
    rw [← finSum_add, finSum_congr (fun u => redDeg_add_blueDeg G u), finSum_const]
    omega
  have hdeg_prod_le : ∀ u : Fin 46, redDeg G u * blueDeg G u ≤ 506 := by
    intro u
    have hsum := redDeg_add_blueDeg G u
    have hbd : blueDeg G u = 45 - redDeg G u := by omega
    rw [hbd]
    -- `d * (45 - d) ≤ 22 * 23 = 506` for every integer `d`
    have hsq : (2 * redDeg G u - 45) * (2 * redDeg G u - 45) ≥ 1 := by
      have hodd : 2 * redDeg G u - 45 ≠ 0 := by omega
      have hpos : (2 * redDeg G u - 45) * (2 * redDeg G u - 45) > 0 := by
        by_cases hp : 2 * redDeg G u - 45 > 0
        · exact Int.mul_pos hp hp
        · have hn : -(2 * redDeg G u - 45) > 0 := by omega
          have := Int.mul_pos hn hn
          grind
      omega
    grind
  have hprod_sum_le : finSum (fun u : Fin 46 => redDeg G u * blueDeg G u) ≤ 46 * 506 := by
    have h1 := finSum_le hdeg_prod_le
    rw [finSum_const] at h1
    exact h1
  have hgood := goodman_identity G
  omega

/-- Extremal Goodman characterization for `R(B_{n-2}, B_n)` at order `N = 4n - 3`:
    Any `(B_{n-2}, B_n)`-free 2-coloring of `K_{4n-3}` (`n ≥ 3`) is forced to be
    a strongly regular graph `srg(4n-3, 2n-2, n-3, n)`! -/
theorem nm2_forces_srg {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph (4 * n - 3))
    (hfree : BookRamseyFree G (n - 2) n) :
    (∀ u : Fin (4 * n - 3), redDeg G u = 2 * (n : Int) - 2) ∧
    (∀ u v : Fin (4 * n - 3), G.adj u v = true → redCN G u v = (n : Int) - 3) ∧
    (∀ u v : Fin (4 * n - 3), G.compl.adj u v = true → redCN G u v = (n : Int)) := by
  obtain ⟨hR, hB⟩ := hfree
  let N : Nat := 4 * n - 3
  have hN : (N : Int) = 4 * (n : Int) - 3 := by omega
  have hred_le : ∀ u v : Fin N, redInd G u v * redCN G u v ≤ ((n : Int) - 3) * redInd G u v := by
    intro u v
    by_cases huv : G.adj u v = true
    · have hlt : commonNeighbors G u v < n - 2 :=
        Nat.lt_of_not_ge (fun hge => hR ⟨u, v, huv, hge⟩)
      have hcn : redCN G u v ≤ (n : Int) - 3 := by rw [redCN_eq_commonNeighbors]; omega
      simp only [redInd, huv, ↓reduceIte]; omega
    · have hf : G.adj u v = false := Bool.eq_false_iff.mpr huv
      simp [redInd, hf]
  have hblue_le : ∀ u v : Fin N, blueInd G u v * blueCN G u v ≤ ((n : Int) - 1) * blueInd G u v := by
    intro u v
    by_cases huv : G.compl.adj u v = true
    · have hlt : commonNeighbors G.compl u v < n :=
        Nat.lt_of_not_ge (fun hge => hB ⟨u, v, huv, hge⟩)
      have hcn : blueCN G u v ≤ (n : Int) - 1 := by rw [blueCN_eq_commonNeighbors]; omega
      simp only [blueInd, huv, ↓reduceIte]; omega
    · have hf : G.compl.adj u v = false := Bool.eq_false_iff.mpr huv
      simp [blueInd, hf]
  -- Combine per-vertex upper bound:
  -- 3 * d * (N - 1 - d) - 2 * d ≤ (4n - 4) * (3n - 4) with UNIQUE maximizer d = 2n - 2
  have hquad : ∀ d : Int,
      3 * d * (((N : Int) - 1) - d) - 2 * d ≤ (4 * (n : Int) - 4) * (3 * (n : Int) - 4) := by
    intro d
    let x := d - (2 * (n : Int) - 2)
    have hident :
        (4 * (n : Int) - 4) * (3 * (n : Int) - 4) - (3 * d * (((N : Int) - 1) - d) - 2 * d) =
          x * (3 * x + 2) := by
      dsimp only [x]; rw [hN]; grind only
    have hnn : 0 ≤ x * (3 * x + 2) := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · by_cases hxp : x > 0
        · have : 3 * x + 2 > 0 := by omega
          have := Int.mul_pos hxp this
          omega
        · have hx1 : x ≤ -1 := by omega
          by_cases hxm1 : x = -1
          · rw [hxm1]; decide
          · have hxn : -x > 0 := by omega
            have h3n : -(3 * x + 2) > 0 := by omega
            have hp := Int.mul_pos hxn h3n
            grind only
    omega
  have hquad_eq : ∀ d : Int,
      3 * d * (((N : Int) - 1) - d) - 2 * d = (4 * (n : Int) - 4) * (3 * (n : Int) - 4) →
        d = 2 * (n : Int) - 2 := by
    intro d heq
    let x := d - (2 * (n : Int) - 2)
    have hident : x * (3 * x + 2) = 0 := by
      dsimp only [x]; rw [hN] at heq; grind only
    have hx0 : x = 0 := by
      rcases Int.mul_eq_zero.mp hident with h1 | h2
      · exact h1
      · omega
    dsimp only [x] at hx0
    omega
  -- Sum the inequalities into Goodman's identity
  have hTR_le : finSum (fun u : Fin N => finSum (fun v : Fin N => redInd G u v * redCN G u v)) ≤
      ((n : Int) - 3) * finSum (fun u : Fin N => redDeg G u) := by
    have h1 := finSum_le (fun u => finSum_le (fun v => hred_le u v))
    simp only [finSum_mul_left] at h1
    exact h1
  have hTB_le : finSum (fun u : Fin N => finSum (fun v : Fin N => blueInd G u v * blueCN G u v)) ≤
      ((n : Int) - 1) * finSum (fun u : Fin N => blueDeg G u) := by
    have h1 := finSum_le (fun u => finSum_le (fun v => hblue_le u v))
    simp only [finSum_mul_left] at h1
    exact h1
  have hcomb_le :
      finSum (fun u : Fin N => 3 * redDeg G u * blueDeg G u - 2 * redDeg G u) ≤
        (N : Int) * ((4 * (n : Int) - 4) * (3 * (n : Int) - 4)) := by
    have h1 : ∀ u : Fin N,
        3 * redDeg G u * blueDeg G u - 2 * redDeg G u ≤
          (4 * (n : Int) - 4) * (3 * (n : Int) - 4) := by
      intro u
      have hbd : blueDeg G u = ((N : Int) - 1) - redDeg G u := by
        have := redDeg_add_blueDeg G u; omega
      rw [hbd]
      have := hquad (redDeg G u)
      grind only
    have h2 := finSum_le h1
    rw [finSum_const] at h2
    exact h2
  have hdeg_total :
      finSum (fun u : Fin N => blueDeg G u) =
        (N : Int) * ((N : Int) - 1) - finSum (fun u : Fin N => redDeg G u) := by
    have h1 : finSum (fun u : Fin N => redDeg G u) + finSum (fun u : Fin N => blueDeg G u) =
        (N : Int) * ((N : Int) - 1) := by
      rw [← finSum_add, finSum_congr (fun u => redDeg_add_blueDeg G u), finSum_const]
    omega
  have hgood :
      finSum (fun u : Fin N => finSum (fun v : Fin N => redInd G u v * redCN G u v)) +
      finSum (fun u : Fin N => finSum (fun v : Fin N => blueInd G u v * blueCN G u v)) +
      3 * finSum (fun u : Fin N => redDeg G u * blueDeg G u) =
      (N : Int) * ((N : Int) - 1) * ((N : Int) - 2) := goodman_identity G
  have hmatch :
      ((n : Int) - 1) * ((N : Int) * ((N : Int) - 1)) +
        (N : Int) * ((4 * (n : Int) - 4) * (3 * (n : Int) - 4)) =
      (N : Int) * ((N : Int) - 1) * ((N : Int) - 2) := by
    rw [hN]; grind only
  -- Because the upper bound equals the exact RHS, ALL THREE inequalities must be equalities!
  have hsplit_comb :
      finSum (fun u : Fin N => 3 * redDeg G u * blueDeg G u - 2 * redDeg G u) =
        3 * finSum (fun u : Fin N => redDeg G u * blueDeg G u) -
        2 * finSum (fun u : Fin N => redDeg G u) := by
    rw [finSum_sub, ← finSum_mul_left, ← finSum_mul_left]
    congr 1
    apply finSum_congr; intro u; grind only
  have hcancel_deg :
      ((n : Int) - 3) * finSum (fun u : Fin N => redDeg G u) +
        ((n : Int) - 1) * ((N : Int) * ((N : Int) - 1) - finSum (fun u : Fin N => redDeg G u)) =
      ((n : Int) - 1) * ((N : Int) * ((N : Int) - 1)) -
        2 * finSum (fun u : Fin N => redDeg G u) := by
    grind only
  have hTB_le' : finSum (fun u : Fin N => finSum (fun v : Fin N => blueInd G u v * blueCN G u v)) ≤
      ((n : Int) - 1) * ((N : Int) * ((N : Int) - 1) - finSum (fun u : Fin N => redDeg G u)) := by
    rw [← hdeg_total]; exact hTB_le
  have hcomb_le' :
      3 * finSum (fun u : Fin N => redDeg G u * blueDeg G u) -
        2 * finSum (fun u : Fin N => redDeg G u) ≤
      (N : Int) * ((4 * (n : Int) - 4) * (3 * (n : Int) - 4)) := by
    rw [← hsplit_comb]; exact hcomb_le
  have hsum_R_eq :
      finSum (fun u : Fin N => finSum (fun v : Fin N => redInd G u v * redCN G u v)) =
        ((n : Int) - 3) * finSum (fun u : Fin N => redDeg G u) := by
    omega
  have hsum_B_eq :
      finSum (fun u : Fin N => finSum (fun v : Fin N => blueInd G u v * blueCN G u v)) =
        ((n : Int) - 1) * finSum (fun u : Fin N => blueDeg G u) := by
    rw [hdeg_total]; omega
  have hsum_Q_eq :
      finSum (fun u : Fin N => 3 * redDeg G u * blueDeg G u - 2 * redDeg G u) =
        (N : Int) * ((4 * (n : Int) - 4) * (3 * (n : Int) - 4)) := by
    rw [hsplit_comb]; omega
  -- 1. Extract every vertex has degree 2n - 2
  have hdeg_all : ∀ u : Fin N, redDeg G u = 2 * (n : Int) - 2 := by
    have hpt := finSum_eq_of_le
      (f := fun u : Fin N => 3 * redDeg G u * blueDeg G u - 2 * redDeg G u)
      (g := fun _ : Fin N => (4 * (n : Int) - 4) * (3 * (n : Int) - 4))
      (fun u => by
        have hbd : blueDeg G u = ((N : Int) - 1) - redDeg G u := by
          have := redDeg_add_blueDeg G u; omega
        rw [hbd]; have hq := hquad (redDeg G u); grind only)
      (by rw [finSum_const]; exact hsum_Q_eq)
    intro u
    have hu := hpt u
    have hbd : blueDeg G u = ((N : Int) - 1) - redDeg G u := by
      have := redDeg_add_blueDeg G u; omega
    rw [hbd] at hu
    exact hquad_eq (redDeg G u) (by grind only)
  -- 2. Extract every Red edge has redCN = n - 3
  have hred_all : ∀ u v : Fin N, G.adj u v = true → redCN G u v = (n : Int) - 3 := by
    have houter := finSum_eq_of_le
      (f := fun u : Fin N => finSum (fun v : Fin N => redInd G u v * redCN G u v))
      (g := fun u : Fin N => finSum (fun v : Fin N => ((n : Int) - 3) * redInd G u v))
      (fun u => finSum_le (fun v => hred_le u v))
      (by
        rw [hsum_R_eq]
        have : finSum (fun u : Fin N => finSum (fun v : Fin N => ((n : Int) - 3) * redInd G u v)) =
            ((n : Int) - 3) * finSum (fun u : Fin N => redDeg G u) := by
          simp only [finSum_mul_left]; rfl
        exact this.symm)
    intro u v huv
    have hinner := finSum_eq_of_le (hred_le u) (houter u) v
    simp only [redInd, huv, ↓reduceIte] at hinner
    omega
  -- 3. Extract every Blue edge has blueCN = n - 1, hence redCN = n
  have hblue_all : ∀ u v : Fin N, G.compl.adj u v = true → redCN G u v = (n : Int) := by
    have houter := finSum_eq_of_le
      (f := fun u : Fin N => finSum (fun v : Fin N => blueInd G u v * blueCN G u v))
      (g := fun u : Fin N => finSum (fun v : Fin N => ((n : Int) - 1) * blueInd G u v))
      (fun u => finSum_le (fun v => hblue_le u v))
      (by
        rw [hsum_B_eq]
        have : finSum (fun u : Fin N => finSum (fun v : Fin N => ((n : Int) - 1) * blueInd G u v)) =
            ((n : Int) - 1) * finSum (fun u : Fin N => blueDeg G u) := by
          simp only [finSum_mul_left]; rfl
        exact this.symm)
    intro u v huv
    have hinner := finSum_eq_of_le (hblue_le u) (houter u) v
    simp only [blueInd, huv, ↓reduceIte] at hinner
    have hbcn : blueCN G u v = (n : Int) - 1 := by omega
    have hincl := blueCN_of_blue_edge G huv
    rw [hbcn, hdeg_all u, hdeg_all v, hN] at hincl
    omega
  exact ⟨hdeg_all, hred_all, hblue_all⟩

end RamseyProofs
