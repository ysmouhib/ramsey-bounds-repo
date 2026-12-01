/-
  RamseyProofs.SRGSpectral
  Pure-`Int` zero-Mathlib spectral contradiction for strongly regular graphs
  `srg(4n-3, 2n-2, n-3, n)` whenever `4n + 1` is non-square over `ℚ`:

  Main Algebraic Theorem (`trace_eq_zero_of_nonsquare_proj`):
    Let `d : Int` satisfy `∀ a b : Int, b ≠ 0 → a * a ≠ d * (b * b)`.
    For any symmetric integer matrices `P, R : Mat N` and integer `c > 0`, `m : Nat` with:
      `P * P = c • P`, `R * P = c • R`, `R * R = (d * c) • P`, `tr P = m * c`,
    we must have **`tr R = 0`**.

  Applied to `P = N I - J` and `R = N (2A + 3I) - (4n - 1) J` for `srg(4n-3, 2n-2, n-3, n)`:
    `tr R = N * (8n - 8) > 0`, yielding an immediate contradiction for `n = 22, 23, 24`
    (`d = 89, 93, 97`), proving:
      - `R_B20_B22_le_85`
      - `R_B21_B23_le_89`
      - `R_B22_B24_le_93`
-/
import RamseyProofs.Goodman

namespace RamseyProofs

/-- An `N × N` integer matrix. -/
abbrev Mat (N : Nat) := Fin N → Fin N → Int

/-- Matrix multiplication over `Int`. -/
def matMul {N : Nat} (A B : Mat N) : Mat N :=
  fun i j => finSum (fun k => A i k * B k j)

/-- Scalar multiplication of an integer matrix. -/
def matSmul {N : Nat} (c : Int) (A : Mat N) : Mat N :=
  fun i j => c * A i j

/-- Matrix subtraction. -/
def matSub {N : Nat} (A B : Mat N) : Mat N :=
  fun i j => A i j - B i j

/-- Matrix trace. -/
def matTrace {N : Nat} (A : Mat N) : Int :=
  finSum (fun i => A i i)

/-- Symmetry predicate for an integer matrix. -/
def IsSymm {N : Nat} (A : Mat N) : Prop :=
  ∀ i j : Fin N, A i j = A j i

/-- Matrix-vector product. -/
def matVec {N : Nat} (A : Mat N) (v : Fin N → Int) : Fin N → Int :=
  fun i => finSum (fun j => A i j * v j)

/-- Dot product of integer vectors. -/
def dot {N : Nat} (u v : Fin N → Int) : Int :=
  finSum (fun i => u i * v i)

/-! ### Elementary matrix & vector identities -/

theorem dot_comm {N : Nat} (u v : Fin N → Int) : dot u v = dot v u := by
  unfold dot
  apply finSum_congr; intro i; exact Int.mul_comm _ _

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : x ≥ 0
  · exact Int.mul_nonneg h h
  · have hn : -x ≥ 0 := by omega
    have hprod := Int.mul_nonneg hn hn
    grind only

theorem dot_nonneg {N : Nat} (v : Fin N → Int) : 0 ≤ dot v v := by
  unfold dot
  exact finSum_nonneg (fun i => int_sq_nonneg (v i))

theorem dot_pos_of_ne_zero {N : Nat} (v : Fin N → Int) (i : Fin N) (hi : v i ≠ 0) :
    0 < dot v v := by
  have hnn := dot_nonneg v
  apply Classical.byContradiction
  intro hle
  have h0 : dot v v = 0 := by omega
  have hall := finSum_eq_zero_of_nonneg (fun j => int_sq_nonneg (v j)) h0 i
  rcases Int.mul_eq_zero.mp hall with h1 | h1 <;> exact hi h1

theorem dot_add_left {N : Nat} (u v w : Fin N → Int) :
    dot (fun i => u i + v i) w = dot u w + dot v w := by
  unfold dot
  rw [← finSum_add]
  apply finSum_congr; intro i; grind

theorem dot_sub_left {N : Nat} (u v w : Fin N → Int) :
    dot (fun i => u i - v i) w = dot u w - dot v w := by
  unfold dot
  rw [← finSum_sub]
  apply finSum_congr; intro i; grind

theorem dot_sub_right {N : Nat} (u v w : Fin N → Int) :
    dot u (fun i => v i - w i) = dot u v - dot u w := by
  unfold dot
  rw [← finSum_sub]
  apply finSum_congr; intro i; grind

theorem dot_smul_left {N : Nat} (c : Int) (u v : Fin N → Int) :
    dot (fun i => c * u i) v = c * dot u v := by
  unfold dot
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; grind

theorem dot_smul_right {N : Nat} (c : Int) (u v : Fin N → Int) :
    dot u (fun i => c * v i) = c * dot u v := by
  unfold dot
  rw [← finSum_mul_left]
  apply finSum_congr; intro i; grind

theorem dot_matVec_symm {N : Nat} {A : Mat N} (hA : IsSymm A) (u v : Fin N → Int) :
    dot (matVec A u) v = dot u (matVec A v) := by
  unfold dot matVec
  have h1 : finSum (fun i => finSum (fun j => A i j * u j) * v i) =
      finSum (fun i => finSum (fun j => A i j * u j * v i)) :=
    finSum_congr (fun i => (finSum_mul_right _ _).symm)
  have h2 : finSum (fun i => u i * finSum (fun j => A i j * v j)) =
      finSum (fun i => finSum (fun j => u i * (A i j * v j))) :=
    finSum_congr (fun i => (finSum_mul_left _ _).symm)
  rw [h1, h2, finSum_comm]
  apply finSum_congr; intro j
  apply finSum_congr; intro i
  rw [hA i j]; grind

theorem matVec_sub {N : Nat} (A : Mat N) (u v : Fin N → Int) (i : Fin N) :
    matVec A (fun j => u j - v j) i = matVec A u i - matVec A v i := by
  unfold matVec
  rw [← finSum_sub]
  apply finSum_congr; intro j; grind

theorem matVec_smul {N : Nat} (A : Mat N) (c : Int) (u : Fin N → Int) (i : Fin N) :
    matVec A (fun j => c * u j) i = c * matVec A u i := by
  unfold matVec
  rw [← finSum_mul_left]
  apply finSum_congr; intro j; grind

theorem matVec_matMul {N : Nat} (A B : Mat N) (v : Fin N → Int) (i : Fin N) :
    matVec (matMul A B) v i = matVec A (matVec B v) i := by
  unfold matVec matMul
  have h1 : finSum (fun j => finSum (fun k => A i k * B k j) * v j) =
      finSum (fun j => finSum (fun k => A i k * B k j * v j)) :=
    finSum_congr (fun j => (finSum_mul_right _ _).symm)
  have h2 : finSum (fun k => A i k * finSum (fun j => B k j * v j)) =
      finSum (fun k => finSum (fun j => A i k * (B k j * v j))) :=
    finSum_congr (fun k => (finSum_mul_left _ _).symm)
  rw [h1, h2, finSum_comm]
  apply finSum_congr; intro k
  apply finSum_congr; intro j; grind

theorem matMul_assoc {N : Nat} (A B C : Mat N) (i j : Fin N) :
    matMul (matMul A B) C i j = matMul A (matMul B C) i j := by
  unfold matMul
  have h1 : finSum (fun k => finSum (fun l => A i l * B l k) * C k j) =
      finSum (fun k => finSum (fun l => A i l * B l k * C k j)) :=
    finSum_congr (fun k => (finSum_mul_right _ _).symm)
  have h2 : finSum (fun l => A i l * finSum (fun k => B l k * C k j)) =
      finSum (fun l => finSum (fun k => A i l * (B l k * C k j))) :=
    finSum_congr (fun l => (finSum_mul_left _ _).symm)
  rw [h1, h2, finSum_comm]
  apply finSum_congr; intro l
  apply finSum_congr; intro k; grind

theorem matMul_symm_comm {N : Nat} {A B : Mat N} (hA : IsSymm A) (hB : IsSymm B) (i j : Fin N) :
    matMul A B i j = matMul B A j i := by
  unfold matMul
  apply finSum_congr; intro k
  rw [hA i k, hB k j]; exact Int.mul_comm _ _

theorem matMul_sub_left {N : Nat} (A B C : Mat N) (i j : Fin N) :
    matMul (matSub A B) C i j = matMul A C i j - matMul B C i j := by
  unfold matMul matSub
  rw [← finSum_sub]
  apply finSum_congr; intro k; grind

theorem matMul_sub_right {N : Nat} (A B C : Mat N) (i j : Fin N) :
    matMul A (matSub B C) i j = matMul A B i j - matMul A C i j := by
  unfold matMul matSub
  rw [← finSum_sub]
  apply finSum_congr; intro k; grind

theorem matMul_smul_left {N : Nat} (c : Int) (A B : Mat N) (i j : Fin N) :
    matMul (matSmul c A) B i j = c * matMul A B i j := by
  unfold matMul matSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; grind

theorem matMul_smul_right {N : Nat} (c : Int) (A B : Mat N) (i j : Fin N) :
    matMul A (matSmul c B) i j = c * matMul A B i j := by
  unfold matMul matSmul
  rw [← finSum_mul_left]
  apply finSum_congr; intro k; grind

theorem matMul_congr_left {N : Nat} {A A' B : Mat N} (h : ∀ i j, A i j = A' i j) (i j : Fin N) :
    matMul A B i j = matMul A' B i j :=
  finSum_congr (fun k => by rw [h i k])

theorem matMul_congr_right {N : Nat} {A B B' : Mat N} (h : ∀ i j, B i j = B' i j) (i j : Fin N) :
    matMul A B i j = matMul A B' i j :=
  finSum_congr (fun k => by rw [h k j])

theorem matTrace_sub {N : Nat} (A B : Mat N) :
    matTrace (matSub A B) = matTrace A - matTrace B := by
  unfold matTrace matSub
  exact finSum_sub _ _

theorem matTrace_smul {N : Nat} (c : Int) (A : Mat N) :
    matTrace (matSmul c A) = c * matTrace A := by
  unfold matTrace matSmul
  exact finSum_mul_left _ _

theorem matTrace_sq_nonneg {N : Nat} {A : Mat N} (hA : IsSymm A) :
    0 ≤ matTrace (matMul A A) := by
  unfold matTrace matMul
  apply finSum_nonneg; intro i
  apply finSum_nonneg; intro k
  rw [hA k i]
  exact int_sq_nonneg (A i k)

theorem symm_eq_zero_of_trace_sq_zero {N : Nat} {A : Mat N} (hA : IsSymm A)
    (h0 : matTrace (matMul A A) = 0) : ∀ i j : Fin N, A i j = 0 := by
  have hrow : ∀ i : Fin N, finSum (fun k => A i k * A k i) = 0 :=
    finSum_eq_zero_of_nonneg
      (fun i => finSum_nonneg (fun k => by rw [hA k i]; exact int_sq_nonneg (A i k)))
      h0
  intro i j
  have hcell := finSum_eq_zero_of_nonneg
    (fun k => by rw [hA k i]; exact int_sq_nonneg (A i k))
    (hrow i) j
  rw [hA j i] at hcell
  rcases Int.mul_eq_zero.mp hcell with h1 | h1 <;> exact h1

/-! ### Core Pure-`Int` Rank-2 Spectral Induction Lemma -/

/-- Strong-induction master lemma: if `d` is not a rational square (`a^2 ≠ d * b^2` for `b ≠ 0`)
    and symmetric integer matrices `P, R` satisfy `P^2 = c P`, `R P = c R`, `R^2 = (d * c) P`,
    `tr P = m * c` with `c > 0`, then **`tr R = 0`**. -/
theorem trace_eq_zero_of_nonsquare_proj {N : Nat} (d : Int)
    (hd : ∀ a b : Int, b ≠ 0 → a * a ≠ d * (b * b)) :
    ∀ (m : Nat) (c : Int) (P R : Mat N),
      0 < c →
      IsSymm P →
      IsSymm R →
      (∀ i j, matMul P P i j = c * P i j) →
      (∀ i j, matMul R P i j = c * R i j) →
      (∀ i j, matMul R R i j = d * c * P i j) →
      matTrace P = (m : Int) * c →
      matTrace R = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro c P R hc hPsym hRsym hP2 hRP hR2 htrP
    by_cases hm0 : m = 0
    · -- Base case m = 0: tr(P^2) = c * tr(P) = 0 => P = 0 => R = 0 => tr(R) = 0
      have htrP0 : matTrace P = 0 := by rw [htrP, hm0]; simp
      have htrP2 : matTrace (matMul P P) = 0 := by
        unfold matTrace
        rw [finSum_congr (fun i => hP2 i i), finSum_mul_left]
        unfold matTrace at htrP0
        rw [htrP0]; simp
      have hP0 := symm_eq_zero_of_trace_sq_zero hPsym htrP2
      have hR0 : ∀ i j, R i j = 0 := by
        intro i j
        have h1 := hRP i j
        have h2 : matMul R P i j = 0 := by
          unfold matMul
          rw [finSum_congr (fun k => by rw [hP0 k j, Int.mul_zero]), finSum_zero]
        rw [h2] at h1
        have : c * R i j = 0 := h1.symm
        rcases Int.mul_eq_zero.mp this with hc0 | hr0
        · omega
        · exact hr0
      unfold matTrace
      rw [finSum_congr (fun i => hR0 i i), finSum_zero]
    · -- Inductive step m > 0: extract non-zero column e1 of P and invariant 2D subspace (e1, e2)
      have htrP_pos : 0 < matTrace P := by
        rw [htrP]
        have hmpos : (0 : Int) < (m : Int) := by omega
        exact Int.mul_pos hmpos hc
      have htrP_ne : matTrace P ≠ 0 := by omega
      obtain ⟨j0, hj0⟩ := finSum_exists_ne_zero htrP_ne
      let e1 : Fin N → Int := fun i => P i j0
      let n1 : Int := dot e1 e1
      have hn1_pos : 0 < n1 := dot_pos_of_ne_zero e1 j0 hj0
      have hPe1 : ∀ i, matVec P e1 i = c * e1 i := by
        intro i
        have := hP2 i j0
        exact this
      have hR2e1 : ∀ i, matVec R (matVec R e1) i = d * c * c * e1 i := by
        intro i
        rw [← matVec_matMul R R e1 i]
        unfold matVec
        rw [finSum_congr (fun k => by rw [hR2 i k])]
        have hpull : finSum (fun k => d * c * P i k * e1 k) =
            d * c * finSum (fun k => P i k * e1 k) := by
          rw [← finSum_mul_left]; apply finSum_congr; intro k; grind only
        rw [hpull]
        have hpe := hPe1 i
        unfold matVec at hpe
        rw [hpe]; grind only
      let a : Int := dot (matVec R e1) e1
      let e2 : Fin N → Int := fun i => n1 * matVec R e1 i - a * e1 i
      have hPR : ∀ i j, matMul P R i j = c * R i j := by
        intro i j
        rw [matMul_symm_comm hPsym hRsym, hRP j i, hRsym j i]
      have hPe2 : ∀ i, matVec P e2 i = c * e2 i := by
        intro i
        dsimp only [e2]
        rw [matVec_sub, matVec_smul, matVec_smul, ← matVec_matMul P R e1 i]
        have hPRe1 : matVec (matMul P R) e1 i = c * matVec R e1 i := by
          unfold matVec
          rw [finSum_congr (fun k => by rw [hPR i k])]
          rw [← finSum_mul_left]; apply finSum_congr; intro k; grind only
        rw [hPRe1, hPe1 i]; grind only
      have horth : dot e1 e2 = 0 := by
        dsimp only [e2]
        rw [dot_sub_right, dot_smul_right, dot_smul_right, dot_comm e1 (matVec R e1)]
        dsimp only [a, n1]; grind only
      have hRe1 : ∀ i, n1 * matVec R e1 i = a * e1 i + e2 i := by
        intro i; dsimp only [e2]; omega
      let k : Int := d * c * c * n1 * n1 - a * a
      have hRe2 : ∀ i, n1 * matVec R e2 i = k * e1 i - a * e2 i := by
        intro i
        dsimp only [e2]
        rw [matVec_sub, matVec_smul, matVec_smul, hR2e1 i]
        dsimp only [k]
        grind only
      let n2 : Int := dot e2 e2
      have hn2_eq : n2 = k * n1 := by
        have h1 : n2 = dot e2 (fun i => n1 * matVec R e1 i - a * e1 i) := rfl
        rw [h1, dot_sub_right, dot_smul_right, dot_smul_right, dot_comm e2 e1, horth,
            Int.mul_zero, Int.sub_zero, dot_comm e2 (matVec R e1), dot_matVec_symm hRsym,
            dot_comm e1 (matVec R e2), ← dot_smul_left n1 (matVec R e2) e1]
        have h2 : dot (fun i => n1 * matVec R e2 i) e1 =
            dot (fun i => k * e1 i - a * e2 i) e1 := by
          unfold dot; apply finSum_congr; intro i; dsimp only; rw [hRe2 i]
        rw [h2, dot_sub_left, dot_smul_left, dot_smul_left, dot_comm e2 e1, horth]
        dsimp only [n1]; grind only
      have hk_pos : 0 < k := by
        have hn2_nn : 0 ≤ n2 := dot_nonneg e2
        have hk_nn : 0 ≤ k := by
          apply Classical.byContradiction
          intro hneg
          have hkn : -k > 0 := by omega
          have hprod := Int.mul_pos hkn hn1_pos
          have hneg2 : n2 < 0 := by rw [hn2_eq]; grind only
          omega
        apply Classical.byContradiction
        intro hle0
        have hk0 : k = 0 := by omega
        have hsq : a * a = d * ((c * n1) * (c * n1)) := by dsimp only [k] at hk0; grind only
        have hcn_ne : c * n1 ≠ 0 := by
          have := Int.mul_pos hc hn1_pos; omega
        exact hd a (c * n1) hcn_ne hsq
      have hn2_pos : 0 < n2 := by rw [hn2_eq]; exact Int.mul_pos hk_pos hn1_pos
      -- Rank-2 scaled integer projection Q = k * (e1 e1^T) + (e2 e2^T), satisfying Q^2 = n2 * Q
      let Q : Mat N := fun x y => k * e1 x * e1 y + e2 x * e2 y
      have hQsym : IsSymm Q := by
        intro x y; dsimp only [Q]; grind only
      have hQ2 : ∀ x y, matMul Q Q x y = n2 * Q x y := by
        intro x y
        unfold matMul
        have hexp : ∀ z : Fin N,
            Q x z * Q z y =
              (k * k * e1 x * e1 y) * (e1 z * e1 z) +
              (k * e1 x * e2 y + k * e2 x * e1 y) * (e1 z * e2 z) +
              (e2 x * e2 y) * (e2 z * e2 z) := by
          intro z; dsimp only [Q]; grind only
        rw [finSum_congr hexp, finSum_add, finSum_add,
            finSum_mul_left, finSum_mul_left, finSum_mul_left]
        change (k * k * e1 x * e1 y) * n1 +
          (k * e1 x * e2 y + k * e2 x * e1 y) * dot e1 e2 +
          (e2 x * e2 y) * n2 = n2 * (k * e1 x * e1 y + e2 x * e2 y)
        rw [horth, hn2_eq]; grind only
      have htrQ : matTrace Q = 2 * n2 := by
        unfold matTrace
        have h1 : finSum (fun i => k * e1 i * e1 i + e2 i * e2 i) =
            k * dot e1 e1 + dot e2 e2 := by
          rw [finSum_add]
          congr 1
          unfold dot; rw [← finSum_mul_left]; apply finSum_congr; intro i; grind only
        change finSum (fun i => k * e1 i * e1 i + e2 i * e2 i) = 2 * n2
        rw [h1]
        change k * n1 + n2 = 2 * n2
        rw [hn2_eq]; omega
      have hPQ : ∀ x y, matMul P Q x y = c * Q x y := by
        intro x y
        unfold matMul
        have hexp : ∀ z : Fin N,
            P x z * Q z y = (P x z * e1 z) * (k * e1 y) + (P x z * e2 z) * e2 y := by
          intro z; dsimp only [Q]; grind only
        rw [finSum_congr hexp, finSum_add, finSum_mul_right, finSum_mul_right]
        change matVec P e1 x * (k * e1 y) + matVec P e2 x * e2 y =
          c * (k * e1 x * e1 y + e2 x * e2 y)
        rw [hPe1 x, hPe2 x]; grind only
      have hQP : ∀ x y, matMul Q P x y = c * Q x y := by
        intro x y
        rw [matMul_symm_comm hQsym hPsym, hPQ y x, hQsym y x]
      -- Compute n1 * (R Q)_{x,y} explicitly -> visibly symmetric -> R Q = Q R AND tr(R Q) = 0!
      have hn1RQ : ∀ x y,
          n1 * matMul R Q x y =
            k * a * e1 x * e1 y + k * e2 x * e1 y + k * e1 x * e2 y - a * e2 x * e2 y := by
        intro x y
        unfold matMul
        have hexp : ∀ z : Fin N,
            R x z * Q z y = (R x z * e1 z) * (k * e1 y) + (R x z * e2 z) * e2 y := by
          intro z; dsimp only [Q]; grind only
        rw [finSum_congr hexp, finSum_add, finSum_mul_right, finSum_mul_right]
        change n1 * (matVec R e1 x * (k * e1 y) + matVec R e2 x * e2 y) = _
        have hstep : n1 * (matVec R e1 x * (k * e1 y) + matVec R e2 x * e2 y) =
            (n1 * matVec R e1 x) * (k * e1 y) + (n1 * matVec R e2 x) * e2 y := by grind only
        rw [hstep, hRe1 x, hRe2 x]; grind only
      have hRQ_sym : IsSymm (matMul R Q) := by
        intro x y
        have hx := hn1RQ x y
        have hy := hn1RQ y x
        have heq : n1 * matMul R Q x y = n1 * matMul R Q y x := by grind only
        have hdiff : n1 * (matMul R Q x y - matMul R Q y x) = 0 := by grind only
        rcases Int.mul_eq_zero.mp hdiff with h1 | h2
        · omega
        · omega
      have hRQ_comm : ∀ x y, matMul R Q x y = matMul Q R x y := by
        intro x y
        rw [hRQ_sym x y, matMul_symm_comm hRsym hQsym]
      have htrRQ : matTrace (matMul R Q) = 0 := by
        have h1 : n1 * matTrace (matMul R Q) =
            finSum (fun x =>
              k * a * e1 x * e1 x + k * e2 x * e1 x + k * e1 x * e2 x - a * e2 x * e2 x) := by
          unfold matTrace
          rw [← finSum_mul_left]
          exact finSum_congr (fun x => hn1RQ x x)
        have h2 : finSum (fun x =>
              k * a * e1 x * e1 x + k * e2 x * e1 x + k * e1 x * e2 x - a * e2 x * e2 x) =
            k * a * n1 + k * dot e2 e1 + k * dot e1 e2 - a * n2 := by
          rw [finSum_sub, finSum_add, finSum_add]
          have t1 : finSum (fun x => k * a * e1 x * e1 x) = k * a * n1 := by
            dsimp only [n1]; unfold dot; rw [← finSum_mul_left]; apply finSum_congr; intro x; grind only
          have t2 : finSum (fun x => k * e2 x * e1 x) = k * dot e2 e1 := by
            unfold dot; rw [← finSum_mul_left]; apply finSum_congr; intro x; grind only
          have t3 : finSum (fun x => k * e1 x * e2 x) = k * dot e1 e2 := by
            unfold dot; rw [← finSum_mul_left]; apply finSum_congr; intro x; grind only
          have t4 : finSum (fun x => a * e2 x * e2 x) = a * n2 := by
            dsimp only [n2]; unfold dot; rw [← finSum_mul_left]; apply finSum_congr; intro x; grind only
          rw [t1, t2, t3, t4]
        rw [h2, dot_comm e2 e1, horth, hn2_eq] at h1
        have h0 : n1 * matTrace (matMul R Q) = 0 := by grind only
        rcases Int.mul_eq_zero.mp h0 with h1 | h2
        · omega
        · exact h2
      -- Form reduced integer pair (P', R') with scale c' = c * n2
      let c' : Int := c * n2
      have hc' : 0 < c' := Int.mul_pos hc hn2_pos
      let P' : Mat N := matSub (matSmul n2 P) (matSmul c Q)
      let R' : Mat N := matSub (matSmul n2 R) (matMul R Q)
      have hP'sym : IsSymm P' := by
        intro x y; dsimp only [P', matSub, matSmul]; rw [hPsym x y, hQsym x y]
      have hR'sym : IsSymm R' := by
        intro x y; dsimp only [R', matSub, matSmul]; rw [hRsym x y, hRQ_sym x y]
      have hP'2 : ∀ x y, matMul P' P' x y = c' * P' x y := by
        intro x y
        dsimp only [P']
        rw [matMul_sub_left, matMul_sub_right, matMul_sub_right,
            matMul_smul_left, matMul_smul_right, matMul_smul_left, matMul_smul_right,
            matMul_smul_left, matMul_smul_right, matMul_smul_left, matMul_smul_right,
            hP2 x y, hPQ x y, hQP x y, hQ2 x y]
        dsimp only [c', matSub, matSmul]; grind only
      have hR'P' : ∀ x y, matMul R' P' x y = c' * R' x y := by
        intro x y
        dsimp only [R', P']
        rw [matMul_sub_left, matMul_sub_right, matMul_sub_right,
            matMul_smul_left, matMul_smul_right, matMul_smul_left, matMul_smul_right,
            matMul_smul_right, matMul_smul_right,
            hRP x y, matMul_assoc, matMul_assoc]
        have hRQP : matMul R (matMul Q P) x y = c * matMul R Q x y := by
          rw [matMul_congr_right (B' := matSmul c Q) hQP x y, matMul_smul_right]
        have hRQ2 : matMul R (matMul Q Q) x y = n2 * matMul R Q x y := by
          rw [matMul_congr_right (B' := matSmul n2 Q) hQ2 x y, matMul_smul_right]
        rw [hRQP, hRQ2]
        dsimp only [c', matSub, matSmul]; grind only
      have hR2Q_all : ∀ u v, matMul R (matMul R Q) u v = d * c * c * Q u v := by
        intro u v
        rw [← matMul_assoc, matMul_congr_left (A' := matSmul (d * c) P) hR2 u v,
            matMul_smul_left, hPQ u v]
        grind only
      have hRQR_all : ∀ u v, matMul (matMul R Q) R u v = d * c * c * Q u v := by
        intro u v
        rw [matMul_assoc, matMul_congr_right (B' := matMul R Q) (fun a b => (hRQ_comm a b).symm) u v,
            hR2Q_all u v]
      have hR'2 : ∀ x y, matMul R' R' x y = d * c' * P' x y := by
        intro x y
        dsimp only [R']
        rw [matMul_sub_left, matMul_sub_right, matMul_sub_right,
            matMul_smul_left, matMul_smul_right, matMul_smul_left, matMul_smul_right,
            hR2 x y]
        have hRQRQ : matMul (matMul R Q) (matMul R Q) x y = d * c * c * n2 * Q x y := by
          rw [← matMul_assoc,
              matMul_congr_left (A' := matSmul (d * c * c) Q) hRQR_all x y,
              matMul_smul_left, hQ2 x y]
          grind only
        rw [hR2Q_all x y, hRQR_all x y, hRQRQ]
        dsimp only [c', P', matSub, matSmul]; grind only
      have htrP' : matTrace P' = ((m : Int) - 2) * c' := by
        dsimp only [P', c']
        rw [matTrace_sub, matTrace_smul, matTrace_smul, htrP, htrQ]
        grind only
      -- Impossible for m = 1 since tr((P')^2) = c' * tr(P') ≥ 0!
      have hm_ge2 : 2 ≤ m := by
        apply Classical.byContradiction
        intro hlt
        have hm1 : m = 1 := by omega
        have htr_sq : matTrace (matMul P' P') = c' * matTrace P' := by
          unfold matTrace
          rw [finSum_congr (fun i => hP'2 i i), finSum_mul_left]
        have hnn := matTrace_sq_nonneg hP'sym
        rw [htr_sq, htrP', hm1] at hnn
        have hcc := Int.mul_pos hc' hc'
        have heq_neg : c' * (((1 : Nat) : Int) - 2) * c' = -(c' * c') := by grind only
        have hrew : c' * ((((1 : Nat) : Int) - 2) * c') = -(c' * c') := by grind only
        rw [hrew] at hnn
        omega
      -- Apply strong induction to (m - 2, c', P', R')
      have htrP'_nat : matTrace P' = ((m - 2 : Nat) : Int) * c' := by
        rw [htrP']
        have : ((m - 2 : Nat) : Int) = (m : Int) - 2 := by omega
        rw [this]
      have htrR' : matTrace R' = 0 :=
        ih (m - 2) (by omega) c' P' R' hc' hP'sym hR'sym hP'2 hR'P' hR'2 htrP'_nat
      dsimp only [R'] at htrR'
      rw [matTrace_sub, matTrace_smul, htrRQ, Int.sub_zero] at htrR'
      rcases Int.mul_eq_zero.mp htrR' with h1 | h2
      · omega
      · exact h2

/-! ### Application to `srg(4n-3, 2n-2, n-3, n)` -/

/-- No `(B_{n-2}, B_n)`-free 2-coloring of `K_{4n-3}` exists whenever `4n + 1` is non-square over `ℚ`. -/
theorem nm2_upper_bound_of_nonsquare {n : Nat} (hn : 3 ≤ n)
    (hnsq : ∀ a b : Int, b ≠ 0 → a * a ≠ (4 * (n : Int) + 1) * (b * b)) :
    ∀ G : SimpleGraph (4 * n - 3), ¬ BookRamseyFree G (n - 2) n := by
  intro G hfree
  obtain ⟨hdeg, hred, hblue⟩ := nm2_forces_srg hn G hfree
  let N : Nat := 4 * n - 3
  have hN : (N : Int) = 4 * (n : Int) - 3 := by omega
  have hNpos : (0 : Int) < (N : Int) := by omega
  let A : Mat N := fun i j => redInd G i j
  have hAsym : IsSymm A := fun i j => redInd_symm G i j
  have hAdeg : ∀ i : Fin N, finSum (fun k => A i k) = 2 * (n : Int) - 2 := hdeg
  have hA2 : ∀ i j : Fin N,
      matMul A A i j = (n : Int) - 3 * A i j + (if i = j then (n : Int) - 2 else 0) := by
    intro i j
    have hcn_eq : matMul A A i j = redCN G i j := by
      unfold matMul redCN A
      apply finSum_congr; intro k; rw [redInd_symm G k j]
    rw [hcn_eq]
    by_cases hij : i = j
    · subst hij
      have hself : redCN G i i = redDeg G i := by
        unfold redCN redDeg
        apply finSum_congr; intro k
        unfold redInd; cases G.adj i k <;> simp
      rw [hself, hdeg i]
      simp only [A, redInd_self, ↓reduceIte]; omega
    · simp only [hij, ↓reduceIte]
      by_cases hadj : G.adj i j = true
      · rw [hred i j hadj]
        simp only [A, redInd, hadj, ↓reduceIte]; omega
      · have hcompl : G.compl.adj i j = true := by
          unfold SimpleGraph.compl
          have hf : G.adj i j = false := Bool.eq_false_iff.mpr hadj
          simp [hij, hf]
        rw [hblue i j hcompl]
        have hf : G.adj i j = false := Bool.eq_false_iff.mpr hadj
        simp only [A, redInd, hf, Bool.false_eq_true, ↓reduceIte]; omega
  -- Define P = N I - J and R = N (2 A + 3 I) - (4n - 1) J
  let P : Mat N := fun i j => (if i = j then (N : Int) else 0) - 1
  let R : Mat N := fun i j =>
    (N : Int) * (2 * A i j + (if i = j then 3 else 0)) - (4 * (n : Int) - 1)
  have hPsym : IsSymm P := by
    intro i j; dsimp only [P]; by_cases h : i = j <;> simp [h, eq_comm]
  have hRsym : IsSymm R := by
    intro i j; dsimp only [R]; rw [hAsym i j]; by_cases h : i = j <;> simp [h, eq_comm]
  have hP2 : ∀ i j, matMul P P i j = (N : Int) * P i j := by
    intro i j
    unfold matMul
    have hexp : ∀ k : Fin N,
        P i k * P k j =
          (if i = k then (N : Int) * P i j else 0) -
          (if k = j then (N : Int) else 0) + 1 := by
      intro k; dsimp only [P]
      by_cases hik : i = k <;> by_cases hkj : k = j
      · subst hik; subst hkj; simp; grind only
      · subst hik; simp [hkj]; grind only
      · subst hkj; simp [hik]; grind only
      · simp [hik, hkj]
    rw [finSum_congr hexp, finSum_add, finSum_sub,
        finSum_ite_eq_symm i (fun _ => (N : Int) * P i j),
        finSum_ite_eq j (fun _ => (N : Int)),
        finSum_const]
    omega
  have hRP : ∀ i j, matMul R P i j = (N : Int) * R i j := by
    intro i j
    unfold matMul
    have hRrow : finSum (fun k => R i k) = 0 := by
      dsimp only [R]
      rw [finSum_sub, finSum_mul_left, finSum_add, finSum_mul_left,
          hAdeg i, finSum_ite_eq_symm i (fun _ => (3 : Int)), finSum_const]
      rw [hN]; grind only
    have hexp : ∀ k : Fin N,
        R i k * P k j = (if k = j then (N : Int) * R i k else 0) - R i k := by
      intro k; dsimp only [P]; split <;> grind only
    rw [finSum_congr hexp, finSum_sub, finSum_ite_eq j (fun k => (N : Int) * R i k), hRrow]
    omega
  have hR2 : ∀ i j, matMul R R i j = (4 * (n : Int) + 1) * (N : Int) * P i j := by
    intro i j
    have hRrow : ∀ u : Fin N, finSum (fun k => R u k) = 0 := by
      intro u
      dsimp only [R]
      rw [finSum_sub, finSum_mul_left, finSum_add, finSum_mul_left,
          hAdeg u, finSum_ite_eq_symm u (fun _ => (3 : Int)), finSum_const]
      rw [hN]; grind only
    have hRcol : ∀ v : Fin N, finSum (fun k => R k v) = 0 := by
      intro v
      rw [finSum_congr (fun k => hRsym k v)]
      exact hRrow v
    -- Since ∑_k R k j = 0, dropping the constant term -(4n - 1) in the left factor doesn't change R^2!
    have hdrop1 : matMul R R i j =
        finSum (fun k => ((N : Int) * (2 * A i k + (if i = k then 3 else 0))) * R k j) := by
      unfold matMul
      have hexp : ∀ k : Fin N,
          R i k * R k j =
            ((N : Int) * (2 * A i k + (if i = k then 3 else 0))) * R k j -
            (4 * (n : Int) - 1) * R k j := by
        intro k; dsimp only [R]; grind only
      rw [finSum_congr hexp, finSum_sub, finSum_mul_left, hRcol j]; omega
    rw [hdrop1]
    -- Expand R k j = N * (2 A k j + 3 δ_{kj}) - (4n - 1)
    have hexp2 : ∀ k : Fin N,
        ((N : Int) * (2 * A i k + (if i = k then 3 else 0))) * R k j =
          (N : Int) * (N : Int) * (4 * (A i k * A k j) +
            (if i = k then 6 * A i j else 0) +
            (if k = j then 6 * A i j else 0) +
            (if i = k then (if k = j then 9 else 0) else 0)) -
          (N : Int) * (4 * (n : Int) - 1) * (2 * A i k + (if i = k then 3 else 0)) := by
      intro k; dsimp only [R]
      by_cases hik : i = k <;> by_cases hkj : k = j
      · subst hik; subst hkj; simp; grind only
      · subst hik; simp [hkj]; grind only
      · subst hkj; simp [hik]; grind only
      · simp [hik, hkj]; grind only
    rw [finSum_congr hexp2, finSum_sub, finSum_mul_left, finSum_mul_left,
        finSum_add, finSum_add, finSum_add, finSum_mul_left,
        finSum_ite_eq_symm i (fun _ => 6 * A i j),
        finSum_ite_eq j (fun _ => 6 * A i j),
        finSum_ite_eq_symm i (fun k => if k = j then (9 : Int) else 0),
        finSum_add, finSum_mul_left, hAdeg i,
        finSum_ite_eq_symm i (fun _ => (3 : Int))]
    change (N : Int) * (N : Int) * (4 * matMul A A i j + 6 * A i j + 6 * A i j +
      (if i = j then 9 else 0)) -
      (N : Int) * (4 * (n : Int) - 1) * (2 * (2 * (n : Int) - 2) + 3) =
      (4 * (n : Int) + 1) * (N : Int) * P i j
    rw [hA2 i j]
    dsimp only [P]
    by_cases hij : i = j <;> simp [hij] <;> rw [hN] <;> grind only
  have htrP : matTrace P = ((N - 1 : Nat) : Int) * (N : Int) := by
    unfold matTrace
    have hdiag : ∀ i : Fin N, P i i = (N : Int) - 1 := by intro i; dsimp only [P]; simp
    rw [finSum_congr hdiag, finSum_const]
    have hNm1 : ((N - 1 : Nat) : Int) = (N : Int) - 1 := by omega
    rw [hNm1]; exact Int.mul_comm _ _
  have htrR_zero :=
    trace_eq_zero_of_nonsquare_proj (4 * (n : Int) + 1) hnsq (N - 1) (N : Int) P R
      hNpos hPsym hRsym hP2 hRP hR2 htrP
  -- Compute actual tr(R) = N * (8n - 8) > 0: CONTRADICTION!
  have htrR_pos : matTrace R = (N : Int) * (8 * (n : Int) - 8) := by
    unfold matTrace
    have hdiag : ∀ i : Fin N, R i i = 8 * (n : Int) - 8 := by
      intro i; dsimp only [R, A]; rw [redInd_self]; simp; rw [hN]; omega
    rw [finSum_congr hdiag, finSum_const]
  rw [htrR_pos] at htrR_zero
  have h8pos : (0 : Int) < 8 * (n : Int) - 8 := by omega
  have hpos := Int.mul_pos hNpos h8pos
  omega

/-! ### Elementary Prime-Descent Irrationality for `d = 89, 93, 97` -/

/-- If `d = p * d'` (`p > 1`) satisfies `r^2 ≡ 0 (mod p) → r = 0` and
    `d' * r^2 ≡ 0 (mod p) → r = 0` for `r < p`, then `a^2 ≠ d * b^2` for all `b ≠ 0`. -/
theorem nonsquare_of_prime_factor (p d' : Nat) (hp : 1 < p)
    (h1 : ∀ r : Fin p, (r.val * r.val) % p = 0 → r.val = 0)
    (h2 : ∀ r : Fin p, (d' * r.val * r.val) % p = 0 → r.val = 0) :
    ∀ a b : Int, b ≠ 0 → a * a ≠ ((p * d' : Nat) : Int) * (b * b) := by
  have hnat : ∀ (b a : Nat), 0 < b → a * a ≠ (p * d') * (b * b) := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro a hb heq
      have ha_mod : ((a % p) * (a % p)) % p = 0 := by
        rw [← Nat.mul_mod, heq]
        have : (p * d') * (b * b) = p * (d' * (b * b)) := by grind only
        rw [this, Nat.mul_mod_right]
      have ha0 : a % p = 0 := h1 ⟨a % p, Nat.mod_lt a (by omega)⟩ ha_mod
      have ha_eq : a = p * (a / p) := by
        have := Nat.div_add_mod a p; omega
      let a' := a / p
      have heq1 : p * (a' * a') = d' * (b * b) := by
        have : p * (p * (a' * a')) = p * (d' * (b * b)) := by
          have ha2 : a * a = p * (p * (a' * a')) := by rw [ha_eq]; dsimp only [a']; grind only
          rw [← ha2, heq]; grind only
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hb_mod : (d' * (b % p) * (b % p)) % p = 0 := by
        have hcong : (d' * (b % p) * (b % p)) % p = (d' * (b * b)) % p := by
          rw [Nat.mul_assoc d' (b % p) (b % p), Nat.mul_mod d' ((b % p) * (b % p)),
              ← Nat.mul_mod b b, ← Nat.mul_mod]
        rw [hcong, ← heq1, Nat.mul_mod_right]
      have hb0 : b % p = 0 := h2 ⟨b % p, Nat.mod_lt b (by omega)⟩ hb_mod
      have hb_eq : b = p * (b / p) := by
        have := Nat.div_add_mod b p; omega
      let b' := b / p
      have hb'_pos : 0 < b' := by
        cases hbd : b / p with
        | zero =>
          rw [hbd, Nat.mul_zero] at hb_eq; omega
        | succ k =>
          dsimp only [b']; rw [hbd]; omega
      have hb'_lt : b' < b := by
        have : 2 * b' ≤ p * b' := Nat.mul_le_mul_right b' (by omega)
        dsimp only [b'] at this hb_eq; omega
      have heq2 : a' * a' = (p * d') * (b' * b') := by
        have : p * (a' * a') = p * ((p * d') * (b' * b')) := by
          rw [heq1, hb_eq]; dsimp only [b']; grind only
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      exact ih b' hb'_lt a' hb'_pos heq2
  intro a b hb heq
  have ha_sq : (a.natAbs : Int) * (a.natAbs : Int) = a * a := by
    rcases Int.natAbs_eq a with h | h <;> rw [h] <;> grind only
  have hb_sq : (b.natAbs : Int) * (b.natAbs : Int) = b * b := by
    rcases Int.natAbs_eq b with h | h <;> rw [h] <;> grind only
  have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have hnat_eq : a.natAbs * a.natAbs = (p * d') * (b.natAbs * b.natAbs) := by
    have hint : ((a.natAbs * a.natAbs : Nat) : Int) =
        (((p * d') * (b.natAbs * b.natAbs) : Nat) : Int) := by
      simp only [Int.natCast_mul, ha_sq, hb_sq]
      exact heq
    exact Int.ofNat.inj hint
  exact hnat b.natAbs a.natAbs hb_pos hnat_eq

private theorem mod89_sq : ∀ r : Fin 89, (r.val * r.val) % 89 = 0 → r.val = 0 := by decide
private theorem mod89_1sq : ∀ r : Fin 89, (1 * r.val * r.val) % 89 = 0 → r.val = 0 := by decide

private theorem mod3_sq : ∀ r : Fin 3, (r.val * r.val) % 3 = 0 → r.val = 0 := by decide
private theorem mod3_31sq : ∀ r : Fin 3, (31 * r.val * r.val) % 3 = 0 → r.val = 0 := by decide

private theorem mod97_sq : ∀ r : Fin 97, (r.val * r.val) % 97 = 0 → r.val = 0 := by decide
private theorem mod97_1sq : ∀ r : Fin 97, (1 * r.val * r.val) % 97 = 0 → r.val = 0 := by decide

/-- Exact upper bound `R(B_20, B_22) ≤ 85`. -/
theorem R_B20_B22_le_85 : ∀ G : SimpleGraph 85, ¬ BookRamseyFree G 20 22 :=
  nm2_upper_bound_of_nonsquare (n := 22) (by omega)
    (nonsquare_of_prime_factor 89 1 (by omega) mod89_sq mod89_1sq)

/-- Exact upper bound `R(B_21, B_23) ≤ 89`. -/
theorem R_B21_B23_le_89 : ∀ G : SimpleGraph 89, ¬ BookRamseyFree G 21 23 :=
  nm2_upper_bound_of_nonsquare (n := 23) (by omega)
    (nonsquare_of_prime_factor 3 31 (by omega) mod3_sq mod3_31sq)

/-- Exact upper bound `R(B_22, B_24) ≤ 93`. -/
theorem R_B22_B24_le_93 : ∀ G : SimpleGraph 93, ¬ BookRamseyFree G 22 24 :=
  nm2_upper_bound_of_nonsquare (n := 24) (by omega)
    (nonsquare_of_prime_factor 97 1 (by omega) mod97_sq mod97_1sq)

end RamseyProofs
