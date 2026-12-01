/-
  RamseyProofs.Basic
  Core graph definitions, finite sums over `Fin N`, book / clique / `K_4 - e`
  Ramsey properties, and symmetry-reduced 2-block-circulant graphs.
  Zero external dependencies (pure Lean 4 core).
-/

namespace RamseyProofs

/-- A finite simple undirected graph on `Fin N` represented by a boolean adjacency predicate. -/
structure SimpleGraph (N : Nat) where
  adj : Fin N → Fin N → Bool
  symm : ∀ u v : Fin N, adj u v = adj v u
  loopless : ∀ u : Fin N, adj u u = false

namespace SimpleGraph

/-- Complement graph: distinct non-adjacent vertices become adjacent. -/
def compl {N : Nat} (G : SimpleGraph N) : SimpleGraph N where
  adj u v := decide (u ≠ v) && !G.adj u v
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [h, h', G.symm u v]
  loopless u := by simp

end SimpleGraph

/-- Auxiliary bounded sum of a `Nat`-valued function over `0 .. k - 1` inside `Fin N`. -/
def finSumNatAux {N : Nat} (f : Fin N → Nat) : (k : Nat) → k ≤ N → Nat
  | 0, _ => 0
  | k + 1, hk => finSumNatAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Sum of `f : Fin N → Nat` over all `i : Fin N`. -/
def finSumNat {N : Nat} (f : Fin N → Nat) : Nat :=
  finSumNatAux f N (Nat.le_refl N)

/-- Auxiliary bounded sum of an `Int`-valued function over `0 .. k - 1` inside `Fin N`. -/
def finSumAux {N : Nat} (f : Fin N → Int) : (k : Nat) → k ≤ N → Int
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Sum of `f : Fin N → Int` over all `i : Fin N`. -/
def finSum {N : Nat} (f : Fin N → Int) : Int :=
  finSumAux f N (Nat.le_refl N)

/-! ### Basic lemmas for `finSum` (`Int`) -/

theorem finSumAux_congr {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i = g i) :
    ∀ (k : Nat) (hk : k ≤ N), finSumAux f k hk = finSumAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_congr h k (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

theorem finSum_congr {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  finSumAux_congr h N (Nat.le_refl N)

theorem finSumAux_add {N : Nat} (f g : Fin N → Int) :
    ∀ (k : Nat) (hk : k ≤ N),
      finSumAux (fun i => f i + g i) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    omega

theorem finSum_add {N : Nat} (f g : Fin N → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  finSumAux_add f g N (Nat.le_refl N)

theorem finSumAux_sub {N : Nat} (f g : Fin N → Int) :
    ∀ (k : Nat) (hk : k ≤ N),
      finSumAux (fun i => f i - g i) k hk = finSumAux f k hk - finSumAux g k hk
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_sub f g k (Nat.le_of_succ_le hk)]
    omega

theorem finSum_sub {N : Nat} (f g : Fin N → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g :=
  finSumAux_sub f g N (Nat.le_refl N)

theorem finSumAux_neg {N : Nat} (f : Fin N → Int) :
    ∀ (k : Nat) (hk : k ≤ N),
      finSumAux (fun i => -f i) k hk = -finSumAux f k hk
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_neg f k (Nat.le_of_succ_le hk)]
    omega

theorem finSum_neg {N : Nat} (f : Fin N → Int) :
    finSum (fun i => -f i) = -finSum f :=
  finSumAux_neg f N (Nat.le_refl N)

theorem finSumAux_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    ∀ (k : Nat) (hk : k ≤ N),
      finSumAux (fun i => c * f i) k hk = c * finSumAux f k hk
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk)]
    grind

theorem finSum_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    finSum (fun i => c * f i) = c * finSum f :=
  finSumAux_mul_left c f N (Nat.le_refl N)

theorem finSumAux_mul_right {N : Nat} (f : Fin N → Int) (c : Int) :
    ∀ (k : Nat) (hk : k ≤ N),
      finSumAux (fun i => f i * c) k hk = finSumAux f k hk * c
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_mul_right f c k (Nat.le_of_succ_le hk)]
    grind

theorem finSum_mul_right {N : Nat} (f : Fin N → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c :=
  finSumAux_mul_right f c N (Nat.le_refl N)

theorem finSumAux_const {N : Nat} (c : Int) :
    ∀ (k : Nat) (hk : k ≤ N), finSumAux (fun _ : Fin N => c) k hk = (k : Int) * c
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_const c k (Nat.le_of_succ_le hk)]
    grind

theorem finSum_const {N : Nat} (c : Int) :
    finSum (fun _ : Fin N => c) = (N : Int) * c :=
  finSumAux_const c N (Nat.le_refl N)

theorem finSum_zero {N : Nat} : finSum (fun _ : Fin N => (0 : Int)) = 0 := by
  rw [finSum_const]; simp

theorem finSumAux_comm {M N : Nat} (f : Fin M → Fin N → Int) :
    ∀ (k : Nat) (hk : k ≤ M),
      finSumAux (fun i => finSum (fun j => f i j)) k hk =
        finSum (fun j => finSumAux (fun i => f i j) k hk)
  | 0, _ => by simp [finSumAux, finSum_zero]
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_comm f k (Nat.le_of_succ_le hk), ← finSum_add]

theorem finSum_comm {M N : Nat} (f : Fin M → Fin N → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) :=
  finSumAux_comm f M (Nat.le_refl M)

theorem finSumAux_nonneg {N : Nat} {f : Fin N → Int} (h : ∀ i, 0 ≤ f i) :
    ∀ (k : Nat) (hk : k ≤ N), 0 ≤ finSumAux f k hk
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux]
    have h1 := finSumAux_nonneg h k (Nat.le_of_succ_le hk)
    have h2 := h ⟨k, hk⟩
    omega

theorem finSum_nonneg {N : Nat} {f : Fin N → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f :=
  finSumAux_nonneg h N (Nat.le_refl N)

theorem finSumAux_le {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i ≤ g i) :
    ∀ (k : Nat) (hk : k ≤ N), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux]
    have h1 := finSumAux_le h k (Nat.le_of_succ_le hk)
    have h2 := h ⟨k, hk⟩
    omega

theorem finSum_le {N : Nat} {f g : Fin N → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g :=
  finSumAux_le h N (Nat.le_refl N)

theorem finSumAux_eq_zero_of_nonneg {N : Nat} {f : Fin N → Int} (h : ∀ i, 0 ≤ f i) :
    ∀ (k : Nat) (hk : k ≤ N),
      finSumAux f k hk = 0 → ∀ (i : Fin N), i.val < k → f i = 0
  | 0, _, _, i, hi => by omega
  | k + 1, hk, hsum, i, hi => by
    simp only [finSumAux] at hsum
    have h1 := finSumAux_nonneg h k (Nat.le_of_succ_le hk)
    have h2 := h ⟨k, hk⟩
    have hprev : finSumAux f k (Nat.le_of_succ_le hk) = 0 := by omega
    have hlast : f ⟨k, hk⟩ = 0 := by omega
    by_cases heq : i.val = k
    · have : i = ⟨k, hk⟩ := Fin.ext heq
      rw [this]; exact hlast
    · exact finSumAux_eq_zero_of_nonneg h k (Nat.le_of_succ_le hk) hprev i (by omega)

theorem finSum_eq_zero_of_nonneg {N : Nat} {f : Fin N → Int}
    (h : ∀ i, 0 ≤ f i) (hsum : finSum f = 0) : ∀ i, f i = 0 :=
  fun i => finSumAux_eq_zero_of_nonneg h N (Nat.le_refl N) hsum i i.isLt

theorem finSum_eq_of_le {N : Nat} {f g : Fin N → Int}
    (hle : ∀ i, f i ≤ g i) (heq : finSum f = finSum g) : ∀ i, f i = g i := by
  have hdiff : finSum (fun i => g i - f i) = 0 := by
    rw [finSum_sub, heq]; omega
  have hzero := finSum_eq_zero_of_nonneg (fun i => by have := hle i; omega) hdiff
  intro i
  have := hzero i
  omega

theorem finSumAux_exists_ne_zero {N : Nat} {f : Fin N → Int} :
    ∀ (k : Nat) (hk : k ≤ N), finSumAux f k hk ≠ 0 → ∃ i : Fin N, f i ≠ 0
  | 0, _, h => by simp [finSumAux] at h
  | k + 1, hk, h => by
    simp only [finSumAux] at h
    by_cases hlast : f ⟨k, hk⟩ = 0
    · rw [hlast, Int.add_zero] at h
      exact finSumAux_exists_ne_zero k (Nat.le_of_succ_le hk) h
    · exact ⟨⟨k, hk⟩, hlast⟩

theorem finSum_exists_ne_zero {N : Nat} {f : Fin N → Int} (h : finSum f ≠ 0) :
    ∃ i : Fin N, f i ≠ 0 :=
  finSumAux_exists_ne_zero N (Nat.le_refl N) h

theorem finSumAux_ite_eq {N : Nat} (j : Fin N) (f : Fin N → Int) :
    ∀ (k : Nat) (hk : k ≤ N),
      finSumAux (fun i => if i = j then f i else 0) k hk =
        if j.val < k then f j else 0
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_ite_eq j f k (Nat.le_of_succ_le hk)]
    by_cases hkj : k = j.val
    · have hfj : (⟨k, hk⟩ : Fin N) = j := Fin.ext hkj
      have h1 : ¬ (j.val < k) := by omega
      have h2 : j.val < k + 1 := by omega
      simp [hfj, h1, h2]
    · have hfj : (⟨k, hk⟩ : Fin N) ≠ j := fun h => hkj (congrArg Fin.val h)
      by_cases hlt : j.val < k
      · have hlt2 : j.val < k + 1 := by omega
        simp [hfj, hlt, hlt2]
      · have hlt2 : ¬ (j.val < k + 1) := by omega
        simp [hfj, hlt, hlt2]

theorem finSum_ite_eq {N : Nat} (j : Fin N) (f : Fin N → Int) :
    finSum (fun i => if i = j then f i else 0) = f j := by
  unfold finSum
  rw [finSumAux_ite_eq j f N (Nat.le_refl N)]
  simp [j.isLt]

theorem finSum_ite_eq_symm {N : Nat} (j : Fin N) (f : Fin N → Int) :
    finSum (fun i => if j = i then f i else 0) = f j := by
  have hrew : ∀ i : Fin N, (if j = i then f i else 0) = (if i = j then f i else 0) := by
    intro i
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun hji => h hji.symm
      simp [h, h']
  rw [finSum_congr hrew]
  exact finSum_ite_eq j f

theorem finSumAux_ofNat {N : Nat} (f : Fin N → Nat) :
    ∀ (k : Nat) (hk : k ≤ N),
      (finSumNatAux f k hk : Int) = finSumAux (fun i => (f i : Int)) k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finSumNatAux, finSumAux]
    rw [Int.natCast_add, finSumAux_ofNat f k (Nat.le_of_succ_le hk)]

theorem finSumNat_toInt {N : Nat} (f : Fin N → Nat) :
    (finSumNat f : Int) = finSum (fun i => (f i : Int)) :=
  finSumAux_ofNat f N (Nat.le_refl N)

/-! ### Book, Clique, and `J_4 = K_4 - e` Ramsey predicates -/

/-- Exact number of common neighbors of `u` and `v` in `G`.
    Note `G.loopless` automatically excludes `w = u` and `w = v`. -/
def commonNeighbors {N : Nat} (G : SimpleGraph N) (u v : Fin N) : Nat :=
  finSumNat (fun w => if G.adj u w && G.adj v w then 1 else 0)

/-- `G` contains a book `B_k = K_2 + \overline{K_k}` (an edge with at least `k` common neighbors). -/
def HasBook {N : Nat} (G : SimpleGraph N) (k : Nat) : Prop :=
  ∃ u v : Fin N, G.adj u v = true ∧ k ≤ commonNeighbors G u v

/-- A 2-coloring of `K_N` (Red = `G`, Blue = `G.compl`) has no Red `B_s` and no Blue `B_t`. -/
def BookRamseyFree {N : Nat} (G : SimpleGraph N) (s t : Nat) : Prop :=
  ¬ HasBook G s ∧ ¬ HasBook G.compl t

/-- `G` contains a 5-clique `K_5`. -/
def HasK5 {N : Nat} (G : SimpleGraph N) : Prop :=
  ∃ a b c d e : Fin N,
    G.adj a b = true ∧ G.adj a c = true ∧ G.adj a d = true ∧ G.adj a e = true ∧
    G.adj b c = true ∧ G.adj b d = true ∧ G.adj b e = true ∧
    G.adj c d = true ∧ G.adj c e = true ∧
    G.adj d e = true

/-- `G` contains an 8-clique `K_8`. -/
def HasK8 {N : Nat} (G : SimpleGraph N) : Prop :=
  ∃ v0 v1 v2 v3 v4 v5 v6 v7 : Fin N,
    G.adj v0 v1 = true ∧ G.adj v0 v2 = true ∧ G.adj v0 v3 = true ∧ G.adj v0 v4 = true ∧
    G.adj v0 v5 = true ∧ G.adj v0 v6 = true ∧ G.adj v0 v7 = true ∧
    G.adj v1 v2 = true ∧ G.adj v1 v3 = true ∧ G.adj v1 v4 = true ∧
    G.adj v1 v5 = true ∧ G.adj v1 v6 = true ∧ G.adj v1 v7 = true ∧
    G.adj v2 v3 = true ∧ G.adj v2 v4 = true ∧ G.adj v2 v5 = true ∧
    G.adj v2 v6 = true ∧ G.adj v2 v7 = true ∧
    G.adj v3 v4 = true ∧ G.adj v3 v5 = true ∧ G.adj v3 v6 = true ∧ G.adj v3 v7 = true ∧
    G.adj v4 v5 = true ∧ G.adj v4 v6 = true ∧ G.adj v4 v7 = true ∧
    G.adj v5 v6 = true ∧ G.adj v5 v7 = true ∧
    G.adj v6 v7 = true

/-- `G` contains `J_4 = K_4 - e` (equivalently `B_2`: an edge with at least 2 common neighbors). -/
def HasJ4 {N : Nat} (G : SimpleGraph N) : Prop :=
  ∃ a b c d : Fin N,
    c ≠ d ∧
    G.adj a b = true ∧ G.adj a c = true ∧ G.adj b c = true ∧
    G.adj a d = true ∧ G.adj b d = true

theorem hasJ4_iff_hasBook2 {N : Nat} (G : SimpleGraph N) :
    HasJ4 G ↔ HasBook G 2 := by
  constructor
  · rintro ⟨a, b, c, d, hcd, hab, hac, hbc, had, hbd⟩
    refine ⟨a, b, hab, ?_⟩
    unfold commonNeighbors
    have hsum : ∀ (k : Nat) (hk : k ≤ N),
        (if c.val < k then 1 else 0) + (if d.val < k then 1 else 0) ≤
          finSumNatAux (fun w => if G.adj a w && G.adj b w then 1 else 0) k hk := by
      intro k hk
      induction k with
      | zero => simp [finSumNatAux]
      | succ k ih =>
        simp only [finSumNatAux]
        have hprev := ih (Nat.le_of_succ_le hk)
        by_cases hc : c.val = k
        · have hcf : (⟨k, hk⟩ : Fin N) = c := Fin.ext hc.symm
          have hd : d.val ≠ k := fun h => hcd (Fin.ext (by omega))
          have h1 : ¬ (c.val < k) := by omega
          have h2 : c.val < k + 1 := by omega
          simp only [hcf, hac, hbc, Bool.and_self, ↓reduceIte, h1, h2] at hprev ⊢
          by_cases hdk : d.val < k
          · have hdk1 : d.val < k + 1 := by omega
            simp only [hdk, hdk1, ↓reduceIte] at hprev ⊢; omega
          · have hdk1 : ¬ (d.val < k + 1) := by omega
            simp only [hdk, hdk1, ↓reduceIte] at hprev ⊢; omega
        · by_cases hd : d.val = k
          · have hdf : (⟨k, hk⟩ : Fin N) = d := Fin.ext hd.symm
            have h1 : ¬ (d.val < k) := by omega
            have h2 : d.val < k + 1 := by omega
            simp only [hdf, had, hbd, Bool.and_self, ↓reduceIte, h1, h2] at hprev ⊢
            by_cases hck : c.val < k
            · have hck1 : c.val < k + 1 := by omega
              simp only [hck, hck1, ↓reduceIte] at hprev ⊢; omega
            · have hck1 : ¬ (c.val < k + 1) := by omega
              simp only [hck, hck1, ↓reduceIte] at hprev ⊢; omega
          · by_cases hck : c.val < k <;> by_cases hdk : d.val < k
            · have hck1 : c.val < k + 1 := by omega
              have hdk1 : d.val < k + 1 := by omega
              simp only [hck, hdk, hck1, hdk1, ↓reduceIte] at hprev ⊢; omega
            · have hck1 : c.val < k + 1 := by omega
              have hdk1 : ¬ (d.val < k + 1) := by omega
              simp only [hck, hdk, hck1, hdk1, ↓reduceIte] at hprev ⊢; omega
            · have hck1 : ¬ (c.val < k + 1) := by omega
              have hdk1 : d.val < k + 1 := by omega
              simp only [hck, hdk, hck1, hdk1, ↓reduceIte] at hprev ⊢; omega
            · have hck1 : ¬ (c.val < k + 1) := by omega
              have hdk1 : ¬ (d.val < k + 1) := by omega
              simp only [hck, hdk, hck1, hdk1, ↓reduceIte] at hprev ⊢; omega
    have hN := hsum N (Nat.le_refl N)
    simp only [c.isLt, d.isLt, ↓reduceIte] at hN
    exact hN
  · rintro ⟨a, b, hab, hge⟩
    have hex : ∀ (k : Nat) (hk : k ≤ N) (p : Fin N → Bool),
        (2 ≤ finSumNatAux (fun w => if p w then 1 else 0) k hk →
          ∃ c d : Fin N, c.val < k ∧ d.val < k ∧ c ≠ d ∧ p c = true ∧ p d = true) ∧
        (1 ≤ finSumNatAux (fun w => if p w then 1 else 0) k hk →
          ∃ c : Fin N, c.val < k ∧ p c = true) := by
      intro k hk p
      induction k with
      | zero => simp [finSumNatAux]
      | succ k ih =>
        obtain ⟨ih2, ih1⟩ := ih (Nat.le_of_succ_le hk)
        simp only [finSumNatAux]
        cases hp : p ⟨k, hk⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨c, d, hc, hd, hcd, hpc, hpd⟩ := ih2 h
            exact ⟨c, d, by omega, by omega, hcd, hpc, hpd⟩
          · obtain ⟨c, hc, hpc⟩ := ih1 h
            exact ⟨c, by omega, hpc⟩
        · simp only [↓reduceIte]
          refine ⟨fun h => ?_, fun _ => ⟨⟨k, hk⟩, Nat.lt_succ_self k, hp⟩⟩
          have h1 : 1 ≤ finSumNatAux (fun w => if p w then 1 else 0) k (Nat.le_of_succ_le hk) := by omega
          obtain ⟨c, hc, hpc⟩ := ih1 h1
          have hne : c ≠ ⟨k, hk⟩ := fun hEq => by
            have hv : c.val = k := congrArg Fin.val hEq
            omega
          exact ⟨c, ⟨k, hk⟩, Nat.lt_succ_of_lt hc, Nat.lt_succ_self k, hne, hpc, hp⟩
    have h2 := (hex N (Nat.le_refl N) (fun w => G.adj a w && G.adj b w)).1 hge
    obtain ⟨c, d, _, _, hcd, hpc, hpd⟩ := h2
    simp only [Bool.and_eq_true] at hpc hpd
    exact ⟨a, b, c, d, hcd, hab, hpc.1, hpc.2, hpd.1, hpd.2⟩

/-! ### `finSumNat` split & cyclic shift invariance for 2-block-circulant symmetry reduction -/

theorem finSumNatAux_congr {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i = g i) :
    ∀ (k : Nat) (hk : k ≤ N), finSumNatAux f k hk = finSumNatAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finSumNatAux]
    rw [finSumNatAux_congr h k (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

theorem finSumNat_congr {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i = g i) :
    finSumNat f = finSumNat g :=
  finSumNatAux_congr h N (Nat.le_refl N)

theorem finSumNatAux_cast_le {M N : Nat} (f : Fin M → Nat) (g : Fin N → Nat) :
    ∀ (k : Nat) (hM : k ≤ M) (hN : k ≤ N),
      (∀ (i : Nat) (hi : i < k), f ⟨i, by omega⟩ = g ⟨i, by omega⟩) →
      finSumNatAux f k hM = finSumNatAux g k hN
  | 0, _, _, _ => rfl
  | k + 1, hM, hN, h => by
    simp only [finSumNatAux]
    rw [finSumNatAux_cast_le f g k (Nat.le_of_succ_le hM) (Nat.le_of_succ_le hN)
          (fun i hi => h i (by omega)),
        h k (Nat.lt_succ_self k)]

theorem finSumNatAux_add_split {N : Nat} (f : Fin N → Nat) (a : Nat) :
    ∀ (b : Nat) (hab : a + b ≤ N),
      finSumNatAux f (a + b) hab =
        finSumNatAux f a (by omega) +
        finSumNatAux (fun i : Fin b => f ⟨a + i.val, by omega⟩) b (Nat.le_refl b)
  | 0, _ => by simp [finSumNatAux]
  | b + 1, hab => by
    have hrec := finSumNatAux_add_split f a b (by omega)
    change finSumNatAux f (a + b) (by omega) + f ⟨a + b, hab⟩ = _
    rw [hrec]
    simp only [finSumNatAux]
    have heq : finSumNatAux (fun i : Fin b => f ⟨a + i.val, by omega⟩) b (Nat.le_refl b) =
        finSumNatAux (fun i : Fin (b + 1) => f ⟨a + i.val, by omega⟩) b (Nat.le_succ b) :=
      finSumNatAux_cast_le _ _ b _ _ (fun _ _ => rfl)
    rw [heq]
    omega

theorem finSumNat_two_blocks {m : Nat} (f : Fin (2 * m) → Nat) :
    finSumNat f =
      finSumNat (fun i : Fin m => f ⟨i.val, by omega⟩) +
      finSumNat (fun i : Fin m => f ⟨m + i.val, by omega⟩) := by
  unfold finSumNat
  have h := finSumNatAux_add_split f m m (by omega)
  have heq : finSumNatAux f (2 * m) (Nat.le_refl (2 * m)) =
      finSumNatAux f (m + m) (by omega) := by
    have hgen : ∀ (k1 k2 : Nat) (h1 : k1 ≤ 2 * m) (h2 : k2 ≤ 2 * m),
        k1 = k2 → finSumNatAux f k1 h1 = finSumNatAux f k2 h2 := by
      intro k1 k2 h1 h2 heq; subst heq; rfl
    exact hgen (2 * m) (m + m) _ _ (by omega)
  rw [heq, h]
  congr 1
  exact finSumNatAux_cast_le _ _ m _ _ (fun _ _ => rfl)

theorem finSumNat_shift1 {m : Nat} (hm : 0 < m) (f : Fin m → Nat) :
    finSumNat (fun i : Fin m => f ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩) = finSumNat f := by
  cases m with
  | zero => omega
  | succ k =>
    unfold finSumNat
    have hlhs : finSumNatAux (fun i : Fin (k + 1) => f ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩) (k + 1) (Nat.le_refl _) =
        finSumNatAux (fun i : Fin k => f ⟨i.val + 1, by omega⟩) k (Nat.le_refl k) + f ⟨0, by omega⟩ := by
      simp only [finSumNatAux]
      have hlast : (k + 1) % (k + 1) = 0 := Nat.mod_self (k + 1)
      have hterm : (⟨(k + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = ⟨0, by omega⟩ :=
        Fin.ext hlast
      rw [hterm]
      congr 1
      apply finSumNatAux_cast_le
      intro i hi
      congr 1
      apply Fin.ext
      simp only
      exact Nat.mod_eq_of_lt (by omega)
    have hrhs : finSumNatAux f (k + 1) (Nat.le_refl _) =
        f ⟨0, by omega⟩ + finSumNatAux (fun i : Fin k => f ⟨i.val + 1, by omega⟩) k (Nat.le_refl k) := by
      have hsplit := finSumNatAux_add_split f 1 k (by omega)
      have heq : finSumNatAux f (k + 1) (Nat.le_refl _) = finSumNatAux f (1 + k) (by omega) := by
        have hgen : ∀ (a b : Nat) (ha : a ≤ k + 1) (hb : b ≤ k + 1),
            a = b → finSumNatAux f a ha = finSumNatAux f b hb := by
          intro a b ha hb h; subst h; rfl
        exact hgen (k + 1) (1 + k) _ _ (by omega)
      rw [heq, hsplit]
      simp only [finSumNatAux, Nat.zero_add]
      congr 1
      apply finSumNatAux_congr
      intro i
      congr 1
      apply Fin.ext
      simp only
      omega
    rw [hlhs, hrhs]
    omega

theorem finSumNat_shift {m : Nat} (hm : 0 < m) (s : Nat) (f : Fin m → Nat) :
    finSumNat (fun i : Fin m => f ⟨(i.val + s) % m, Nat.mod_lt _ hm⟩) = finSumNat f := by
  induction s with
  | zero =>
    apply finSumNat_congr
    intro i
    congr 1
    apply Fin.ext
    simp only [Nat.add_zero]
    exact Nat.mod_eq_of_lt i.isLt
  | succ s ih =>
    have h1 := finSumNat_shift1 hm (fun i : Fin m => f ⟨(i.val + s) % m, Nat.mod_lt _ hm⟩)
    rw [ih] at h1
    rw [← h1]
    apply finSumNat_congr
    intro i
    congr 1
    apply Fin.ext
    simp only
    rw [Nat.mod_add_mod]
    congr 1
    omega

/-! ### Modular arithmetic helpers for 2-block-circulant graphs -/

theorem div_lt_two_of_lt_two_mul {v m : Nat} (hm : 0 < m) (h : v < 2 * m) : v / m < 2 := by
  rw [Nat.div_lt_iff_lt_mul hm]
  omega

theorem div_eq_zero_or_one {v m : Nat} (hm : 0 < m) (h : v < 2 * m) :
    v / m = 0 ∨ v / m = 1 := by
  have hlt := div_lt_two_of_lt_two_mul hm h
  cases hd : v / m with
  | zero => exact Or.inl rfl
  | succ k =>
    rw [hd] at hlt
    exact Or.inr (by omega)

theorem mod_add_cancel {m x y z : Nat} (hm : 0 < m) (hx : x < m) (hy : y < m)
    (hxz : (x + z) % m = (y + z) % m) : x = y := by
  have hzm : z % m < m := Nat.mod_lt z hm
  have hx' : (x + z % m) % m = (y + z % m) % m := by
    have h1 : (x + z) % m = (x + z % m) % m := by
      rw [Nat.add_mod x z, Nat.add_mod x (z % m), Nat.mod_mod]
    have h2 : (y + z) % m = (y + z % m) % m := by
      rw [Nat.add_mod y z, Nat.add_mod y (z % m), Nat.mod_mod]
    rw [← h1, ← h2, hxz]
  have hsub : ∀ a : Nat, a < 2 * m → ¬ (a < m) → a % m = a - m := by
    intro a ha hge
    have heq : (a - m) + m = a := by omega
    have h1 : ((a - m) + m) % m = a - m := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rwa [heq] at h1
  by_cases h1x : x + z % m < m <;> by_cases h1y : y + z % m < m
  · rw [Nat.mod_eq_of_lt h1x, Nat.mod_eq_of_lt h1y] at hx'; omega
  · rw [Nat.mod_eq_of_lt h1x, hsub (y + z % m) (by omega) h1y] at hx'; omega
  · rw [hsub (x + z % m) (by omega) h1x, Nat.mod_eq_of_lt h1y] at hx'; omega
  · rw [hsub (x + z % m) (by omega) h1x, hsub (y + z % m) (by omega) h1y] at hx'; omega

theorem mod_sub_symm {m iu iv : Nat} (hiu : iu < m) (hiv : iv < m) :
    (iu + m - iv) % m = (m - (iv + m - iu) % m) % m := by
  by_cases h : iu ≤ iv
  · have h1 : (iv + m - iu) % m = iv - iu := by
      have heq : iv + m - iu = (iv - iu) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    by_cases heq : iu = iv
    · subst heq; simp
    · have hlt : iu + m - iv < m := by omega
      have h2 : (iu + m - iv) % m = iu + m - iv := Nat.mod_eq_of_lt hlt
      have h3 : (m - (iv - iu)) % m = m - (iv - iu) := Nat.mod_eq_of_lt (by omega)
      rw [h2, h3]; omega
  · have hlt : iv + m - iu < m := by omega
    have h1 : (iv + m - iu) % m = iv + m - iu := Nat.mod_eq_of_lt hlt
    have h2 : (iu + m - iv) % m = iu - iv := by
      have heq : iu + m - iv = (iu - iv) + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    have h3 : m - (iv + m - iu) = iu - iv := by omega
    rw [h3, Nat.mod_eq_of_lt (by omega)]

theorem mod_sub_shift {m a b s : Nat} (hm : 0 < m) (ha : a < m) (_hb : b < m) :
    ((b + s) % m + m - (a + s) % m) % m = (b + m - a) % m := by
  have has : (a + s) % m < m := Nat.mod_lt (a + s) hm
  have h1 : ((b + s) % m + m - (a + s) % m) + (a + s) % m = (b + s) % m + m := by omega
  apply mod_add_cancel hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) (z := a + s)
  have hlhs : (((b + s) % m + m - (a + s) % m) % m + (a + s)) % m = (b + s) % m := by
    have ha1 : (((b + s) % m + m - (a + s) % m) % m + (a + s)) % m =
        (((b + s) % m + m - (a + s) % m) + (a + s) % m) % m := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod ((b + s) % m + m - (a + s) % m) ((a + s) % m),
          Nat.mod_mod]
    rw [ha1, h1, Nat.add_mod_right, Nat.mod_mod]
  have hrhs : ((b + m - a) % m + (a + s)) % m = (b + s) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : (b + m - a) + (a + s) = (b + s) + m := by omega
    rw [heq, Nat.add_mod_right]
  rw [hlhs, hrhs]

/-! ### 2-Block-Circulant Construction & Symmetry-Reduced Book Verification -/

/-- Canonical 2-block-circulant graph on `2 * m` vertices defined by `d11, d12 : Nat → Bool`,
    with `D22 = {1, ..., m - 1} \ D11`. Assumes `d11` is symmetric (`d11 (m - d) = d11 d`)
    and `d11 0 = false`. -/
def twoBlockAdj (m : Nat) (d11 d12 : Nat → Bool) (u v : Fin (2 * m)) : Bool :=
  let bu := u.val / m
  let iu := u.val % m
  let bv := v.val / m
  let iv := v.val % m
  if bu == 0 && bv == 0 then
    d11 ((iv + m - iu) % m)
  else if bu == 1 && bv == 1 then
    let diff := (iv + m - iu) % m
    decide (diff ≠ 0) && !d11 diff
  else if bu == 0 && bv == 1 then
    d12 ((iv + m - iu) % m)
  else
    d12 ((iu + m - iv) % m)

/-- Build a `SimpleGraph (2 * m)` from symmetric `d11` (`d11 0 = false`) and arbitrary `d12`. -/
def twoBlockGraph (m : Nat) (hm : 0 < m) (d11 d12 : Nat → Bool)
    (hd0 : d11 0 = false)
    (hdsym : ∀ d : Fin m, d11 ((m - d.val) % m) = d11 d.val) :
    SimpleGraph (2 * m) where
  adj := twoBlockAdj m d11 d12
  symm u v := by
    unfold twoBlockAdj
    have hbu := div_eq_zero_or_one hm u.isLt
    have hbv := div_eq_zero_or_one hm v.isLt
    have hiu : u.val % m < m := Nat.mod_lt _ hm
    have hiv : v.val % m < m := Nat.mod_lt _ hm
    have hms := mod_sub_symm hiu hiv
    rcases hbu with hbu | hbu <;> rcases hbv with hbv | hbv <;> simp [hbu, hbv]
    · rw [hms]
      exact (hdsym ⟨(v.val % m + m - u.val % m) % m, Nat.mod_lt _ hm⟩).symm
    · rw [hms]
      have hsym := hdsym ⟨(v.val % m + m - u.val % m) % m, Nat.mod_lt _ hm⟩
      simp only at hsym
      rw [hsym]
      congr 1
      have hlt := Nat.mod_lt (v.val % m + m - u.val % m) hm
      by_cases hz : (v.val % m + m - u.val % m) % m = 0
      · simp [hz]
      · have hsub : (m - (v.val % m + m - u.val % m) % m) % m =
            m - (v.val % m + m - u.val % m) % m := Nat.mod_eq_of_lt (by omega)
        have hnz : m - (v.val % m + m - u.val % m) % m ≠ 0 := by omega
        simp [hz, hsub, hnz]
  loopless u := by
    unfold twoBlockAdj
    have hbu := div_eq_zero_or_one hm u.isLt
    have hdiff : (u.val % m + m - u.val % m) % m = 0 := by
      have : u.val % m + m - u.val % m = m := by omega
      rw [this, Nat.mod_self]
    rcases hbu with hbu | hbu <;> simp [hbu, hd0]

/-- Cyclic shift within each of the two `m`-blocks by `s`. -/
def shiftTwoBlock (m : Nat) (hm : 0 < m) (s : Nat) (v : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(v.val / m) * m + (v.val % m + s) % m, by
    have hbv := div_eq_zero_or_one hm v.isLt
    have hmod := Nat.mod_lt (v.val % m + s) hm
    rcases hbv with h | h
    · rw [h, Nat.zero_mul, Nat.zero_add]; omega
    · rw [h, Nat.one_mul]; omega⟩

theorem shiftTwoBlock_div {m : Nat} (hm : 0 < m) (s : Nat) (v : Fin (2 * m)) :
    (shiftTwoBlock m hm s v).val / m = v.val / m := by
  unfold shiftTwoBlock
  simp only
  have hmod := Nat.mod_lt (v.val % m + s) hm
  have hbv := div_eq_zero_or_one hm v.isLt
  rcases hbv with h | h
  · rw [h, Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hmod]
  · rw [h, Nat.one_mul, Nat.add_comm, Nat.add_div_right _ hm, Nat.div_eq_of_lt hmod]

theorem shiftTwoBlock_mod {m : Nat} (hm : 0 < m) (s : Nat) (v : Fin (2 * m)) :
    (shiftTwoBlock m hm s v).val % m = (v.val % m + s) % m := by
  unfold shiftTwoBlock
  simp only
  rw [Nat.mul_comm (v.val / m) m, Nat.mul_add_mod, Nat.mod_mod]

theorem twoBlockAdj_shift {m : Nat} (hm : 0 < m) (d11 d12 : Nat → Bool) (s : Nat)
    (u v : Fin (2 * m)) :
    twoBlockAdj m d11 d12 (shiftTwoBlock m hm s u) (shiftTwoBlock m hm s v) =
      twoBlockAdj m d11 d12 u v := by
  dsimp only [twoBlockAdj]
  rw [shiftTwoBlock_div hm s u, shiftTwoBlock_div hm s v,
      shiftTwoBlock_mod hm s u, shiftTwoBlock_mod hm s v]
  rw [mod_sub_shift hm (Nat.mod_lt u.val hm) (Nat.mod_lt v.val hm),
      mod_sub_shift hm (Nat.mod_lt v.val hm) (Nat.mod_lt u.val hm)]

theorem shiftTwoBlock_injective {m : Nat} (hm : 0 < m) (s : Nat) (u v : Fin (2 * m)) :
    shiftTwoBlock m hm s u = shiftTwoBlock m hm s v ↔ u = v := by
  constructor
  · intro h
    have hdiv : u.val / m = v.val / m := by
      have := congrArg (fun x => x.val / m) h
      simpa only [shiftTwoBlock_div] using this
    have hmod : (u.val % m + s) % m = (v.val % m + s) % m := by
      have := congrArg (fun x => x.val % m) h
      simpa only [shiftTwoBlock_mod] using this
    have hmod_eq : u.val % m = v.val % m :=
      mod_add_cancel hm (Nat.mod_lt u.val hm) (Nat.mod_lt v.val hm) hmod
    apply Fin.ext
    have hu := Nat.div_add_mod u.val m
    have hv := Nat.div_add_mod v.val m
    rw [hdiv, hmod_eq] at hu
    omega
  · intro h; subst h; rfl

theorem twoBlockGraph_compl_shift {m : Nat} (hm : 0 < m) (d11 d12 : Nat → Bool)
    (hd0 : d11 0 = false) (hdsym : ∀ d : Fin m, d11 ((m - d.val) % m) = d11 d.val)
    (s : Nat) (u v : Fin (2 * m)) :
    (twoBlockGraph m hm d11 d12 hd0 hdsym).compl.adj
        (shiftTwoBlock m hm s u) (shiftTwoBlock m hm s v) =
      (twoBlockGraph m hm d11 d12 hd0 hdsym).compl.adj u v := by
  simp only [SimpleGraph.compl, twoBlockGraph]
  rw [twoBlockAdj_shift hm d11 d12 s u v]
  have hne : (shiftTwoBlock m hm s u ≠ shiftTwoBlock m hm s v) ↔ (u ≠ v) :=
    not_congr (shiftTwoBlock_injective hm s u v)
  simp [hne]

theorem finSumNat_shiftTwoBlock {m : Nat} (hm : 0 < m) (s : Nat) (f : Fin (2 * m) → Nat) :
    finSumNat (fun w => f (shiftTwoBlock m hm s w)) = finSumNat f := by
  rw [finSumNat_two_blocks, finSumNat_two_blocks f]
  congr 1
  · have h0 : ∀ i : Fin m,
        shiftTwoBlock m hm s ⟨i.val, by omega⟩ =
          ⟨(i.val + s) % m, by have := Nat.mod_lt (i.val + s) hm; omega⟩ := by
      intro i
      apply Fin.ext
      unfold shiftTwoBlock
      simp [Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
    rw [finSumNat_congr (fun i => by rw [h0 i])]
    exact finSumNat_shift hm s (fun i : Fin m => f ⟨i.val, by omega⟩)
  · have h1 : ∀ i : Fin m,
        shiftTwoBlock m hm s ⟨m + i.val, by omega⟩ =
          ⟨m + (i.val + s) % m, by have := Nat.mod_lt (i.val + s) hm; omega⟩ := by
      intro i
      apply Fin.ext
      unfold shiftTwoBlock
      have hdiv : (m + i.val) / m = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ hm, Nat.div_eq_of_lt i.isLt]
      have hmod : (m + i.val) % m = i.val := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
      simp [hdiv, hmod]
    rw [finSumNat_congr (fun i => by rw [h1 i])]
    exact finSumNat_shift hm s (fun i : Fin m => f ⟨m + i.val, by omega⟩)

/-- Canonical anchor vertex `(b, 0)` corresponding to shifting `u` to index `0` in its block. -/
def anchorVertex (m : Nat) (hm : 0 < m) (b : Fin 2) : Fin (2 * m) :=
  ⟨b.val * m, by
    have hb : b.val = 0 ∨ b.val = 1 := by have := b.isLt; omega
    rcases hb with h | h
    · rw [h, Nat.zero_mul]; omega
    · rw [h, Nat.one_mul]; omega⟩

/-- Symmetry-reduced verification theorem for `twoBlockGraph`:
    Checking `BookRamseyFree` on ALL `(2m)^2` pairs reduces EXACTLY to checking ONLY the
    `4 * m` pairs `(anchor(b), v)` for `b ∈ {0, 1}` and `v ∈ Fin (2 * m)`! -/
theorem twoBlockGraph_bookRamseyFree_of_anchors {m : Nat} (hm : 0 < m)
    (d11 d12 : Nat → Bool)
    (hd0 : d11 0 = false)
    (hdsym : ∀ d : Fin m, d11 ((m - d.val) % m) = d11 d.val)
    (s t : Nat)
    (hred : ∀ (b : Fin 2) (v : Fin (2 * m)),
      (twoBlockGraph m hm d11 d12 hd0 hdsym).adj (anchorVertex m hm b) v = true →
        commonNeighbors (twoBlockGraph m hm d11 d12 hd0 hdsym) (anchorVertex m hm b) v < s)
    (hblue : ∀ (b : Fin 2) (v : Fin (2 * m)),
      (twoBlockGraph m hm d11 d12 hd0 hdsym).compl.adj (anchorVertex m hm b) v = true →
        commonNeighbors (twoBlockGraph m hm d11 d12 hd0 hdsym).compl (anchorVertex m hm b) v < t) :
    BookRamseyFree (twoBlockGraph m hm d11 d12 hd0 hdsym) s t := by
  let G := twoBlockGraph m hm d11 d12 hd0 hdsym
  have hshift_u : ∀ u : Fin (2 * m),
      shiftTwoBlock m hm (m - u.val % m) u =
        anchorVertex m hm ⟨u.val / m, div_lt_two_of_lt_two_mul hm u.isLt⟩ := by
    intro u
    apply Fin.ext
    unfold shiftTwoBlock anchorVertex
    simp only
    have hlt := Nat.mod_lt u.val hm
    have hmod : (u.val % m + (m - u.val % m)) % m = 0 := by
      have : u.val % m + (m - u.val % m) = m := by omega
      rw [this, Nat.mod_self]
    rw [hmod, Nat.add_zero]
  constructor
  · rintro ⟨u, v, huv, hcn⟩
    let sh := m - u.val % m
    let u' := shiftTwoBlock m hm sh u
    let v' := shiftTwoBlock m hm sh v
    have hu' : u' = anchorVertex m hm ⟨u.val / m, div_lt_two_of_lt_two_mul hm u.isLt⟩ := hshift_u u
    have huv' : G.adj u' v' = true := by
      change twoBlockAdj m d11 d12 (shiftTwoBlock m hm sh u) (shiftTwoBlock m hm sh v) = true
      rw [twoBlockAdj_shift hm d11 d12 sh u v]
      exact huv
    have hcn_eq : commonNeighbors G u' v' = commonNeighbors G u v := by
      unfold commonNeighbors
      rw [← finSumNat_shiftTwoBlock hm sh]
      apply finSumNat_congr
      intro w
      change (if twoBlockAdj m d11 d12 (shiftTwoBlock m hm sh u) (shiftTwoBlock m hm sh w) &&
                 twoBlockAdj m d11 d12 (shiftTwoBlock m hm sh v) (shiftTwoBlock m hm sh w)
              then 1 else 0) = _
      rw [twoBlockAdj_shift, twoBlockAdj_shift]
      rfl
    rw [hu'] at huv' hcn_eq
    have hlt := hred ⟨u.val / m, div_lt_two_of_lt_two_mul hm u.isLt⟩ v' huv'
    dsimp only [G] at hcn_eq
    omega
  · rintro ⟨u, v, huv, hcn⟩
    let sh := m - u.val % m
    let u' := shiftTwoBlock m hm sh u
    let v' := shiftTwoBlock m hm sh v
    have hu' : u' = anchorVertex m hm ⟨u.val / m, div_lt_two_of_lt_two_mul hm u.isLt⟩ := hshift_u u
    have huv' : G.compl.adj u' v' = true := by
      change (twoBlockGraph m hm d11 d12 hd0 hdsym).compl.adj
        (shiftTwoBlock m hm sh u) (shiftTwoBlock m hm sh v) = true
      rw [twoBlockGraph_compl_shift hm d11 d12 hd0 hdsym sh u v]
      exact huv
    have hcn_eq : commonNeighbors G.compl u' v' = commonNeighbors G.compl u v := by
      unfold commonNeighbors
      rw [← finSumNat_shiftTwoBlock hm sh]
      apply finSumNat_congr
      intro w
      simp only [G, u', v', twoBlockGraph_compl_shift]
    rw [hu'] at huv' hcn_eq
    have hlt := hblue ⟨u.val / m, div_lt_two_of_lt_two_mul hm u.isLt⟩ v' huv'
    dsimp only [G] at hcn_eq
    omega

end RamseyProofs
