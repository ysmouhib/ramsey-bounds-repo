/-
  RamseyProofs.BitmaskVerify
  Pure-kernel bitmask graph representation, nibble-accelerated `popcount`,
  and sound `Nat.log2`-jumping bitmask-pruned clique absence verifier.
  Enables 100% kernel-checked (`decide` / `rfl`, zero `native_decide`) proofs for:
    - 2-block-circulant book Ramsey witnesses (`N = 84, 88, 92`)
    - General book Ramsey witnesses (`N = 45`, Mathon SRG)
    - Classical `R(5, 5) ≥ 43` (`N = 42`, `K_5`-free in Red and Blue)
    - Nearly classical `R(K_4 - e, K_8) ≥ 36` (`N = 35`, `J_4`-free Red, `K_8`-free Blue)
-/
import RamseyProofs.Basic

namespace RamseyProofs

/-- Bitmask of the lowest `k` bits `{0, ..., k - 1}`. -/
def lowMask (k : Nat) : Nat := (1 <<< k) - 1

theorem lowMask_eq_two_pow_sub_one (k : Nat) : lowMask k = 2 ^ k - 1 := by
  unfold lowMask
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem testBit_lowMask (k i : Nat) : (lowMask k).testBit i = decide (i < k) := by
  rw [lowMask_eq_two_pow_sub_one]
  exact Nat.testBit_two_pow_sub_one k i

theorem lt_two_pow_of_and_lowMask (mask k : Nat) : (mask &&& lowMask k) < 2 ^ k := by
  have hle : (mask &&& lowMask k) ≤ lowMask k := Nat.and_le_right
  have hlm : lowMask k = 2 ^ k - 1 := lowMask_eq_two_pow_sub_one k
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

/-- 4-bit nibble popcount table. -/
def pop4 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | _ => 0

/-- Exact popcount of bits `0 .. 4 * chunks - 1` of `mask` in `chunks` steps. -/
def popNibble (mask : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => pop4 (mask &&& 15) + popNibble (mask >>> 4) c

/-- Reference bit-by-bit popcount of `k` bits starting at offset `off`. -/
def popBitsFrom (mask off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if mask.testBit off then 1 else 0) + popBitsFrom mask (off + 1) k

theorem popBitsFrom_add (mask off a b : Nat) :
    popBitsFrom mask off (a + b) = popBitsFrom mask off a + popBitsFrom mask (off + a) b := by
  induction a generalizing off with
  | zero => simp [popBitsFrom]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [popBitsFrom]
    rw [ih (off + 1)]
    have h2 : off + 1 + a = off + (a + 1) := by omega
    rw [h2]
    omega

theorem popBitsFrom_shiftRight (mask off k : Nat) :
    popBitsFrom mask (off + 4) k = popBitsFrom (mask >>> 4) off k := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    simp only [popBitsFrom]
    rw [Nat.testBit_shiftRight]
    have h1 : 4 + off = off + 4 := by omega
    rw [h1, ih (off + 1)]

private theorem pop4_spec : ∀ n : Fin 16,
    pop4 n.val =
      (if n.val.testBit 0 then 1 else 0) +
      ((if n.val.testBit 1 then 1 else 0) +
      ((if n.val.testBit 2 then 1 else 0) +
      ((if n.val.testBit 3 then 1 else 0) + 0))) := by
  decide

theorem pop4_and_15 (mask : Nat) : pop4 (mask &&& 15) = popBitsFrom mask 0 4 := by
  have hlt : mask &&& 15 < 16 := by
    have : mask &&& 15 ≤ 15 := Nat.and_le_right
    omega
  have hsp := pop4_spec ⟨mask &&& 15, hlt⟩
  simp only at hsp
  rw [hsp]
  have hbit : ∀ j : Nat, j < 4 → (mask &&& 15).testBit j = mask.testBit j := by
    intro j hj
    rw [Nat.testBit_and]
    have h15 : (15 : Nat).testBit j = true := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rw [h15, Bool.and_true]
  simp only [popBitsFrom, hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega)]

theorem popNibble_eq_popBitsFrom (mask chunks : Nat) :
    popNibble mask chunks = popBitsFrom mask 0 (4 * chunks) := by
  induction chunks generalizing mask with
  | zero => rfl
  | succ c ih =>
    simp only [popNibble]
    have h4 : 4 * (c + 1) = 4 + 4 * c := by omega
    rw [h4, popBitsFrom_add, pop4_and_15, ih (mask >>> 4)]
    have hshift := popBitsFrom_shiftRight mask 0 (4 * c)
    congr 1
    simpa only [Nat.zero_add] using hshift.symm

theorem popBitsFrom_eq_finSumNat (mask N : Nat) :
    popBitsFrom mask 0 N = finSumNat (fun w : Fin N => if mask.testBit w.val then 1 else 0) := by
  have haux : ∀ (k : Nat) (hk : k ≤ N),
      popBitsFrom mask 0 k =
        finSumNatAux (fun w : Fin N => if mask.testBit w.val then 1 else 0) k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hsplit := popBitsFrom_add mask 0 k 1
      rw [hsplit]
      simp only [popBitsFrom, Nat.zero_add, Nat.add_zero, finSumNatAux]
      rw [ih (Nat.le_of_succ_le hk)]
  exact haux N (Nat.le_refl N)

theorem popBitsFrom_zero_tail (mask a b : Nat)
    (hzero : ∀ i, a ≤ i → mask.testBit i = false) :
    popBitsFrom mask a b = 0 := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    simp only [popBitsFrom, hzero a (Nat.le_refl a), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (a + 1) (fun i hi => hzero i (by omega))

theorem popNibble_lowMask_eq_finSumNat (mask N chunks : Nat) (hN : N ≤ 4 * chunks) :
    popNibble (mask &&& lowMask N) chunks =
      finSumNat (fun w : Fin N => if mask.testBit w.val then 1 else 0) := by
  rw [popNibble_eq_popBitsFrom]
  have h4 : 4 * chunks = N + (4 * chunks - N) := by omega
  rw [h4, popBitsFrom_add]
  have htail : popBitsFrom (mask &&& lowMask N) (0 + N) (4 * chunks - N) = 0 := by
    apply popBitsFrom_zero_tail
    intro i hi
    rw [Nat.testBit_and, testBit_lowMask]
    have hnot : ¬ (i < N) := by omega
    simp [hnot]
  rw [htail, Nat.add_zero, popBitsFrom_eq_finSumNat]
  apply finSumNat_congr
  intro w
  rw [Nat.testBit_and, testBit_lowMask]
  simp [w.isLt]

/-! ### Bitmask-backed `SimpleGraph` and Fast Book Verification -/

/-- Construct a `SimpleGraph N` directly from a row-bitmask function `row : Nat → Nat`. -/
def bitmaskGraph (N : Nat) (row : Nat → Nat)
    (hsym : ∀ u v : Fin N, (row u.val).testBit v.val = (row v.val).testBit u.val)
    (hloop : ∀ u : Fin N, (row u.val).testBit u.val = false) : SimpleGraph N where
  adj u v := (row u.val).testBit v.val
  symm := hsym
  loopless := hloop

theorem commonNeighbors_bitmaskGraph {N : Nat} (row : Nat → Nat)
    (hsym : ∀ u v : Fin N, (row u.val).testBit v.val = (row v.val).testBit u.val)
    (hloop : ∀ u : Fin N, (row u.val).testBit u.val = false)
    (chunks : Nat) (hN : N ≤ 4 * chunks) (u v : Fin N) :
    commonNeighbors (bitmaskGraph N row hsym hloop) u v =
      popNibble ((row u.val &&& row v.val) &&& lowMask N) chunks := by
  rw [popNibble_lowMask_eq_finSumNat _ N chunks hN]
  unfold commonNeighbors bitmaskGraph
  apply finSumNat_congr
  intro w
  rw [Nat.testBit_and]

theorem commonNeighbors_bitmaskGraph_compl {N : Nat} (row rowB : Nat → Nat)
    (hsym : ∀ u v : Fin N, (row u.val).testBit v.val = (row v.val).testBit u.val)
    (hloop : ∀ u : Fin N, (row u.val).testBit u.val = false)
    (hcompl : ∀ u v : Fin N, (rowB u.val).testBit v.val = (decide (u ≠ v) && !(row u.val).testBit v.val))
    (chunks : Nat) (hN : N ≤ 4 * chunks) (u v : Fin N) :
    commonNeighbors (bitmaskGraph N row hsym hloop).compl u v =
      popNibble ((rowB u.val &&& rowB v.val) &&& lowMask N) chunks := by
  rw [popNibble_lowMask_eq_finSumNat _ N chunks hN]
  unfold commonNeighbors SimpleGraph.compl bitmaskGraph
  apply finSumNat_congr
  intro w
  rw [Nat.testBit_and, hcompl u w, hcompl v w]

/-- Fast bitmask-accelerated `BookRamseyFree` theorem for any `bitmaskGraph N`.
    Checks only `u < v` using symmetry and nibble-popcount! -/
theorem bitmaskGraph_bookRamseyFree {N : Nat} (row rowB : Nat → Nat)
    (hsym : ∀ u v : Fin N, (row u.val).testBit v.val = (row v.val).testBit u.val)
    (hloop : ∀ u : Fin N, (row u.val).testBit u.val = false)
    (hcompl : ∀ u v : Fin N, (rowB u.val).testBit v.val = (decide (u ≠ v) && !(row u.val).testBit v.val))
    (chunks s t : Nat) (hN : N ≤ 4 * chunks)
    (hcheck : ∀ u v : Fin N, u.val < v.val →
      if (row u.val).testBit v.val then
        popNibble ((row u.val &&& row v.val) &&& lowMask N) chunks < s
      else
        popNibble ((rowB u.val &&& rowB v.val) &&& lowMask N) chunks < t) :
    BookRamseyFree (bitmaskGraph N row hsym hloop) s t := by
  let G := bitmaskGraph N row hsym hloop
  have hcn_symm : ∀ (H : SimpleGraph N) (u v : Fin N),
      commonNeighbors H u v = commonNeighbors H v u := by
    intro H u v
    unfold commonNeighbors
    apply finSumNat_congr
    intro w
    rw [Bool.and_comm]
  constructor
  · rintro ⟨u, v, huv, hge⟩
    have hne : u ≠ v := by intro h; subst h; have := G.loopless u; rw [this] at huv; cases huv
    have hlt : u.val < v.val ∨ v.val < u.val := by
      have : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
    rcases hlt with h1 | h2
    · have hc := hcheck u v h1
      have hru : (row u.val).testBit v.val = true := huv
      simp only [hru, ↓reduceIte] at hc
      rw [← commonNeighbors_bitmaskGraph row hsym hloop chunks hN u v] at hc
      omega
    · have hc := hcheck v u h2
      have hrv : (row v.val).testBit u.val = true := by rw [← hsym u v]; exact huv
      simp only [hrv, ↓reduceIte] at hc
      rw [← commonNeighbors_bitmaskGraph row hsym hloop chunks hN v u, hcn_symm G v u] at hc
      dsimp only [G] at hc
      omega
  · rintro ⟨u, v, huv, hge⟩
    have hne : u ≠ v := by intro h; subst h; have := G.compl.loopless u; rw [this] at huv; cases huv
    have hrf : (row u.val).testBit v.val = false := by
      unfold SimpleGraph.compl bitmaskGraph at huv
      simp [hne] at huv
      exact huv
    have hlt : u.val < v.val ∨ v.val < u.val := by
      have : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
    rcases hlt with h1 | h2
    · have hc := hcheck u v h1
      simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hc
      rw [← commonNeighbors_bitmaskGraph_compl row rowB hsym hloop hcompl chunks hN u v] at hc
      omega
    · have hc := hcheck v u h2
      have hrf2 : (row v.val).testBit u.val = false := by rw [← hsym u v]; exact hrf
      simp only [hrf2, Bool.false_eq_true, ↓reduceIte] at hc
      rw [← commonNeighbors_bitmaskGraph_compl row rowB hsym hloop hcompl chunks hN v u,
          hcn_symm G.compl v u] at hc
      dsimp only [G] at hc
      omega

/-- Fast anchor-row equivalence for `twoBlockGraph`:
    If `rowA : Fin 2 → Nat` and `rowB : Fin 2 → Nat` store the `2m`-bit adjacency masks
    of the 2 anchor vertices, and `rowAll : Nat → Nat` / `rowAllB : Nat → Nat` match
    `G.adj` / `G.compl.adj`, we compute anchor common neighbors via `popNibble`! -/
theorem commonNeighbors_eq_popNibble {N : Nat} (G : SimpleGraph N) (m1 m2 : Nat)
    (chunks : Nat) (hN : N ≤ 4 * chunks) (u v : Fin N)
    (h1 : ∀ w : Fin N, G.adj u w = m1.testBit w.val)
    (h2 : ∀ w : Fin N, G.adj v w = m2.testBit w.val) :
    commonNeighbors G u v = popNibble ((m1 &&& m2) &&& lowMask N) chunks := by
  rw [popNibble_lowMask_eq_finSumNat _ N chunks hN]
  unfold commonNeighbors
  apply finSumNat_congr
  intro w
  rw [h1 w, h2 w, Nat.testBit_and]

/-! ### Sound Bitmask-Pruned Clique Absence Verifier (`noCliqueAux`) -/

/-- Existence of a strictly decreasing `k`-clique `v_1 > v_2 > ... > v_k` inside `mask ∩ [0, lim)`. -/
def HasOrderedClique (row : Nat → Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | k + 1, mask, lim =>
    ∃ v : Nat, v < lim ∧ mask.testBit v = true ∧
      HasOrderedClique row k (mask &&& row v) v

theorem hasOrderedClique_mono {row : Nat → Nat} {k m1 m2 lim1 lim2 : Nat}
    (hm : ∀ i, i < lim1 → m1.testBit i = true → m2.testBit i = true)
    (hlim : lim1 ≤ lim2)
    (h : HasOrderedClique row k m1 lim1) :
    HasOrderedClique row k m2 lim2 := by
  induction k generalizing m1 m2 lim1 lim2 with
  | zero => trivial
  | succ k ih =>
    obtain ⟨v, hv, hmv, hrest⟩ := h
    refine ⟨v, by omega, hm v hv hmv, ?_⟩
    apply ih _ (Nat.le_refl v) hrest
    intro i hi hbit
    rw [Nat.testBit_and] at hbit ⊢
    simp only [Bool.and_eq_true] at hbit ⊢
    exact ⟨hm i (by omega) hbit.1, hbit.2⟩

theorem popBitsFrom_mono_mask (m1 m2 off k : Nat)
    (h : ∀ i, off ≤ i → i < off + k → m1.testBit i = true → m2.testBit i = true) :
    popBitsFrom m1 off k ≤ popBitsFrom m2 off k := by
  induction k generalizing off with
  | zero => simp [popBitsFrom]
  | succ k ih =>
    simp only [popBitsFrom]
    have hrest := ih (off + 1) (fun i hi1 hi2 hb => h i (by omega) (by omega) hb)
    cases hm1 : m1.testBit off
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
    · have hm2 := h off (Nat.le_refl off) (by omega) hm1
      simp only [hm2, ↓reduceIte]; omega

theorem hasOrderedClique_le_popBitsFrom {row : Nat → Nat} :
    ∀ (k mask lim : Nat),
      HasOrderedClique row k mask lim → k ≤ popBitsFrom mask 0 lim
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, mask, lim, ⟨v, hv, hmv, hrest⟩ => by
    have hsub := hasOrderedClique_le_popBitsFrom k (mask &&& row v) v hrest
    have hmono : popBitsFrom (mask &&& row v) 0 v ≤ popBitsFrom mask 0 v := by
      apply popBitsFrom_mono_mask
      intro i _ _ hb
      rw [Nat.testBit_and] at hb
      exact (Bool.and_eq_true _ _ |>.mp hb).1
    have hsplit1 : lim = (v + 1) + (lim - (v + 1)) := by omega
    rw [hsplit1, popBitsFrom_add]
    have hsplit2 : v + 1 = v + 1 := rfl
    rw [popBitsFrom_add mask 0 v 1]
    simp only [popBitsFrom, Nat.zero_add, hmv, ↓reduceIte, Nat.add_zero]
    omega

/-- Binary-tree range quantifier checking `p i = true` for all `i ∈ [lo, lo + 2^d)`.
    Max recursion depth is `d` (`≤ 7` for `N ≤ 128`), avoiding `maxRecDepth` completely. -/
def allPow2 (p : Nat → Bool) : (d : Nat) → (lo : Nat) → Bool
  | 0, lo => p lo
  | d + 1, lo => allPow2 p d lo && allPow2 p d (lo + 2 ^ d)

theorem allPow2_sound (p : Nat → Bool) :
    ∀ (d lo : Nat), allPow2 p d lo = true → ∀ i : Nat, lo ≤ i → i < lo + 2 ^ d → p i = true
  | 0, lo, h, i, hlo, hhi => by
    simp only [allPow2] at h
    have : i = lo := by omega
    rw [this]; exact h
  | d + 1, lo, h, i, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hmid : i < lo + 2 ^ d
    · exact allPow2_sound p d lo h.1 i hlo hmid
    · exact allPow2_sound p d (lo + 2 ^ d) h.2 i (by omega) (by omega)

theorem forall_fin_of_allPow2 {N d : Nat} (hNd : N ≤ 2 ^ d) (p : Fin N → Bool)
    (h : allPow2 (fun i => if hi : i < N then p ⟨i, hi⟩ else true) d 0 = true) :
    ∀ x : Fin N, p x = true := by
  intro x
  have h1 := allPow2_sound _ d 0 h x.val (Nat.zero_le _) (by omega)
  simp [x.isLt] at h1
  exact h1

/-- Single binary-search step for `msb64`. -/
def msbStep (m k : Nat) : Nat × Nat :=
  if m >>> k == 0 then (m, 0) else (m >>> k, k)

/-- Pure-kernel `O(1)` highest-set-bit for `0 < m < 2^64` (6 shifts, zero `WellFounded.fix`). -/
def msb64 (m : Nat) : Nat :=
  let p1 := msbStep m 32
  let p2 := msbStep p1.1 16
  let p3 := msbStep p2.1 8
  let p4 := msbStep p3.1 4
  let p5 := msbStep p4.1 2
  let p6 := msbStep p5.1 1
  p1.2 + (p2.2 + (p3.2 + (p4.2 + (p5.2 + p6.2))))

private theorem msbStep_bounds (m k : Nat) (hpos : 0 < m) (hlt : m < 2 ^ (2 * k)) :
    let p := msbStep m k
    0 < p.1 ∧ p.1 < 2 ^ k ∧
    (∀ b : Nat, 2 ^ b ≤ p.1 → 2 ^ (p.2 + b) ≤ m) ∧
    (∀ b : Nat, p.1 < 2 ^ b → m < 2 ^ (p.2 + b)) := by
  have hdiv : m >>> k = m / 2 ^ k := Nat.shiftRight_eq_div_pow m k
  have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
  have h22k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by
    rw [← Nat.pow_add]; congr 1; omega
  unfold msbStep
  by_cases hnz : m >>> k = 0
  · simp only [hnz, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
    have hq0 : m / 2 ^ k = 0 := by rwa [← hdiv]
    have hmk : m < 2 ^ k := (Nat.div_eq_zero_iff_lt h2k).mp hq0
    exact ⟨hpos, hmk, fun _ h => h, fun _ h => h⟩
  · have hb : (m >>> k == 0) = false := beq_false_of_ne hnz
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hqpos : 0 < m / 2 ^ k := Nat.pos_of_ne_zero (by rwa [← hdiv])
    have hqlt : m / 2 ^ k < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul h2k, h22k]; exact hlt
    refine ⟨by rwa [hdiv], by rwa [hdiv], ?_, ?_⟩
    · intro b hb
      rw [hdiv] at hb
      have hmul : 2 ^ k * 2 ^ b ≤ 2 ^ k * (m / 2 ^ k) := Nat.mul_le_mul_left (2 ^ k) hb
      have hdm : 2 ^ k * (m / 2 ^ k) ≤ m := Nat.mul_div_le m (2 ^ k)
      rw [Nat.pow_add]; omega
    · intro b hb
      rw [hdiv] at hb
      have hle : m / 2 ^ k + 1 ≤ 2 ^ b := hb
      have hmul : 2 ^ k * (m / 2 ^ k + 1) ≤ 2 ^ k * 2 ^ b := Nat.mul_le_mul_left (2 ^ k) hle
      have hrem : m < 2 ^ k * (m / 2 ^ k) + 2 ^ k := by
        have h1 := Nat.div_add_mod m (2 ^ k)
        have h2 := Nat.mod_lt m h2k
        omega
      rw [Nat.pow_add]
      have hdist : 2 ^ k * (m / 2 ^ k + 1) = 2 ^ k * (m / 2 ^ k) + 2 ^ k := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

theorem msb64_bounds (m : Nat) (hpos : 0 < m) (hlt : m < 2 ^ 64) :
    2 ^ msb64 m ≤ m ∧ m < 2 ^ (msb64 m + 1) := by
  have s1 := msbStep_bounds m 32 hpos hlt
  have s2 := msbStep_bounds (msbStep m 32).1 16 s1.1 s1.2.1
  have s3 := msbStep_bounds (msbStep (msbStep m 32).1 16).1 8 s2.1 s2.2.1
  have s4 := msbStep_bounds (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4 s3.1 s3.2.1
  have s5 := msbStep_bounds (msbStep (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4).1 2 s4.1 s4.2.1
  have s6 := msbStep_bounds (msbStep (msbStep (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4).1 2).1 1 s5.1 s5.2.1
  have hm6 : (msbStep (msbStep (msbStep (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4).1 2).1 1).1 = 1 := by
    have h1 := s6.1; have h2 := s6.2.1; omega
  have hlo6 := s6.2.2.1 0 (by rw [hm6]; decide)
  have hhi6 := s6.2.2.2 1 (by rw [hm6]; decide)
  have hlo5 := s5.2.2.1 _ hlo6
  have hhi5 := s5.2.2.2 _ hhi6
  have hlo4 := s4.2.2.1 _ hlo5
  have hhi4 := s4.2.2.2 _ hhi5
  have hlo3 := s3.2.2.1 _ hlo4
  have hhi3 := s3.2.2.2 _ hhi4
  have hlo2 := s2.2.2.1 _ hlo3
  have hhi2 := s2.2.2.2 _ hhi3
  have hlo1 := s1.2.2.1 _ hlo2
  have hhi1 := s1.2.2.2 _ hhi2
  unfold msb64
  refine ⟨?_, ?_⟩
  · simpa only [Nat.add_zero] using hlo1
  · have he :
        (msbStep m 32).2 + ((msbStep (msbStep m 32).1 16).2 +
        ((msbStep (msbStep (msbStep m 32).1 16).1 8).2 +
        ((msbStep (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4).2 +
        ((msbStep (msbStep (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4).1 2).2 +
        ((msbStep (msbStep (msbStep (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4).1 2).1 1).2 + 1))))) =
        (msbStep m 32).2 + ((msbStep (msbStep m 32).1 16).2 +
        ((msbStep (msbStep (msbStep m 32).1 16).1 8).2 +
        ((msbStep (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4).2 +
        ((msbStep (msbStep (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4).1 2).2 +
        (msbStep (msbStep (msbStep (msbStep (msbStep (msbStep m 32).1 16).1 8).1 4).1 2).1 1).2)))) + 1 := by omega
    rwa [← he]

/-- Inner loop: structurally recursive ONLY on `fuel` (zero `WellFounded.fix`, reduces in kernel!). -/
def noCliqueLoop (step : Nat → Nat → Bool) (chunks need : Nat) :
    (fuel : Nat) → (mask : Nat) → (lim : Nat) → Bool
  | 0, _, _ => false
  | fuel + 1, mask, lim =>
    let m := mask &&& lowMask lim
    if m == 0 then true
    else if popNibble m chunks < need then true
    else
      let v := msb64 m
      step m v && noCliqueLoop step chunks need fuel m v

/-- Outer clique checker: structurally recursive ONLY on `k` (zero `WellFounded.fix`). -/
def noCliqueAux (row : Nat → Nat) (chunks : Nat) : (k : Nat) → (mask : Nat) → (lim : Nat) → Bool
  | 0, _, _ => false
  | 1, mask, lim => (mask &&& lowMask lim) == 0
  | k + 2, mask, lim =>
    noCliqueLoop (fun m v => noCliqueAux row chunks (k + 1) (m &&& row v) v) chunks (k + 2) lim mask lim

theorem noCliqueLoop_sound (row : Nat → Nat) (chunks k : Nat) (step : Nat → Nat → Bool)
    (hstep : ∀ m v : Nat, v ≤ 64 → v ≤ 4 * chunks → step m v = true →
      ¬ HasOrderedClique row (k + 1) (m &&& row v) v) :
    ∀ (fuel mask lim : Nat),
      lim ≤ 64 →
      lim ≤ 4 * chunks →
      noCliqueLoop step chunks (k + 2) fuel mask lim = true →
      ¬ HasOrderedClique row (k + 2) mask lim
  | 0, _, _, _, _, hchk => by simp [noCliqueLoop] at hchk
  | fuel + 1, mask, lim, hlim64, hlim, hchk => by
    simp only [noCliqueLoop] at hchk
    let m := mask &&& lowMask lim
    have hm_def : m = mask &&& lowMask lim := rfl
    by_cases hm0 : m = 0
    · rintro ⟨u, hu, hmu, _⟩
      have hb : m.testBit u = true := by
        rw [hm_def, Nat.testBit_and, testBit_lowMask, hmu]; simp [hu]
      rw [hm0, Nat.zero_testBit] at hb
      cases hb
    · have hm0b : (m == 0) = false := beq_false_of_ne hm0
      change (if (m == 0) = true then true
              else if popNibble m chunks < k + 2 then true
              else step m (msb64 m) && noCliqueLoop step chunks (k + 2) fuel m (msb64 m)) = true at hchk
      simp only [hm0b, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hpop : popNibble m chunks < k + 2
      · intro hcl
        have hle := hasOrderedClique_le_popBitsFrom (k + 2) mask lim hcl
        have heq : popNibble m chunks = popBitsFrom mask 0 lim := by
          rw [hm_def, popNibble_lowMask_eq_finSumNat mask lim chunks hlim, popBitsFrom_eq_finSumNat]
        omega
      · simp only [hpop, ↓reduceIte, Bool.and_eq_true] at hchk
        let v := msb64 m
        have hv_def : v = msb64 m := rfl
        have hm_lt_lim : m < 2 ^ lim := by rw [hm_def]; exact lt_two_pow_of_and_lowMask mask lim
        have hm_lt_64 : m < 2 ^ 64 := by
          have := Nat.pow_le_pow_right (n := 2) (by omega) hlim64; omega
        have hmsb := msb64_bounds m (by omega) hm_lt_64
        have hv_lt : v < lim := by
          have hv_le : 2 ^ v ≤ m := by rw [hv_def]; exact hmsb.1
          by_cases hge : lim ≤ v
          · have hpow : 2 ^ lim ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hge
            omega
          · omega
        have hv_bound : ∀ u : Nat, m.testBit u = true → u ≤ v := by
          intro u hu
          have hm_lt : m < 2 ^ (v + 1) := by rw [hv_def]; exact hmsb.2
          by_cases hgt : v + 1 ≤ u
          · have hpow : 2 ^ (v + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hgt
            have hlt_u : m < 2 ^ u := by omega
            have hfalse := Nat.testBit_lt_two_pow hlt_u
            rw [hfalse] at hu; cases hu
          · omega
        rintro ⟨u, hu, hmu, hrest⟩
        have hmu_m : m.testBit u = true := by
          rw [hm_def, Nat.testBit_and, testBit_lowMask, hmu]; simp [hu]
        have hu_le_v : u ≤ v := hv_bound u hmu_m
        by_cases huv : u = v
        · rw [huv] at hrest
          have hrest_m : HasOrderedClique row (k + 1) (m &&& row v) v := by
            apply hasOrderedClique_mono _ (Nat.le_refl v) hrest
            intro i hi hbit
            rw [Nat.testBit_and] at hbit ⊢
            simp only [Bool.and_eq_true] at hbit ⊢
            refine ⟨?_, hbit.2⟩
            rw [hm_def, Nat.testBit_and, testBit_lowMask]
            simp [hbit.1, (by omega : i < lim)]
          exact hstep m v (by omega) (by omega) hchk.1 hrest_m
        · have hu_lt_v : u < v := by omega
          have hcl_m : HasOrderedClique row (k + 2) m v := by
            refine ⟨u, hu_lt_v, hmu_m, ?_⟩
            apply hasOrderedClique_mono _ (Nat.le_refl u) hrest
            intro i hi hbit
            rw [Nat.testBit_and] at hbit ⊢
            simp only [Bool.and_eq_true] at hbit ⊢
            refine ⟨?_, hbit.2⟩
            rw [hm_def, Nat.testBit_and, testBit_lowMask]
            simp [hbit.1, (by omega : i < lim)]
          exact noCliqueLoop_sound row chunks k step hstep fuel m v (by omega) (by omega) hchk.2 hcl_m

/-- Master soundness theorem for `noCliqueAux` (`lim ≤ 64` and `lim ≤ 4 * chunks`). -/
theorem noCliqueAux_sound (row : Nat → Nat) (chunks : Nat) :
    ∀ (k mask lim : Nat),
      lim ≤ 64 →
      lim ≤ 4 * chunks →
      noCliqueAux row chunks k mask lim = true →
      ¬ HasOrderedClique row k mask lim
  | 0, _, _, _, _, hchk => by simp [noCliqueAux] at hchk
  | 1, mask, lim, _, _, hchk => by
    simp only [noCliqueAux, beq_iff_eq] at hchk
    rintro ⟨v, hv, hmv, _⟩
    have hb : (mask &&& lowMask lim).testBit v = true := by
      rw [Nat.testBit_and, testBit_lowMask, hmv]; simp [hv]
    rw [hchk, Nat.zero_testBit] at hb
    cases hb
  | k + 2, mask, lim, hlim64, hlim, hchk => by
    simp only [noCliqueAux] at hchk
    exact noCliqueLoop_sound row chunks k
      (fun m v => noCliqueAux row chunks (k + 1) (m &&& row v) v)
      (fun m v hv64 hv4 hs => noCliqueAux_sound row chunks (k + 1) (m &&& row v) v hv64 hv4 hs)
      lim mask lim hlim64 hlim hchk

/-! ### Reducing `HasK5` / `HasK8` to `HasOrderedClique` via list maximum extraction -/

/-- Any pairwise-distinct, pairwise-adjacent list `L` of length `k` inside `mask ∩ [0, lim)`
    yields a `HasOrderedClique row k mask lim`. -/
theorem hasOrderedClique_of_list {row : Nat → Nat} :
    ∀ (k : Nat) (L : List Nat) (mask lim : Nat),
      L.length = k →
      L.Nodup →
      (∀ x ∈ L, x < lim ∧ mask.testBit x = true) →
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → (row x).testBit y = true) →
      HasOrderedClique row k mask lim
  | 0, _, _, _, _, _, _, _ => trivial
  | k + 1, L, mask, lim, hlen, hnodup, hmem, hadj => by
    -- Extract the unique maximum element `v` of the non-empty list `L`
    have hmax_ex : ∀ (xs : List Nat), xs ≠ [] →
        ∃ v ∈ xs, ∀ y ∈ xs, y ≤ v := by
      intro xs hne
      induction xs with
      | nil => contradiction
      | cons a tl ih =>
        cases tl with
        | nil => exact ⟨a, List.Mem.head _, fun y hy => by
            cases hy with | head => exact Nat.le_refl a | tail _ h => cases h⟩
        | cons b tl2 =>
          obtain ⟨v, hv, hle⟩ := ih (by simp)
          by_cases hav : v ≤ a
          · refine ⟨a, List.Mem.head _, fun y hy => ?_⟩
            cases hy with
            | head => exact Nat.le_refl a
            | tail _ hyt => exact Nat.le_trans (hle y hyt) hav
          · refine ⟨v, List.Mem.tail _ hv, fun y hy => ?_⟩
            cases hy with
            | head => omega
            | tail _ hyt => exact hle y hyt
    have hne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    obtain ⟨v, hv_in, hv_max⟩ := hmax_ex L hne
    have hv_props := hmem v hv_in
    refine ⟨v, hv_props.1, hv_props.2, ?_⟩
    let L' := L.filter (fun x => decide (x ≠ v))
    have hL'_mem : ∀ x, x ∈ L' ↔ (x ∈ L ∧ x ≠ v) := by
      intro x; simp [L']
    have hL'_len : L'.length = k := by
      have hfilt_self : ∀ (xs : List Nat) (a : Nat), a ∉ xs →
          xs.filter (fun x => decide (x ≠ a)) = xs := by
        intro xs a ha
        induction xs with
        | nil => rfl
        | cons b bs ih =>
          have hba : b ≠ a := fun h => ha (h ▸ List.Mem.head _)
          have habs : a ∉ bs := fun h => ha (List.Mem.tail _ h)
          simp only [List.filter, ne_eq, hba, not_false_eq_true, decide_true]
          rw [ih habs]
      have hcount : ∀ (xs : List Nat), xs.Nodup → v ∈ xs →
          (xs.filter (fun x => decide (x ≠ v))).length + 1 = xs.length := by
        intro xs hnd hvin
        induction xs with
        | nil => cases hvin
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd
          obtain ⟨ha_notin, htl_nd⟩ := hnd
          by_cases hav : a = v
          · subst hav
            simp only [List.filter, ne_eq, not_true_eq_false, decide_false]
            rw [hfilt_self tl a ha_notin]
            rfl
          · have hvin_tl : v ∈ tl := by
              cases hvin with
              | head => exact absurd rfl hav
              | tail _ h => exact h
            have hrec := ih htl_nd hvin_tl
            simp [List.filter, hav]
            omega
      have hc := hcount L hnodup hv_in
      dsimp only [L']
      omega
    have hL'_nodup : L'.Nodup := by
      have hnd_filt : ∀ (xs : List Nat) (p : Nat → Bool), xs.Nodup → (xs.filter p).Nodup := by
        intro xs p hnd
        induction xs with
        | nil => exact List.nodup_nil
        | cons a tl ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.filter]
          cases hp : p a
          · exact ih hnd.2
          · rw [List.nodup_cons]
            refine ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩
      exact hnd_filt L _ hnodup
    apply hasOrderedClique_of_list k L' (mask &&& row v) v hL'_len hL'_nodup
    · intro x hx
      obtain ⟨hxL, hxv⟩ := (hL'_mem x).mp hx
      have hle := hv_max x hxL
      refine ⟨by omega, ?_⟩
      rw [Nat.testBit_and, (hmem x hxL).2, hadj v hv_in x hxL (Ne.symm hxv)]
      rfl
    · intro x hx y hy hxy
      exact hadj x ((hL'_mem x).mp hx).1 y ((hL'_mem y).mp hy).1 hxy

/-- Convenience wrapper: prove `¬ HasK5 G` from a single pure-kernel `noCliqueAux` check (`N ≤ 64`). -/
theorem not_hasK5_of_noCliqueAux {N : Nat} (G : SimpleGraph N) (row : Nat → Nat)
    (chunks : Nat) (hN64 : N ≤ 64) (hN : N ≤ 4 * chunks)
    (hrow : ∀ u v : Fin N, G.adj u v = (row u.val).testBit v.val)
    (hchk : noCliqueAux row chunks 5 (lowMask N) N = true) :
    ¬ HasK5 G := by
  rintro ⟨a, b, c, d, e, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩
  have hne : ∀ u v : Fin N, G.adj u v = true → u.val ≠ v.val := by
    intro u v huv hval
    have : u = v := Fin.ext hval
    subst this
    rw [G.loopless] at huv; cases huv
  have hsym : ∀ u v : Fin N, G.adj u v = true → G.adj v u = true := by
    intro u v huv; rw [G.symm]; exact huv
  let L : List Nat := [a.val, b.val, c.val, d.val, e.val]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
               List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hne a b hab, hne a c hac, hne a d had, hne a e hae⟩,
           ⟨hne b c hbc, hne b d hbd, hne b e hbe⟩,
           ⟨hne c d hcd, hne c e hce⟩,
           hne d e hde⟩
  have hmem : ∀ x ∈ L, x < N ∧ (lowMask N).testBit x = true := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Fin.isLt _, by rw [testBit_lowMask]; simp⟩
  have hadj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (row x).testBit y = true := by
    intro x hx y hy hxy
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | (rw [← hrow]; exact hab)
      | (rw [← hrow]; exact hac)
      | (rw [← hrow]; exact had)
      | (rw [← hrow]; exact hae)
      | (rw [← hrow]; exact hbc)
      | (rw [← hrow]; exact hbd)
      | (rw [← hrow]; exact hbe)
      | (rw [← hrow]; exact hcd)
      | (rw [← hrow]; exact hce)
      | (rw [← hrow]; exact hde)
      | (rw [← hrow]; exact hsym _ _ hab)
      | (rw [← hrow]; exact hsym _ _ hac)
      | (rw [← hrow]; exact hsym _ _ had)
      | (rw [← hrow]; exact hsym _ _ hae)
      | (rw [← hrow]; exact hsym _ _ hbc)
      | (rw [← hrow]; exact hsym _ _ hbd)
      | (rw [← hrow]; exact hsym _ _ hbe)
      | (rw [← hrow]; exact hsym _ _ hcd)
      | (rw [← hrow]; exact hsym _ _ hce)
      | (rw [← hrow]; exact hsym _ _ hde)
  have hcl := hasOrderedClique_of_list 5 L (lowMask N) N rfl hnd hmem hadj
  exact noCliqueAux_sound row chunks 5 (lowMask N) N hN64 hN hchk hcl

/-- Convenience wrapper: prove `¬ HasK8 G` from a single pure-kernel `noCliqueAux` check (`N ≤ 64`). -/
theorem not_hasK8_of_noCliqueAux {N : Nat} (G : SimpleGraph N) (row : Nat → Nat)
    (chunks : Nat) (hN64 : N ≤ 64) (hN : N ≤ 4 * chunks)
    (hrow : ∀ u v : Fin N, G.adj u v = (row u.val).testBit v.val)
    (hchk : noCliqueAux row chunks 8 (lowMask N) N = true) :
    ¬ HasK8 G := by
  rintro ⟨v0, v1, v2, v3, v4, v5, v6, v7,
    h01, h02, h03, h04, h05, h06, h07,
    h12, h13, h14, h15, h16, h17,
    h23, h24, h25, h26, h27,
    h34, h35, h36, h37,
    h45, h46, h47,
    h56, h57,
    h67⟩
  have hne : ∀ u v : Fin N, G.adj u v = true → u.val ≠ v.val := by
    intro u v huv hval
    have : u = v := Fin.ext hval
    subst this
    rw [G.loopless] at huv; cases huv
  have hsym : ∀ u v : Fin N, G.adj u v = true → G.adj v u = true := by
    intro u v huv; rw [G.symm]; exact huv
  let L : List Nat := [v0.val, v1.val, v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
               List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hne _ _ h01, hne _ _ h02, hne _ _ h03, hne _ _ h04, hne _ _ h05, hne _ _ h06, hne _ _ h07⟩,
           ⟨hne _ _ h12, hne _ _ h13, hne _ _ h14, hne _ _ h15, hne _ _ h16, hne _ _ h17⟩,
           ⟨hne _ _ h23, hne _ _ h24, hne _ _ h25, hne _ _ h26, hne _ _ h27⟩,
           ⟨hne _ _ h34, hne _ _ h35, hne _ _ h36, hne _ _ h37⟩,
           ⟨hne _ _ h45, hne _ _ h46, hne _ _ h47⟩,
           ⟨hne _ _ h56, hne _ _ h57⟩,
           hne _ _ h67⟩
  have hmem : ∀ x ∈ L, x < N ∧ (lowMask N).testBit x = true := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Fin.isLt _, by rw [testBit_lowMask]; simp⟩
  have hadj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (row x).testBit y = true := by
    intro x hx y hy hxy
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | (rw [← hrow]; assumption)
      | (rw [← hrow]; exact hsym _ _ (by assumption))
  have hcl := hasOrderedClique_of_list 8 L (lowMask N) N rfl hnd hmem hadj
  exact noCliqueAux_sound row chunks 8 (lowMask N) N hN64 hN hchk hcl

end RamseyProofs
