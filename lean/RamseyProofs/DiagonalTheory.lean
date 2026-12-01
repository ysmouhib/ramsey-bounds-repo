/-
  RamseyProofs.DiagonalTheory
  General structural theorems for classical diagonal Ramsey numbers R(k, k):
    1. Exact Goodman Diagonal Ramsey Multiplicity lower bound M(3, N) for all N
       (with tight corollaries M(3, 6) ≥ 2, R(3, 3) ≤ 6, M(3, 7) ≥ 4, M(3, 8) ≥ 8).
    2. General Paley graph framework `PaleyField p` (pure 1D Euler-criterion check,
       symbolic multiplicativity via `Nat.mul_pow`, self-complementarity, and
       affine edge-transitivity reduction to the `(p-5)/4`-vertex common neighborhood).
    3. Mathon's 1987 Paley–Taylor Doubling Theorem (`paleyTaylor_ramseyFree`):
       for EVERY prime `p ≡ 1 (mod 4)` and EVERY `k ≥ 2`,
       `¬ HasClique (paleyGraph F) k → DiagonalRamseyFree (paleyTaylorGraph F) (k + 1)`
       on `2 * (p + 1)` vertices, proved via the PSL_2(p) Möbius involution.
  Zero external dependencies (pure Lean 4 core, zero `sorry`, zero `native_decide`).
-/
import RamseyProofs.Goodman

namespace RamseyProofs

/-! ### 1. General Diagonal Clique-Freeness -/

/-- `G` contains a `k`-clique: a map `f : Fin k → Fin N` with all distinct pairs adjacent.
    Since `G` is loopless, `f` is automatically injective. -/
def HasClique {N : Nat} (G : SimpleGraph N) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin N, ∀ i j : Fin k, i ≠ j → G.adj (f i) (f j) = true

/-- `G` is a `(k, k)`-Ramsey witness: neither `G` nor `G.compl` contains a `k`-clique. -/
def DiagonalRamseyFree {N : Nat} (G : SimpleGraph N) (k : Nat) : Prop :=
  ¬ HasClique G k ∧ ¬ HasClique G.compl k

theorem hasClique_inj {N k : Nat} {G : SimpleGraph N} {f : Fin k → Fin N}
    (hf : ∀ i j : Fin k, i ≠ j → G.adj (f i) (f j) = true) {i j : Fin k}
    (heq : f i = f j) : i = j := by
  by_cases h : i = j
  · exact h
  · have hadj := hf i j h
    rw [heq, G.loopless] at hadj
    cases hadj

/-! ### 2. Exact Goodman Diagonal Ramsey Multiplicity Lower Bound M(3, N) -/

/-- Six times the total number of monochromatic triangles `6 * (T_R + T_B)`. -/
def monoTri6 {N : Nat} (G : SimpleGraph N) : Int :=
  finSum (fun u : Fin N => finSum (fun v : Fin N => redInd G u v * redCN G u v)) +
  finSum (fun u : Fin N => finSum (fun v : Fin N => blueInd G u v * blueCN G u v))

/-- Pointwise integer bound: for any `d` and `m`, `d * (m - d) ≤ (m / 2) * (m - m / 2)`. -/
theorem int_prod_le_half_sq (d m : Int) :
    d * (m - d) ≤ (m / 2) * (m - m / 2) := by
  have hdiv : m = 2 * (m / 2) + m % 2 := by omega
  have hmod_cases : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hsq : 0 ≤ (2 * d - m) * (2 * d - m) := by
    rcases Int.le_total 0 (2 * d - m) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  rcases hmod_cases with hm | hm
  · have h4 : 4 * ((m / 2) * (m - m / 2) - d * (m - d)) = (2 * d - m) * (2 * d - m) := by
      grind only
    omega
  · have hodd : (2 * d - m) * (2 * d - m) ≥ 1 := by
      have hne : 2 * d - m ≠ 0 := by omega
      rcases Int.lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 1 ≤ -(2 * d - m) := by omega
        have := Int.mul_le_mul hpos hpos (by omega) (by omega)
        grind only
      · have hge : 1 ≤ 2 * d - m := by omega
        have := Int.mul_le_mul hge hge (by omega) (by omega)
        grind only
    have h4 : 4 * ((m / 2) * (m - m / 2) - d * (m - d)) = (2 * d - m) * (2 * d - m) - 1 := by
      grind only
    omega

/-- **Exact Parity-Sharp Goodman Multiplicity Lower Bound** for all `N : Nat`:
    `6 * (T_R + T_B) ≥ N(N-1)(N-2) - 3 * N * ⌊(N-1)/2⌋ * ⌈(N-1)/2⌉`. -/
theorem goodman_multiplicity_exact {N : Nat} (G : SimpleGraph N) :
    monoTri6 G ≥
      (N : Int) * ((N : Int) - 1) * ((N : Int) - 2) -
      3 * (N : Int) * ((((N : Int) - 1) / 2) * (((N : Int) - 1) - ((N : Int) - 1) / 2)) := by
  have hid := goodman_identity G
  let M : Int := (((N : Int) - 1) / 2) * (((N : Int) - 1) - ((N : Int) - 1) / 2)
  have hdeg_le : ∀ u : Fin N, redDeg G u * blueDeg G u ≤ M := by
    intro u
    have hsum := redDeg_add_blueDeg G u
    have hb : blueDeg G u = ((N : Int) - 1) - redDeg G u := by omega
    rw [hb]
    exact int_prod_le_half_sq (redDeg G u) ((N : Int) - 1)
  have hsum_le : finSum (fun u : Fin N => redDeg G u * blueDeg G u) ≤ (N : Int) * M := by
    have h := finSum_le (f := fun u : Fin N => redDeg G u * blueDeg G u) (g := fun _ => M) hdeg_le
    rw [finSum_const] at h
    exact h
  have h3 : 3 * ((N : Int) * M) = 3 * (N : Int) * M := by grind only
  dsimp only [M] at hsum_le h3
  unfold monoTri6
  omega

/-- **Universal Rational-Form Goodman Bound**: `24 * (T_R + T_B) ≥ N(N-1)(N-5)` for all `N`. -/
theorem goodman_multiplicity_universal {N : Nat} (G : SimpleGraph N) :
    4 * monoTri6 G ≥ (N : Int) * ((N : Int) - 1) * ((N : Int) - 5) := by
  have hex := goodman_multiplicity_exact G
  let m : Int := (N : Int) - 1
  let q : Int := m / 2
  have hsq : 0 ≤ (m - 2 * q) * (m - 2 * q) := by
    rcases Int.le_total 0 (m - 2 * q) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have h4M : 4 * (q * (m - q)) ≤ m * m := by
    have hid : m * m - 4 * (q * (m - q)) = (m - 2 * q) * (m - 2 * q) := by grind only
    omega
  have hN0 : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  have hmul := Int.mul_le_mul_of_nonneg_left h4M hN0
  dsimp only [m, q] at hmul
  have halg : 4 * ((N : Int) * ((N : Int) - 1) * ((N : Int) - 2)) -
      3 * ((N : Int) * (((N : Int) - 1) * ((N : Int) - 1))) =
      (N : Int) * ((N : Int) - 1) * ((N : Int) - 5) := by grind only
  have h3assoc : 4 * (3 * (N : Int) * ((((N : Int) - 1) / 2) * (((N : Int) - 1) - ((N : Int) - 1) / 2))) =
      3 * ((N : Int) * (4 * ((((N : Int) - 1) / 2) * (((N : Int) - 1) - ((N : Int) - 1) / 2)))) := by grind only
  omega

/-- If a graph has no Red or Blue `K_3`, then `monoTri6 G = 0`. -/
theorem monoTri6_eq_zero_of_noK3 {N : Nat} (G : SimpleGraph N)
    (hfree : DiagonalRamseyFree G 3) : monoTri6 G = 0 := by
  obtain ⟨hR, hB⟩ := hfree
  have hred0 : ∀ u v : Fin N, redInd G u v * redCN G u v = 0 := by
    intro u v
    by_cases huv : G.adj u v = true
    · have hcn : redCN G u v = 0 := by
        unfold redCN
        have hzero : ∀ w : Fin N, redInd G u w * redInd G v w = 0 := by
          intro w
          unfold redInd
          by_cases huw : G.adj u w = true
          · by_cases hvw : G.adj v w = true
            · exfalso
              apply hR
              refine ⟨fun i => match i.val with | 0 => u | 1 => v | _ => w, ?_⟩
              intro i j hij
              rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
              have hne : i ≠ j := fun h => hij (Fin.ext h)
              match i, j with
              | 0, 1 => exact huv
              | 1, 0 => rw [G.symm]; exact huv
              | 0, 2 => exact huw
              | 2, 0 => rw [G.symm]; exact huw
              | 1, 2 => exact hvw
              | 2, 1 => rw [G.symm]; exact hvw
              | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne
            · simp [huw, hvw]
          · simp [huw]
        rw [finSum_congr hzero, finSum_const]
        omega
      rw [hcn, Int.mul_zero]
    · unfold redInd; simp [huv]
  have hblue0 : ∀ u v : Fin N, blueInd G u v * blueCN G u v = 0 := by
    intro u v
    by_cases huv : G.compl.adj u v = true
    · have hcn : blueCN G u v = 0 := by
        unfold blueCN
        have hzero : ∀ w : Fin N, blueInd G u w * blueInd G v w = 0 := by
          intro w
          unfold blueInd
          by_cases huw : G.compl.adj u w = true
          · by_cases hvw : G.compl.adj v w = true
            · exfalso
              apply hB
              refine ⟨fun i => match i.val with | 0 => u | 1 => v | _ => w, ?_⟩
              intro i j hij
              rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
              have hne : i ≠ j := fun h => hij (Fin.ext h)
              match i, j with
              | 0, 1 => exact huv
              | 1, 0 => rw [G.compl.symm]; exact huv
              | 0, 2 => exact huw
              | 2, 0 => rw [G.compl.symm]; exact huw
              | 1, 2 => exact hvw
              | 2, 1 => rw [G.compl.symm]; exact hvw
              | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne
            · simp [huw, hvw]
          · simp [huw]
        rw [finSum_congr hzero, finSum_const]
        omega
      rw [hcn, Int.mul_zero]
    · unfold blueInd; simp [huv]
  unfold monoTri6
  have hr : finSum (fun u : Fin N => finSum (fun v : Fin N => redInd G u v * redCN G u v)) = 0 := by
    have hinner : ∀ u : Fin N, finSum (fun v : Fin N => redInd G u v * redCN G u v) = 0 := fun u => by
      rw [finSum_congr (fun v => hred0 u v), finSum_const]; exact Int.mul_zero _
    rw [finSum_congr hinner, finSum_const]; exact Int.mul_zero _
  have hb : finSum (fun u : Fin N => finSum (fun v : Fin N => blueInd G u v * blueCN G u v)) = 0 := by
    have hinner : ∀ u : Fin N, finSum (fun v : Fin N => blueInd G u v * blueCN G u v) = 0 := fun u => by
      rw [finSum_congr (fun v => hblue0 u v), finSum_const]; exact Int.mul_zero _
    rw [finSum_congr hinner, finSum_const]; exact Int.mul_zero _
  omega

/-- Exact Ramsey Multiplicity at `N = 6`: every 2-coloring of `K_6` has `6*(T_R+T_B) ≥ 12` (at least 2 monochromatic triangles). -/
theorem M_3_6_ge_2 (G : SimpleGraph 6) : monoTri6 G ≥ 12 := by
  have h := goodman_multiplicity_exact G
  omega

/-- Exact Ramsey Multiplicity at `N = 7`: `6*(T_R+T_B) ≥ 21` (since `6*(T_R+T_B)` is a multiple of 6, `T_R+T_B ≥ 4`). -/
theorem M_3_7_ge_4 (G : SimpleGraph 7) : monoTri6 G ≥ 21 := by
  have h := goodman_multiplicity_exact G
  omega

/-- Exact Ramsey Multiplicity at `N = 8`: `6*(T_R+T_B) ≥ 48` (at least 8 monochromatic triangles). -/
theorem M_3_8_ge_8 (G : SimpleGraph 8) : monoTri6 G ≥ 48 := by
  have h := goodman_multiplicity_exact G
  omega

/-- Classical upper bound `R(3, 3) ≤ 6`. -/
theorem R_3_3_le_6 : ∀ G : SimpleGraph 6, ¬ DiagonalRamseyFree G 3 := by
  intro G hfree
  have h0 := monoTri6_eq_zero_of_noK3 G hfree
  have h12 := M_3_6_ge_2 G
  omega

/-! ### 3. General Paley Field Framework (Zero-Mathlib, 1D Euler Criterion) -/

/-- Fast structural modular exponentiation `a^e mod p` (reducible in kernel). -/
def powMod (a : Nat) : Nat → Nat → Nat
  | 0, p => 1 % p
  | e + 1, p => ((a % p) * powMod a e p) % p

theorem powMod_eq_pow_mod (a e p : Nat) : powMod a e p = (a ^ e) % p := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, Nat.pow_succ]
    rw [Nat.mul_comm (a ^ e) a, ← Nat.mul_mod]

/-- Modular binary exponentiation (log-depth, fast in kernel for `p ≤ 1000`). -/
def fastPowModAux (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % p
  | fuel + 1, base, e =>
    if e = 0 then 1 % p
    else
      let half := fastPowModAux p fuel ((base * base) % p) (e / 2)
      if e % 2 = 1 then ((base % p) * half) % p else half

/-- Axiomatization of a prime field `F_p` (`p ≡ 1 (mod 4)`) with modular inverse and
    quadratic character `chi : Fin p → Int`. All fields can be checked in `O(p)` time! -/
structure PaleyField (p : Nat) where
  hp : p > 1
  inv : Fin p → Fin p
  chi : Fin p → Int
  nr : Fin p
  inv_mul : ∀ x : Fin p, x.val ≠ 0 → (x.val * (inv x).val) % p = 1
  mul_ne_zero : ∀ x y : Fin p, x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % p ≠ 0
  chi_zero : chi ⟨0, by omega⟩ = 0
  chi_pm1 : ∀ x : Fin p, x.val ≠ 0 → chi x = 1 ∨ chi x = -1
  chi_neg : ∀ x : Fin p, chi ⟨(p - x.val) % p, Nat.mod_lt _ (by omega)⟩ = chi x
  chi_mul : ∀ x y : Fin p, chi ⟨(x.val * y.val) % p, Nat.mod_lt _ (by omega)⟩ = chi x * chi y
  chi_nr : chi nr = -1

namespace PaleyField

variable {p : Nat} (F : PaleyField p)

def zero (F : PaleyField p) : Fin p := ⟨0, by have := F.hp; omega⟩
def one (F : PaleyField p) : Fin p := ⟨1, F.hp⟩

def add (F : PaleyField p) (x y : Fin p) : Fin p := ⟨(x.val + y.val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩
def sub (F : PaleyField p) (x y : Fin p) : Fin p := ⟨(x.val + p - y.val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩
def neg (F : PaleyField p) (x : Fin p) : Fin p := ⟨(p - x.val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩
def mul (F : PaleyField p) (x y : Fin p) : Fin p := ⟨(x.val * y.val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩

theorem sub_eq_zero_iff (F : PaleyField p) (x y : Fin p) : (F.sub x y).val = 0 ↔ x = y := by
  have hp := F.hp
  constructor
  · intro h
    simp only [sub] at h
    have hx := x.isLt; have hy := y.isLt
    have hdv : p ∣ (x.val + p - y.val) := Nat.dvd_of_mod_eq_zero h
    rcases hdv with ⟨k, hk⟩
    have hlt : x.val + p - y.val < 2 * p := by omega
    have hgt : x.val + p - y.val > 0 := by omega
    have hk1 : k = 1 := by
      have : k ≠ 0 := by intro h0; subst h0; omega
      have : k < 2 := by
        by_cases hk2 : k ≥ 2
        · have : p * k ≥ 2 * p := by
            have := Nat.mul_le_mul_left p hk2; omega
          omega
        · omega
      omega
    subst hk1
    exact Fin.ext (by omega)
  · intro h; subst h; simp only [sub]; rw [Nat.add_sub_cancel_left]; exact Nat.mod_self p

theorem sub_ne_zero (F : PaleyField p) (x y : Fin p) (h : x ≠ y) : (F.sub x y).val ≠ 0 :=
  fun h0 => h ((F.sub_eq_zero_iff x y).mp h0)

theorem neg_sub (F : PaleyField p) (x y : Fin p) : F.neg (F.sub x y) = F.sub y x := by
  have hp := F.hp
  apply Fin.ext
  simp only [neg, sub]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x.val ≥ y.val
  · have h1 : (x.val + p - y.val) % p = x.val - y.val := by
      have : x.val + p - y.val = (x.val - y.val) + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    by_cases heq : x.val = y.val
    · rw [heq, Nat.sub_self, Nat.sub_zero, Nat.mod_self, Nat.add_sub_cancel_left, Nat.mod_self]
    · have h2 : (p - (x.val - y.val)) % p = y.val + p - x.val := by
        have : p - (x.val - y.val) = y.val + p - x.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have h3 : (y.val + p - x.val) % p = y.val + p - x.val := Nat.mod_eq_of_lt (by omega)
      omega
  · have h1 : (x.val + p - y.val) % p = x.val + p - y.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : p - (x.val + p - y.val) = y.val - x.val := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]
    have h3 : y.val + p - x.val = (y.val - x.val) + p := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem chi_zero_eq (F : PaleyField p) : F.chi F.zero = 0 := F.chi_zero

theorem chi_neg_eq (F : PaleyField p) (x : Fin p) : F.chi (F.neg x) = F.chi x := F.chi_neg x

theorem chi_mul_eq (F : PaleyField p) (x y : Fin p) : F.chi (F.mul x y) = F.chi x * F.chi y := F.chi_mul x y

theorem chi_sub_symm (F : PaleyField p) (x y : Fin p) : F.chi (F.sub x y) = F.chi (F.sub y x) := by
  rw [← F.neg_sub x y]
  exact (F.chi_neg_eq (F.sub x y)).symm

theorem chi_sq_eq_one (F : PaleyField p) (x : Fin p) (hx : x.val ≠ 0) : F.chi x * F.chi x = 1 := by
  rcases F.chi_pm1 x hx with h | h <;> rw [h] <;> decide

theorem chi_one (F : PaleyField p) : F.chi F.one = 1 := by
  have hne : F.one.val ≠ 0 := by simp [one]
  have hmul := F.chi_mul F.one F.one
  have h1 : (F.one.val * F.one.val) % p = 1 := by
    simp only [one, Nat.mul_one]; exact Nat.mod_eq_of_lt F.hp
  have heq : (⟨(F.one.val * F.one.val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩ : Fin p) = F.one :=
    Fin.ext h1
  rw [heq] at hmul
  rcases F.chi_pm1 F.one hne with h | h
  · exact h
  · rw [h] at hmul; omega

theorem chi_inv (F : PaleyField p) (x : Fin p) (hx : x.val ≠ 0) : F.chi (F.inv x) = F.chi x := by
  have hmul := F.chi_mul x (F.inv x)
  have h1 : (⟨(x.val * (F.inv x).val) % p, Nat.mod_lt _ (by have := F.hp; omega)⟩ : Fin p) = F.one :=
    Fin.ext (F.inv_mul x hx)
  rw [h1, F.chi_one] at hmul
  rcases F.chi_pm1 x hx with h | h <;> rw [h] at hmul ⊢ <;> omega

theorem inv_ne_zero (F : PaleyField p) (x : Fin p) (hx : x.val ≠ 0) : (F.inv x).val ≠ 0 := by
  intro h0
  have h1 := F.inv_mul x hx
  rw [h0, Nat.mul_zero, Nat.zero_mod] at h1
  omega

theorem intCast_sub_val (F : PaleyField p) (x y : Fin p) :
    ((F.sub x y).val : Int) = ((x.val : Int) - (y.val : Int)) % (p : Int) := by
  have hx := x.isLt; have hy := y.isLt; have hp := F.hp
  show (((x.val + p - y.val) % p : Nat) : Int) = _
  rw [Int.natCast_emod]
  have h1 : ((x.val + p - y.val : Nat) : Int) = ((x.val : Int) - (y.val : Int)) + (p : Int) := by omega
  rw [h1, Int.add_emod_right]

theorem intCast_neg_val (F : PaleyField p) (x : Fin p) :
    ((F.neg x).val : Int) = (-(x.val : Int)) % (p : Int) := by
  have hx := x.isLt; have hp := F.hp
  show (((p - x.val) % p : Nat) : Int) = _
  rw [Int.natCast_emod]
  have h1 : ((p - x.val : Nat) : Int) = (-(x.val : Int)) + (p : Int) := by omega
  rw [h1, Int.add_emod_right]

theorem intCast_mul_val (F : PaleyField p) (x y : Fin p) :
    ((F.mul x y).val : Int) = ((x.val : Int) * (y.val : Int)) % (p : Int) := by
  show (((x.val * y.val) % p : Nat) : Int) = _
  rw [Int.natCast_emod, Int.natCast_mul]

theorem fin_eq_of_int_val {a b : Fin p} (h : (a.val : Int) = (b.val : Int)) : a = b :=
  Fin.ext (by omega)

theorem int_emod_mul_left (a b m : Int) : ((a % m) * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem int_emod_mul_right (a b m : Int) : (a * (b % m)) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem int_emod_sub_left (a b m : Int) : ((a % m) - b) % m = (a - b) % m := by
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

theorem int_emod_sub_right (a b m : Int) : (a - (b % m)) % m = (a - b) % m := by
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

theorem mul_sub_distrib (F : PaleyField p) (a b c : Fin p) :
    F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  apply fin_eq_of_int_val
  rw [F.intCast_mul_val, F.intCast_sub_val, F.intCast_sub_val,
      F.intCast_mul_val, F.intCast_mul_val,
      int_emod_mul_left, int_emod_sub_left, int_emod_sub_right]
  congr 1; grind only

theorem sub_sub_right (F : PaleyField p) (a b u : Fin p) :
    F.sub (F.sub a u) (F.sub b u) = F.sub a b := by
  apply fin_eq_of_int_val
  rw [F.intCast_sub_val, F.intCast_sub_val, F.intCast_sub_val, F.intCast_sub_val,
      int_emod_sub_left, int_emod_sub_right]
  congr 1; omega

/-- Key algebraic identity for Möbius inversion `x' = -(x - v)^{-1}`:
    `x' - y' = (x - y) * (x - v)^{-1} * (y - v)^{-1}` in `F_p`. -/
theorem mobius_sub_identity (F : PaleyField p) (v x y : Fin p) (hx : x ≠ v) (hy : y ≠ v) :
    F.sub (F.neg (F.inv (F.sub x v))) (F.neg (F.inv (F.sub y v))) =
    F.mul (F.mul (F.sub x y) (F.inv (F.sub x v))) (F.inv (F.sub y v)) := by
  let dx := F.sub x v
  let dy := F.sub y v
  have hdx : dx.val ≠ 0 := F.sub_ne_zero x v hx
  have hdy : dy.val ≠ 0 := F.sub_ne_zero y v hy
  let ix := F.inv dx
  let iy := F.inv dy
  have hdx_ix : ((dx.val : Int) * (ix.val : Int)) % (p : Int) = 1 := by
    rw [← Int.natCast_mul, ← Int.natCast_emod, F.inv_mul dx hdx]; rfl
  have hdy_iy : ((dy.val : Int) * (iy.val : Int)) % (p : Int) = 1 := by
    rw [← Int.natCast_mul, ← Int.natCast_emod, F.inv_mul dy hdy]; rfl
  apply fin_eq_of_int_val
  rw [F.intCast_sub_val, F.intCast_neg_val, F.intCast_neg_val,
      int_emod_sub_left, int_emod_sub_right,
      F.intCast_mul_val, F.intCast_mul_val, F.intCast_sub_val,
      int_emod_mul_left]
  have hdx_val : (dx.val : Int) = ((x.val : Int) - (v.val : Int)) % (p : Int) := F.intCast_sub_val x v
  have hdy_val : (dy.val : Int) = ((y.val : Int) - (v.val : Int)) % (p : Int) := F.intCast_sub_val y v
  have hxy : ((x.val : Int) - (y.val : Int)) % (p : Int) = ((dx.val : Int) - (dy.val : Int)) % (p : Int) := by
    rw [hdx_val, hdy_val, int_emod_sub_left, int_emod_sub_right]
    congr 1; omega
  have hR : (((x.val : Int) - (y.val : Int)) % (p : Int) * (ix.val : Int) * (iy.val : Int)) % (p : Int) =
      ((iy.val : Int) - (ix.val : Int)) % (p : Int) := by
    calc (((x.val : Int) - (y.val : Int)) % (p : Int) * (ix.val : Int) * (iy.val : Int)) % (p : Int)
      _ = (((dx.val : Int) - (dy.val : Int)) % (p : Int) * (ix.val : Int) * (iy.val : Int)) % (p : Int) := by
          rw [hxy]
      _ = (((dx.val : Int) - (dy.val : Int)) * ((ix.val : Int) * (iy.val : Int))) % (p : Int) := by
          rw [Int.mul_assoc, int_emod_mul_left]
      _ = (((dx.val : Int) * (ix.val : Int)) * (iy.val : Int) -
           ((dy.val : Int) * (iy.val : Int)) * (ix.val : Int)) % (p : Int) := by
          congr 1; grind only
      _ = ((((dx.val : Int) * (ix.val : Int)) % (p : Int)) * (iy.val : Int) -
           (((dy.val : Int) * (iy.val : Int)) % (p : Int)) * (ix.val : Int)) % (p : Int) := by
          rw [Int.sub_emod,
              ← int_emod_mul_left ((dx.val : Int) * (ix.val : Int)) (iy.val : Int) (p : Int),
              ← int_emod_mul_left ((dy.val : Int) * (iy.val : Int)) (ix.val : Int) (p : Int),
              ← Int.sub_emod]
      _ = ((iy.val : Int) - (ix.val : Int)) % (p : Int) := by
          rw [hdx_ix, hdy_iy, Int.one_mul, Int.one_mul]
  dsimp only [ix, iy, dx, dy] at hR
  rw [hR]
  congr 1; omega

/-- Paley graph `P(p)` defined from `F : PaleyField p`. -/
def paleyGraph (F : PaleyField p) : SimpleGraph p where
  adj u v := decide (F.chi (F.sub u v) = 1)
  symm u v := by simp only [F.chi_sub_symm u v]
  loopless u := by
    have h0 : F.sub u u = F.zero := Fin.ext (by simp [sub, zero, Nat.mod_self])
    rw [h0, F.chi_zero_eq]; decide

/-- Self-complementarity of `P(p)`: multiplication by `F.nr` maps `P(p).compl` cliques into `P(p)` cliques. -/
theorem paley_ramseyFree_of_noRedClique (F : PaleyField p) {k : Nat}
    (hno : ¬ HasClique F.paleyGraph k) : DiagonalRamseyFree F.paleyGraph k := by
  refine ⟨hno, ?_⟩
  rintro ⟨f, hf⟩
  apply hno
  refine ⟨fun i => F.mul (f i) F.nr, ?_⟩
  intro i j hij
  have hblue := hf i j hij
  unfold SimpleGraph.compl paleyGraph at hblue
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hblue
  obtain ⟨hne, hnot1⟩ := hblue
  have hsub_ne : (F.sub (f i) (f j)).val ≠ 0 := F.sub_ne_zero (f i) (f j) hne
  have hcm1 : F.chi (F.sub (f i) (f j)) = -1 := by
    rcases F.chi_pm1 _ hsub_ne with h1 | hm1
    · exact absurd h1 hnot1
    · exact hm1
  show decide (F.chi (F.sub (F.mul (f i) F.nr) (F.mul (f j) F.nr)) = 1) = true
  rw [← F.mul_sub_distrib, show F.mul (F.sub (f i) (f j)) F.nr =
    ⟨((F.sub (f i) (f j)).val * F.nr.val) % p, Nat.mod_lt _ (by omega)⟩ from rfl]
  rw [F.chi_mul, hcm1, F.chi_nr]
  decide

/-- Affine edge-transitivity reduction for `P(p)`: if the common neighborhood `N(0) ∩ N(1)`
    (encoded as a bitmask graph on `m` vertices via a bijection `cnVal : Fin m → Fin p`)
    has no `(k-2)`-clique, then `P(p)` has no `k`-clique! -/
theorem paley_noClique_of_cn (F : PaleyField p) {k m : Nat}
    (cnVal : Fin m → Fin p)
    (hcn_surj : ∀ x : Fin p, F.chi x = 1 → F.chi (F.sub x F.one) = 1 → ∃ idx : Fin m, cnVal idx = x)
    (Gcn : SimpleGraph m)
    (hGcn : ∀ a b : Fin m, Gcn.adj a b = F.paleyGraph.adj (cnVal a) (cnVal b))
    (hno_cn : ¬ HasClique Gcn k) :
    ¬ HasClique F.paleyGraph (k + 2) := by
  rintro ⟨f, hf⟩
  let u := f ⟨0, by omega⟩
  let v := f ⟨1, by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have huv_adj : F.chi (F.sub v u) = 1 := by
    have h := hf ⟨1, by omega⟩ ⟨0, by omega⟩ h01.symm
    simp only [paleyGraph, decide_eq_true_eq] at h
    exact h
  have huv_ne : v ≠ u := by
    intro heq
    have h0 : F.sub v u = F.zero := Fin.ext ((F.sub_eq_zero_iff v u).mpr heq)
    rw [h0, F.chi_zero_eq] at huv_adj; omega
  let d := F.sub v u
  have hd_ne : d.val ≠ 0 := F.sub_ne_zero v u huv_ne
  let idv := F.inv d
  have hidv_chi : F.chi idv = 1 := by rw [F.chi_inv d hd_ne]; exact huv_adj
  -- Map each remaining vertex f(i+2) -> (f(i+2) - u) * inv(v - u) in CN(0, 1)
  have hmap_mem : ∀ i : Fin k,
      let w := F.mul (F.sub (f ⟨i.val + 2, by omega⟩) u) idv
      F.chi w = 1 ∧ F.chi (F.sub w F.one) = 1 := by
    intro i
    have hi0 : (⟨i.val + 2, by omega⟩ : Fin (k + 2)) ≠ ⟨0, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    have hi1 : (⟨i.val + 2, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp at hv
    have hwu : F.chi (F.sub (f ⟨i.val + 2, by omega⟩) u) = 1 := by
      have h := hf ⟨i.val + 2, by omega⟩ ⟨0, by omega⟩ hi0
      simp only [paleyGraph, decide_eq_true_eq] at h
      exact h
    have hwv : F.chi (F.sub (f ⟨i.val + 2, by omega⟩) v) = 1 := by
      have h := hf ⟨i.val + 2, by omega⟩ ⟨1, by omega⟩ hi1
      simp only [paleyGraph, decide_eq_true_eq] at h
      exact h
    constructor
    · show F.chi ⟨((F.sub (f ⟨i.val + 2, by omega⟩) u).val * idv.val) % p, _⟩ = 1
      rw [F.chi_mul, hwu, hidv_chi]; decide
    · have h1_eq : F.mul d idv = F.one := Fin.ext (F.inv_mul d hd_ne)
      have hsub_eq : F.sub (F.mul (F.sub (f ⟨i.val + 2, by omega⟩) u) idv) F.one =
          F.mul (F.sub (f ⟨i.val + 2, by omega⟩) v) idv := by
        rw [← h1_eq, ← F.mul_sub_distrib]
        congr 1
        exact F.sub_sub_right (f ⟨i.val + 2, by omega⟩) v u
      rw [hsub_eq]
      show F.chi ⟨((F.sub (f ⟨i.val + 2, by omega⟩) v).val * idv.val) % p, _⟩ = 1
      rw [F.chi_mul, hwv, hidv_chi]; decide
  -- Choose preimages in Fin m via Classical.choose
  let g : Fin k → Fin m := fun i =>
    Classical.choose (hcn_surj _ (hmap_mem i).1 (hmap_mem i).2)
  have hg_spec : ∀ i : Fin k, cnVal (g i) = F.mul (F.sub (f ⟨i.val + 2, by omega⟩) u) idv :=
    fun i => Classical.choose_spec (hcn_surj _ (hmap_mem i).1 (hmap_mem i).2)
  apply hno_cn
  refine ⟨g, ?_⟩
  intro i j hij
  rw [hGcn, hg_spec i, hg_spec j]
  have hij2 : (⟨i.val + 2, by omega⟩ : Fin (k + 2)) ≠ ⟨j.val + 2, by omega⟩ := by
    intro h; apply hij; apply Fin.ext; have hv := congrArg Fin.val h; simp at hv; exact hv
  have hfij : F.chi (F.sub (f ⟨i.val + 2, by omega⟩) (f ⟨j.val + 2, by omega⟩)) = 1 := by
    have h := hf ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ hij2
    simp only [paleyGraph, decide_eq_true_eq] at h
    exact h
  show decide (F.chi (F.sub (F.mul (F.sub (f ⟨i.val + 2, by omega⟩) u) idv)
                            (F.mul (F.sub (f ⟨j.val + 2, by omega⟩) u) idv)) = 1) = true
  rw [← F.mul_sub_distrib, F.sub_sub_right]
  show decide (F.chi ⟨((F.sub (f ⟨i.val + 2, by omega⟩) (f ⟨j.val + 2, by omega⟩)).val * idv.val) % p, _⟩ = 1) = true
  rw [F.chi_mul, hfij, hidv_chi]; decide

/-! ### 4. Mathon (1987) Paley–Taylor Doubling Theorem on `2 * (p + 1)` Vertices -/

/-- Symmetric conference matrix `C : Fin (p + 1) → Fin (p + 1) → Int` of order `p + 1`
    on `PG(1, p) = {0, ..., p-1, ∞}` where `∞` is index `p`. -/
def confMat (F : PaleyField p) (a b : Fin (p + 1)) : Int :=
  if a.val = b.val then 0
  else if ha : a.val < p then
    if hb : b.val < p then F.chi (F.sub ⟨a.val, ha⟩ ⟨b.val, hb⟩)
    else 1
  else 1

theorem confMat_symm (F : PaleyField p) (a b : Fin (p + 1)) :
    F.confMat a b = F.confMat b a := by
  unfold confMat
  by_cases hab : a.val = b.val
  · simp [hab]
  · have hba : b.val ≠ a.val := fun h => hab h.symm
    by_cases ha : a.val < p
    · by_cases hb : b.val < p
      · simp only [hab, hba, ha, hb, ↓reduceIte, ↓reduceDIte]
        exact F.chi_sub_symm ⟨a.val, ha⟩ ⟨b.val, hb⟩
      · simp [hab, hba, ha, hb]
    · by_cases hb : b.val < p
      · simp [hab, hba, ha, hb]
      · omega

theorem confMat_pm1 (F : PaleyField p) (a b : Fin (p + 1)) (h : a ≠ b) :
    F.confMat a b = 1 ∨ F.confMat a b = -1 := by
  unfold confMat
  have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
  simp only [hne, ↓reduceIte]
  by_cases ha : a.val < p
  · by_cases hb : b.val < p
    · simp only [ha, hb, ↓reduceDIte]
      exact F.chi_pm1 _ (F.sub_ne_zero ⟨a.val, ha⟩ ⟨b.val, hb⟩ (fun heq => hne (by simpa using congrArg Fin.val heq)))
    · simp [ha, hb]
  · simp [ha]

/-- Projective point projection `π : Fin (2 * (p + 1)) → Fin (p + 1)`. -/
def projPt (p : Nat) (x : Fin (2 * (p + 1))) : Fin (p + 1) :=
  ⟨x.val % (p + 1), Nat.mod_lt _ (by omega)⟩

/-- Sheet sign `σ : Fin (2 * (p + 1)) → Int` in `{+1, -1}`. -/
def sheetSign (p : Nat) (x : Fin (2 * (p + 1))) : Int :=
  if x.val < p + 1 then 1 else -1

/-- **Mathon / Taylor Antipodal 2-Cover `T(P(p))`** of order `2 * (p + 1)`:
    `(a, σ_a)` and `(b, σ_b)` are Red-adjacent iff `a ≠ b` and `σ_a * σ_b * C(a, b) = 1`. -/
def paleyTaylorGraph (F : PaleyField p) : SimpleGraph (2 * (p + 1)) where
  adj u v := decide (sheetSign p u * sheetSign p v * F.confMat (projPt p u) (projPt p v) = 1)
  symm u v := by
    rw [F.confMat_symm (projPt p u) (projPt p v), Int.mul_comm (sheetSign p u) (sheetSign p v)]
  loopless u := by
    have h0 : F.confMat (projPt p u) (projPt p u) = 0 := by simp [confMat]
    rw [h0, Int.mul_zero]; decide

/-- The PSL_2(p) Möbius map sending `v ∈ PG(1, p)` to `∞ = ⟨p, _⟩` and every other `x ∈ PG(1, p)` into `Fin p`. -/
def mobiusToInf (F : PaleyField p) (v : Fin (p + 1)) (x : Fin (p + 1)) (hxv : x ≠ v) : Fin p :=
  if hv : v.val < p then
    if hx : x.val < p then
      F.neg (F.inv (F.sub ⟨x.val, hx⟩ ⟨v.val, hv⟩))
    else
      F.zero
  else
    ⟨x.val, by have := x.isLt; have := v.isLt; have : x.val ≠ v.val := fun h => hxv (Fin.ext h); omega⟩

/-- **Core PSL_2(p) Two-Graph Triple Identity**:
    For any distinct `v, x, y ∈ PG(1, p)`,
    `chi(φ_v(x) - φ_v(y)) = C(x, y) * C(x, v) * C(y, v)`. -/
theorem mobius_triple_chi (F : PaleyField p) (v x y : Fin (p + 1))
    (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y) :
    F.chi (F.sub (F.mobiusToInf v x hxv) (F.mobiusToInf v y hyv)) =
    F.confMat x y * F.confMat x v * F.confMat y v := by
  have hxv_val : x.val ≠ v.val := fun h => hxv (Fin.ext h)
  have hyv_val : y.val ≠ v.val := fun h => hyv (Fin.ext h)
  have hxy_val : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  by_cases hv : v.val < p
  · by_cases hx : x.val < p
    · by_cases hy : y.val < p
      · -- All three finite in F_p
        simp only [mobiusToInf, hv, hx, hy, ↓reduceDIte]
        have hx' : (⟨x.val, hx⟩ : Fin p) ≠ ⟨v.val, hv⟩ := fun h => hxv_val (by simpa using congrArg Fin.val h)
        have hy' : (⟨y.val, hy⟩ : Fin p) ≠ ⟨v.val, hv⟩ := fun h => hyv_val (by simpa using congrArg Fin.val h)
        rw [F.mobius_sub_identity ⟨v.val, hv⟩ ⟨x.val, hx⟩ ⟨y.val, hy⟩ hx' hy',
            F.chi_mul_eq, F.chi_mul_eq,
            F.chi_inv _ (F.sub_ne_zero _ _ hx'),
            F.chi_inv _ (F.sub_ne_zero _ _ hy')]
        unfold confMat
        simp only [hxy_val, hxv_val, hyv_val, hx, hy, hv, ↓reduceIte, ↓reduceDIte]
      · -- x finite, y = ∞, v finite: φ_v(x) = -(x-v)^{-1}, φ_v(∞) = 0
        simp only [mobiusToInf, hv, hx, hy, ↓reduceDIte]
        have hx' : (⟨x.val, hx⟩ : Fin p) ≠ ⟨v.val, hv⟩ := fun h => hxv_val (by simpa using congrArg Fin.val h)
        have hsub0 : F.sub (F.neg (F.inv (F.sub ⟨x.val, hx⟩ ⟨v.val, hv⟩))) F.zero =
            F.neg (F.inv (F.sub ⟨x.val, hx⟩ ⟨v.val, hv⟩)) := by
          apply Fin.ext; simp only [sub, zero, Nat.sub_zero, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (Fin.isLt _)
        rw [hsub0, F.chi_neg_eq, F.chi_inv _ (F.sub_ne_zero _ _ hx')]
        unfold confMat
        simp only [hxy_val, hxv_val, hyv_val, hx, hy, hv, ↓reduceIte, ↓reduceDIte]
        omega
    · by_cases hy : y.val < p
      · -- x = ∞, y finite, v finite: φ_v(∞) = 0, φ_v(y) = -(y-v)^{-1}
        simp only [mobiusToInf, hv, hx, hy, ↓reduceDIte]
        have hy' : (⟨y.val, hy⟩ : Fin p) ≠ ⟨v.val, hv⟩ := fun h => hyv_val (by simpa using congrArg Fin.val h)
        rw [F.chi_sub_symm]
        have hsub0 : F.sub (F.neg (F.inv (F.sub ⟨y.val, hy⟩ ⟨v.val, hv⟩))) F.zero =
            F.neg (F.inv (F.sub ⟨y.val, hy⟩ ⟨v.val, hv⟩)) := by
          apply Fin.ext; simp only [sub, zero, Nat.sub_zero, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (Fin.isLt _)
        rw [hsub0, F.chi_neg_eq, F.chi_inv _ (F.sub_ne_zero _ _ hy')]
        unfold confMat
        simp only [hxy_val, hxv_val, hyv_val, hx, hy, hv, ↓reduceIte, ↓reduceDIte]
        omega
      · -- Both x = ∞ and y = ∞ contradicts x ≠ y
        have := x.isLt; have := y.isLt; omega
  · -- v = ∞: both x, y are finite and φ_∞ = id
    have hx : x.val < p := by have := x.isLt; have := v.isLt; omega
    have hy : y.val < p := by have := y.isLt; have := v.isLt; omega
    simp only [mobiusToInf, hv, ↓reduceDIte]
    unfold confMat
    simp only [hxy_val, hxv_val, hyv_val, hx, hy, hv, ↓reduceIte, ↓reduceDIte]
    omega

/-- **MATHON'S 1987 PALEY–TAYLOR DOUBLING THEOREM**:
    For ANY prime field `F : PaleyField p` (`p ≡ 1 (mod 4)`) and ANY `k ≥ 2`:
    if `P(p)` has no `K_k`, then the `2*(p+1)`-vertex Taylor double cover `T(P(p))`
    has NO Red `K_{k+1}` AND NO Blue `K_{k+1}`! -/
theorem paleyTaylor_ramseyFree (F : PaleyField p) {k : Nat} (hk : k ≥ 2)
    (hno : ¬ HasClique F.paleyGraph k) :
    DiagonalRamseyFree F.paleyTaylorGraph (k + 1) := by
  have hfreeP := F.paley_ramseyFree_of_noRedClique hno
  constructor
  · -- Part 1: No Red (k+1)-clique in T(P(p))
    rintro ⟨f, hf⟩
    have hproj_inj : ∀ i j : Fin (k + 1), i ≠ j → projPt p (f i) ≠ projPt p (f j) := by
      intro i j hij hpeq
      have hadj := hf i j hij
      unfold paleyTaylorGraph at hadj
      simp only [decide_eq_true_eq] at hadj
      rw [hpeq] at hadj
      have h0 : F.confMat (projPt p (f j)) (projPt p (f j)) = 0 := by simp [confMat]
      rw [h0, Int.mul_zero] at hadj
      omega
    have hsign_sq : ∀ x : Fin (2 * (p + 1)), sheetSign p x * sheetSign p x = 1 := by
      intro x; unfold sheetSign; split <;> decide
    let i0 : Fin (k + 1) := ⟨0, by omega⟩
    let v := projPt p (f i0)
    let g : Fin k → Fin p := fun i =>
      let ii : Fin (k + 1) := ⟨i.val + 1, by omega⟩
      have hi0 : ii ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp only [ii, i0] at this; omega
      F.mobiusToInf v (projPt p (f ii)) (hproj_inj ii i0 hi0)
    apply hfreeP.1
    refine ⟨g, ?_⟩
    intro i j hij
    let ii : Fin (k + 1) := ⟨i.val + 1, by omega⟩
    let jj : Fin (k + 1) := ⟨j.val + 1, by omega⟩
    have hi0 : ii ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp only [ii, i0] at this; omega
    have hj0 : jj ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp only [jj, i0] at this; omega
    have hij' : ii ≠ jj := by intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp only [ii, jj] at this; omega
    have h1 : sheetSign p (f ii) * sheetSign p (f jj) * F.confMat (projPt p (f ii)) (projPt p (f jj)) = 1 := by
      simpa [paleyTaylorGraph] using hf ii jj hij'
    have h2 : sheetSign p (f ii) * sheetSign p (f i0) * F.confMat (projPt p (f ii)) v = 1 := by
      simpa [paleyTaylorGraph] using hf ii i0 hi0
    have h3 : sheetSign p (f jj) * sheetSign p (f i0) * F.confMat (projPt p (f jj)) v = 1 := by
      simpa [paleyTaylorGraph] using hf jj i0 hj0
    have hprod : F.confMat (projPt p (f ii)) (projPt p (f jj)) *
        F.confMat (projPt p (f ii)) v * F.confMat (projPt p (f jj)) v = 1 := by
      have hs1 := hsign_sq (f ii); have hs2 := hsign_sq (f jj); have hs0 := hsign_sq (f i0)
      have hmul : (sheetSign p (f ii) * sheetSign p (f jj) * F.confMat (projPt p (f ii)) (projPt p (f jj))) *
          (sheetSign p (f ii) * sheetSign p (f i0) * F.confMat (projPt p (f ii)) v) *
          (sheetSign p (f jj) * sheetSign p (f i0) * F.confMat (projPt p (f jj)) v) = 1 := by
        rw [h1, h2, h3]; decide
      grind only
    show decide (F.chi (F.sub (g i) (g j)) = 1) = true
    have htri := F.mobius_triple_chi v (projPt p (f ii)) (projPt p (f jj))
      (hproj_inj ii i0 hi0) (hproj_inj jj i0 hj0) (hproj_inj ii jj hij')
    show decide (F.chi (F.sub (F.mobiusToInf v (projPt p (f ii)) (hproj_inj ii i0 hi0))
                              (F.mobiusToInf v (projPt p (f jj)) (hproj_inj jj i0 hj0))) = 1) = true
    rw [htri, hprod]; decide
  · -- Part 2: No Blue (k+1)-clique in T(P(p)) (for k ≥ 2, so k + 1 ≥ 3)
    rintro ⟨f, hf⟩
    have hsign_sq : ∀ x : Fin (2 * (p + 1)), sheetSign p x * sheetSign p x = 1 := by
      intro x; unfold sheetSign; split <;> decide
    have hblue_val : ∀ i j : Fin (k + 1), i ≠ j →
        f i ≠ f j ∧ sheetSign p (f i) * sheetSign p (f j) * F.confMat (projPt p (f i)) (projPt p (f j)) ≠ 1 := by
      intro i j hij
      have hb := hf i j hij
      unfold SimpleGraph.compl paleyTaylorGraph at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb
      exact hb
    -- Key step: since k + 1 ≥ 3, no two vertices in a Blue (k+1)-clique can be antipodal!
    have hproj_inj : ∀ i j : Fin (k + 1), i ≠ j → projPt p (f i) ≠ projPt p (f j) := by
      intro i j hij hpeq
      have hne_ij := (hblue_val i j hij).1
      -- Pick a third index l ∉ {i, j} (exists since k + 1 ≥ 3)
      have hex_l : ∃ l : Fin (k + 1), l ≠ i ∧ l ≠ j := by
        let e0 : Fin (k + 1) := ⟨0, by omega⟩
        let e1 : Fin (k + 1) := ⟨1, by omega⟩
        let e2 : Fin (k + 1) := ⟨2, by omega⟩
        by_cases h0 : e0 ≠ i ∧ e0 ≠ j
        · exact ⟨e0, h0⟩
        · by_cases h1 : e1 ≠ i ∧ e1 ≠ j
          · exact ⟨e1, h1⟩
          · refine ⟨e2, ?_, ?_⟩
            · intro h2i
              have hi2 : i.val = 2 := (congrArg Fin.val h2i).symm
              have h0i : e0 ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [e0] at this; omega
              have h1i : e1 ≠ i := fun h => by have := congrArg Fin.val h; dsimp only [e1] at this; omega
              by_cases hj0 : e0 = j
              · have h1j : e1 ≠ j := fun h => by
                  have h1 := congrArg Fin.val hj0; have h2 := congrArg Fin.val h
                  dsimp only [e0, e1] at h1 h2; omega
                exact h1 ⟨h1i, h1j⟩
              · exact h0 ⟨h0i, hj0⟩
            · intro h2j
              have hj2 : j.val = 2 := (congrArg Fin.val h2j).symm
              have h0j : e0 ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [e0] at this; omega
              have h1j : e1 ≠ j := fun h => by have := congrArg Fin.val h; dsimp only [e1] at this; omega
              by_cases hi0 : e0 = i
              · have h1i : e1 ≠ i := fun h => by
                  have h1 := congrArg Fin.val hi0; have h2 := congrArg Fin.val h
                  dsimp only [e0, e1] at h1 h2; omega
                exact h1 ⟨h1i, h1j⟩
              · exact h0 ⟨hi0, h0j⟩
      obtain ⟨l, hli, hlj⟩ := hex_l
      -- Since f i ≠ f j have the same projPt, their sheetSigns are opposite!
      have hopp : sheetSign p (f i) = -sheetSign p (f j) := by
        have hmod : (f i).val % (p + 1) = (f j).val % (p + 1) := congrArg Fin.val hpeq
        have hlt_i := (f i).isLt; have hlt_j := (f j).isLt
        have hval_ne : (f i).val ≠ (f j).val := fun h => hne_ij (Fin.ext h)
        unfold sheetSign
        by_cases hi_lo : (f i).val < p + 1
        · by_cases hj_lo : (f j).val < p + 1
          · rw [Nat.mod_eq_of_lt hi_lo, Nat.mod_eq_of_lt hj_lo] at hmod; omega
          · simp [hi_lo, hj_lo]
        · by_cases hj_lo : (f j).val < p + 1
          · simp [hi_lo, hj_lo]
          · have h1 : (f i).val % (p + 1) = (f i).val - (p + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have h2 : (f j).val % (p + 1) = (f j).val - (p + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
      -- Also projPt (f l) ≠ projPt (f i), because each fiber has only 2 vertices (and f i, f j, f l are distinct!)
      have hpl_ne : projPt p (f l) ≠ projPt p (f i) := by
        intro hpl
        have hmi : (f i).val % (p + 1) = (f j).val % (p + 1) := congrArg Fin.val hpeq
        have hml : (f l).val % (p + 1) = (f i).val % (p + 1) := congrArg Fin.val hpl
        have hne_li : (f l).val ≠ (f i).val := fun h => (hblue_val l i hli).1 (Fin.ext h)
        have hne_lj : (f l).val ≠ (f j).val := fun h => (hblue_val l j hlj).1 (Fin.ext h)
        have hne_ij' : (f i).val ≠ (f j).val := fun h => hne_ij (Fin.ext h)
        have hlt_i := (f i).isLt; have hlt_j := (f j).isLt; have hlt_l := (f l).isLt
        have hdiv_lt : ∀ x : Nat, x < 2 * (p + 1) → x = x % (p + 1) ∨ x = x % (p + 1) + (p + 1) := by
          intro x hx
          by_cases h : x < p + 1
          · left; exact (Nat.mod_eq_of_lt h).symm
          · right
            have hm : x % (p + 1) = x - (p + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        rcases hdiv_lt (f i).val hlt_i with hi1 | hi2 <;>
        rcases hdiv_lt (f j).val hlt_j with hj1 | hj2 <;>
        rcases hdiv_lt (f l).val hlt_l with hl1 | hl2 <;> omega
      -- Now C(proj l, proj i) ∈ {+1, -1}, so one of (l, i) or (l, j) MUST be Red!
      have hc_pm := F.confMat_pm1 (projPt p (f l)) (projPt p (f i)) hpl_ne
      have hli_not1 := (hblue_val l i hli).2
      have hlj_not1 := (hblue_val l j hlj).2
      rw [← hpeq] at hlj_not1
      rw [hopp] at hli_not1
      have hsign_l : sheetSign p (f l) = 1 ∨ sheetSign p (f l) = -1 := by
        unfold sheetSign; split <;> simp
      have hsign_j : sheetSign p (f j) = 1 ∨ sheetSign p (f j) = -1 := by
        unfold sheetSign; split <;> simp
      rcases hc_pm with hc | hc <;> rcases hsign_l with hsl | hsl <;> rcases hsign_j with hsj | hsj
      all_goals (
        try (rw [hc, hsl, hsj] at hli_not1; exact hli_not1 (by decide))
        try (rw [hc, hsl, hsj] at hlj_not1; exact hlj_not1 (by decide))
      )
    -- Therefore EVERY distinct pair in the Blue clique has σ_i * σ_j * C(π_i, π_j) = -1!
    have hblue_m1 : ∀ i j : Fin (k + 1), i ≠ j →
        sheetSign p (f i) * sheetSign p (f j) * F.confMat (projPt p (f i)) (projPt p (f j)) = -1 := by
      intro i j hij
      have hnot1 := (hblue_val i j hij).2
      have hc := F.confMat_pm1 (projPt p (f i)) (projPt p (f j)) (hproj_inj i j hij)
      have hsi : sheetSign p (f i) = 1 ∨ sheetSign p (f i) = -1 := by unfold sheetSign; split <;> simp
      have hsj : sheetSign p (f j) = 1 ∨ sheetSign p (f j) = -1 := by unfold sheetSign; split <;> simp
      rcases hc with hc | hc <;> rcases hsi with hsi | hsi <;> rcases hsj with hsj | hsj <;>
        (rw [hc, hsi, hsj] at hnot1 ⊢; omega)
    -- Apply the exact same Möbius map to obtain a Blue k-clique in P(p)!
    let i0 : Fin (k + 1) := ⟨0, by omega⟩
    let v := projPt p (f i0)
    let g : Fin k → Fin p := fun i =>
      let ii : Fin (k + 1) := ⟨i.val + 1, by omega⟩
      have hi0 : ii ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp only [ii, i0] at this; omega
      F.mobiusToInf v (projPt p (f ii)) (hproj_inj ii i0 hi0)
    apply hfreeP.2
    refine ⟨g, ?_⟩
    intro i j hij
    let ii : Fin (k + 1) := ⟨i.val + 1, by omega⟩
    let jj : Fin (k + 1) := ⟨j.val + 1, by omega⟩
    have hi0 : ii ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp only [ii, i0] at this; omega
    have hj0 : jj ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp only [jj, i0] at this; omega
    have hij' : ii ≠ jj := by intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp only [ii, jj] at this; omega
    have h1 := hblue_m1 ii jj hij'
    have h2 := hblue_m1 ii i0 hi0
    have h3 := hblue_m1 jj i0 hj0
    have hprod : F.confMat (projPt p (f ii)) (projPt p (f jj)) *
        F.confMat (projPt p (f ii)) v * F.confMat (projPt p (f jj)) v = -1 := by
      have hs1 := hsign_sq (f ii); have hs2 := hsign_sq (f jj); have hs0 := hsign_sq (f i0)
      have hmul : (sheetSign p (f ii) * sheetSign p (f jj) * F.confMat (projPt p (f ii)) (projPt p (f jj))) *
          (sheetSign p (f ii) * sheetSign p (f i0) * F.confMat (projPt p (f ii)) v) *
          (sheetSign p (f jj) * sheetSign p (f i0) * F.confMat (projPt p (f jj)) v) = -1 := by
        rw [h1, h2, h3]; decide
      grind only
    have htri := F.mobius_triple_chi v (projPt p (f ii)) (projPt p (f jj))
      (hproj_inj ii i0 hi0) (hproj_inj jj i0 hj0) (hproj_inj ii jj hij')
    have hchi_m1 : F.chi (F.sub (g i) (g j)) = -1 := by
      show F.chi (F.sub (F.mobiusToInf v (projPt p (f ii)) (hproj_inj ii i0 hi0))
                        (F.mobiusToInf v (projPt p (f jj)) (hproj_inj jj i0 hj0))) = -1
      rw [htri, hprod]
    have hg_ne : g i ≠ g j := by
      intro heq
      have h0 : F.sub (g i) (g j) = F.zero := Fin.ext ((F.sub_eq_zero_iff (g i) (g j)).mpr heq)
      rw [h0, F.chi_zero_eq] at hchi_m1; omega
    unfold SimpleGraph.compl paleyGraph
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨hg_ne, by omega⟩

end PaleyField

/-! ### 5. Fast 1D Euler-Criterion Constructor for `PaleyField p` (O(p) kernel time!) -/

theorem fastPowModAux_eq (p : Nat) : ∀ fuel base e : Nat, e < 2 ^ fuel →
    fastPowModAux p fuel base e = (base ^ e) % p
  | 0, base, e, hlt => by
    have he : e = 0 := by omega
    subst he; simp [fastPowModAux]
  | fuel + 1, base, e, hlt => by
    simp only [fastPowModAux]
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [fastPowModAux_eq p fuel ((base * base) % p) (e / 2) hhalf_lt]
      have hsq : (((base * base) % p) ^ (e / 2)) % p = ((base * base) ^ (e / 2)) % p :=
        (Nat.pow_mod (base * base) (e / 2) p).symm
      rw [hsq]
      have h2k : (base * base) ^ (e / 2) = base ^ (2 * (e / 2)) := by
        rw [← Nat.pow_two, ← Nat.pow_mul]
      rw [h2k]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [← Nat.mul_mod, ← Nat.pow_succ']
        congr 2; omega
      · simp only [hodd, ↓reduceIte]
        congr 2; omega

/-- Construct a full `PaleyField p` from ONLY 1D (`O(p)`) checks using Euler's criterion! -/
def mkPaleyField (p : Nat) (hp : p > 2) (fuel : Nat) (hfuel : (p - 1) / 2 < 2 ^ fuel)
    (invFn : Nat → Nat) (nrVal : Nat) (hnr_lt : nrVal < p)
    (hinv_lt : ∀ x : Fin p, invFn x.val < p)
    (hinv_mul : ∀ x : Fin p, x.val ≠ 0 → (x.val * invFn x.val) % p = 1)
    (heuler : ∀ x : Fin p, x.val ≠ 0 →
      fastPowModAux p fuel x.val ((p - 1) / 2) = 1 ∨
      fastPowModAux p fuel x.val ((p - 1) / 2) = p - 1)
    (hneg1 : fastPowModAux p fuel (p - 1) ((p - 1) / 2) = 1)
    (hnr : nrVal ≠ 0 ∧ fastPowModAux p fuel nrVal ((p - 1) / 2) = p - 1) :
    PaleyField p where
  hp := by omega
  inv x := ⟨invFn x.val, hinv_lt x⟩
  chi x := if x.val = 0 then 0 else if fastPowModAux p fuel x.val ((p - 1) / 2) = 1 then 1 else -1
  nr := ⟨nrVal, hnr_lt⟩
  inv_mul x hx := hinv_mul x hx
  mul_ne_zero x y hx hy hxy := by
    have hinv_x := hinv_mul x hx
    have h2 : (y.val * ((x.val * invFn x.val) % p)) % p = (((x.val * y.val) % p) * invFn x.val) % p := by
      rw [Nat.mul_mod y.val, Nat.mod_mod, ← Nat.mul_mod,
          Nat.mul_mod ((x.val * y.val) % p), Nat.mod_mod, ← Nat.mul_mod]
      congr 1; grind only
    rw [hinv_x, hxy, Nat.zero_mul, Nat.zero_mod, Nat.mul_one, Nat.mod_eq_of_lt y.isLt] at h2
    exact hy h2
  chi_zero := by simp
  chi_pm1 x hx := by
    simp only [hx, ↓reduceIte]
    split <;> simp
  chi_neg x := by
    by_cases hx0 : x.val = 0
    · simp [hx0]
    · have hneg_ne : (p - x.val) % p ≠ 0 := by
        have := x.isLt
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hx0, hneg_ne, ↓reduceIte]
      have hmul_eq : ((p - 1) * x.val) % p = (p - x.val) % p := by
        have hlt := x.isLt
        have hI : ((((p - 1) * x.val) % p : Nat) : Int) = (((p - x.val) % p : Nat) : Int) := by
          rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul]
          have h1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
          have h2 : ((p - x.val : Nat) : Int) = (p : Int) - (x.val : Int) := by omega
          rw [h1, h2]
          have h3 : ((p : Int) - 1) * (x.val : Int) = -(x.val : Int) + (x.val : Int) * (p : Int) := by grind only
          rw [h3, Int.add_mul_emod_self_right]
          have h4 : (p : Int) - (x.val : Int) = -(x.val : Int) + (p : Int) := by omega
          rw [h4, Int.add_emod_right]
        omega
      rw [fastPowModAux_eq p fuel _ _ hfuel, fastPowModAux_eq p fuel _ _ hfuel,
          ← hmul_eq, ← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod]
      rw [fastPowModAux_eq p fuel _ _ hfuel] at hneg1
      rw [hneg1, Nat.one_mul, Nat.mod_mod]
  chi_mul x y := by
    by_cases hx0 : x.val = 0
    · simp [hx0]
    · by_cases hy0 : y.val = 0
      · simp [hy0]
      · have hxy_ne : (x.val * y.val) % p ≠ 0 := by
          intro hxy
          have hinv_x := hinv_mul x hx0
          have h2 : (y.val * ((x.val * invFn x.val) % p)) % p = (((x.val * y.val) % p) * invFn x.val) % p := by
            rw [Nat.mul_mod y.val, Nat.mod_mod, ← Nat.mul_mod,
                Nat.mul_mod ((x.val * y.val) % p), Nat.mod_mod, ← Nat.mul_mod]
            congr 1; grind only
          rw [hinv_x, hxy, Nat.zero_mul, Nat.zero_mod, Nat.mul_one, Nat.mod_eq_of_lt y.isLt] at h2
          exact hy0 h2
        simp only [hx0, hy0, hxy_ne, ↓reduceIte]
        have hpow : fastPowModAux p fuel ((x.val * y.val) % p) ((p - 1) / 2) =
            (fastPowModAux p fuel x.val ((p - 1) / 2) * fastPowModAux p fuel y.val ((p - 1) / 2)) % p := by
          rw [fastPowModAux_eq p fuel _ _ hfuel, fastPowModAux_eq p fuel _ _ hfuel,
              fastPowModAux_eq p fuel _ _ hfuel, ← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod]
        rw [hpow]
        rcases heuler x hx0 with hx1 | hxm1 <;> rcases heuler y hy0 with hy1 | hym1
        · rw [hx1, hy1]; simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
        · rw [hx1, hym1]; simp [Nat.mod_eq_of_lt (by omega : p - 1 < p), show p - 1 ≠ 1 by omega]
        · rw [hxm1, hy1]; simp [Nat.mod_eq_of_lt (by omega : p - 1 < p), show p - 1 ≠ 1 by omega]
        · rw [hxm1, hym1]
          have hsq1 : ((p - 1) * (p - 1)) % p = 1 := by
            have hI : ((((p - 1) * (p - 1)) % p : Nat) : Int) = 1 := by
              rw [Int.natCast_emod, Int.natCast_mul]
              have h1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
              rw [h1]
              have h2 : ((p : Int) - 1) * ((p : Int) - 1) = 1 + ((p : Int) - 2) * (p : Int) := by grind only
              rw [h2, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
            omega
          rw [hsq1]; simp [show p - 1 ≠ 1 by omega]
  chi_nr := by
    simp only [hnr.1, hnr.2, ↓reduceIte, show p - 1 ≠ 1 by omega]

end RamseyProofs
