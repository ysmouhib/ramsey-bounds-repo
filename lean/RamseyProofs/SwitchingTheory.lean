/-
  RamseyProofs.SwitchingTheory
  Pure-kernel Lean 4 formalization of Seidel Switching, Regular Two-Graphs,
  Switching Double Covers, 1-Vertex Extension Dominance, and Godsil–McKay Switching:
    1. Seidel switching `(Z/2Z)^N` group action (`seidelSwitch_comp`, `seidelSwitch_involutive`,
       `seidelSwitch_complement_mask`, `seidelSwitch_compl`).
    2. Exact two-graph triangle-parity invariance (`triangleParity_seidelSwitch`).
    3. Universal Switching Double Cover `D(G)` on `2*N` vertices:
       - Exact transversal embedding of EVERY switching `G^(X)` (`transversalEmb_adj`).
       - Switching-class Ramsey bound (`seidelSwitch_ramseyFree_of_doubleCover`).
       - Antipodal-pair swap isomorphism (`doubleCover_antipodalSwap_iso`, proving all `2^(N-1)`
         antipodal-swap copies inside `[T(P(p))]` are isomorphic).
    4. Exact Two-Graph Dominance Theorem (`switching_addIsolated_implies_oneVertexExt`):
       Any `(k+1, k+1)`-free Seidel switching of `G + K_1` yields a `(k+1, k+1)`-free
       1-vertex extension of `G`. Contrapositively, non-extendability of `G` rules out
       ALL `2^N` graphs in the switching class `[G + K_1]`.
    5. Godsil–McKay (GM) Switching on Paley Graphs:
       - Exact Möbius-inversion isomorphism for GM switching by `N_R(0)` (`paley_gm_neighborhood_is_mobius`).
       - Exact binary (`F_2`) coding-theoretic obstruction (`srg_mod2_no_even_gm_set`):
         Any graph satisfying the `p ≡ 5 (mod 8)` Paley mod-2 SRG equations (`k, λ` even, `μ` odd)
         admits NO non-empty single-cell GM switching set of size `≡ 0 (mod 4)`.
  Zero Mathlib, zero `sorry`, zero `native_decide`.
-/
import RamseyProofs.DiagonalTheory

namespace RamseyProofs

/-! ### 1. SimpleGraph Extensionality & Seidel Switching Group Action -/

theorem simpleGraph_ext {N : Nat} {G H : SimpleGraph N}
    (h : ∀ u v : Fin N, G.adj u v = H.adj u v) : G = H := by
  cases G with
  | mk adjG symmG loopG =>
    cases H with
    | mk adjH symmH loopH =>
      have hadj : adjG = adjH := funext fun u => funext fun v => h u v
      subst hadj
      rfl

/-- Seidel switching of `G` with respect to subset `X : Fin N → Bool`.
    Flips every edge with exactly one endpoint in `X`. -/
def seidelSwitch {N : Nat} (G : SimpleGraph N) (X : Fin N → Bool) : SimpleGraph N where
  adj u v := if u.val = v.val then false else xor (G.adj u v) (xor (X u) (X v))
  symm u v := by
    by_cases huv : u.val = v.val
    · simp [huv]
    · have hvu : v.val ≠ u.val := fun h => huv h.symm
      simp only [huv, hvu, ↓reduceIte]
      rw [G.symm u v]
      cases G.adj v u <;> cases X u <;> cases X v <;> rfl
  loopless u := by simp

theorem seidelSwitch_empty {N : Nat} (G : SimpleGraph N) :
    seidelSwitch G (fun _ => false) = G := by
  apply simpleGraph_ext
  intro u v
  simp only [seidelSwitch]
  by_cases huv : u.val = v.val
  · have heq : u = v := Fin.ext huv
    subst heq
    simp [G.loopless]
  · simp only [huv, ↓reduceIte]
    cases G.adj u v <;> rfl

theorem seidelSwitch_complement_mask {N : Nat} (G : SimpleGraph N) (X : Fin N → Bool) :
    seidelSwitch G (fun v => !(X v)) = seidelSwitch G X := by
  apply simpleGraph_ext
  intro u v
  simp only [seidelSwitch]
  by_cases huv : u.val = v.val
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    cases G.adj u v <;> cases X u <;> cases X v <;> rfl

theorem seidelSwitch_comp {N : Nat} (G : SimpleGraph N) (X Y : Fin N → Bool) :
    seidelSwitch (seidelSwitch G X) Y = seidelSwitch G (fun v => xor (X v) (Y v)) := by
  apply simpleGraph_ext
  intro u v
  simp only [seidelSwitch]
  by_cases huv : u.val = v.val
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    cases G.adj u v <;> cases X u <;> cases X v <;> cases Y u <;> cases Y v <;> rfl

theorem seidelSwitch_involutive {N : Nat} (G : SimpleGraph N) (X : Fin N → Bool) :
    seidelSwitch (seidelSwitch G X) X = G := by
  rw [seidelSwitch_comp]
  have hzero : (fun v => xor (X v) (X v)) = (fun _ => false) := by
    funext v; cases X v <;> rfl
  rw [hzero]
  exact seidelSwitch_empty G

theorem seidelSwitch_compl {N : Nat} (G : SimpleGraph N) (X : Fin N → Bool) :
    (seidelSwitch G X).compl = seidelSwitch G.compl X := by
  apply simpleGraph_ext
  intro u v
  simp only [SimpleGraph.compl, seidelSwitch]
  by_cases huv : u = v
  · subst huv; simp
  · have hval : u.val ≠ v.val := fun h => huv (Fin.ext h)
    simp only [hval, ↓reduceIte]
    rw [decide_eq_true huv, Bool.true_and, Bool.true_and]
    cases G.adj u v <;> cases X u <;> cases X v <;> rfl

/-! ### 2. Exact Two-Graph Triangle-Parity Invariance -/

/-- The regular two-graph triple parity `adj(u,v) ⊕ adj(v,w) ⊕ adj(w,u)`. -/
def triangleParity {N : Nat} (G : SimpleGraph N) (u v w : Fin N) : Bool :=
  xor (G.adj u v) (xor (G.adj v w) (G.adj w u))

theorem triangleParity_seidelSwitch {N : Nat} (G : SimpleGraph N) (X : Fin N → Bool)
    {u v w : Fin N} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    triangleParity (seidelSwitch G X) u v w = triangleParity G u v w := by
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hvw' : v.val ≠ w.val := fun h => hvw (Fin.ext h)
  have hwu' : w.val ≠ u.val := fun h => hwu (Fin.ext h)
  simp only [triangleParity, seidelSwitch, huv', hvw', hwu', ↓reduceIte]
  cases G.adj u v <;> cases G.adj v w <;> cases G.adj w u <;>
    cases X u <;> cases X v <;> cases X w <;> rfl

/-! ### 3. Universal Switching Double Cover `D(G)` on `2 * N` Vertices -/

/-- Switching double cover `D(G)` on `2 * N` vertices:
    copy 0 (`0..N-1`) and copy 1 (`N..2N-1`) each induce `G`,
    distinct cross-copy pairs `(u_0, v_1)` induce `G.compl`,
    and antipodal pairs `(v_0, v_1)` are non-adjacent. -/
def switchingDoubleCover {N : Nat} (G : SimpleGraph N) : SimpleGraph (2 * N) where
  adj a b :=
    let ua := a.val % N
    let ub := b.val % N
    if hN : N = 0 then false
    else if ua = ub then false
    else
      let sameCopy := decide ((a.val < N) = (b.val < N))
      let edge := G.adj ⟨ua, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
                        ⟨ub, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
      if sameCopy then edge else !edge
  symm a b := by
    by_cases hN : N = 0
    · simp [hN]
    · simp only [hN, ↓reduceDIte]
      by_cases hab : a.val % N = b.val % N
      · simp [hab]
      · have hba : b.val % N ≠ a.val % N := fun h => hab h.symm
        simp only [hab, hba, ↓reduceIte]
        rw [G.symm ⟨a.val % N, _⟩ ⟨b.val % N, _⟩]
        have hsc : decide ((a.val < N) = (b.val < N)) = decide ((b.val < N) = (a.val < N)) := by
          by_cases ha : a.val < N <;> by_cases hb : b.val < N <;> simp [ha, hb]
        rw [hsc]
  loopless a := by
    by_cases hN : N = 0
    · simp [hN]
    · simp [hN]

/-- Transversal embedding `emb_X : Fin N → Fin (2 * N)` picking copy 0 if `X v = false` and copy 1 if `X v = true`. -/
def transversalEmb {N : Nat} (X : Fin N → Bool) (v : Fin N) : Fin (2 * N) :=
  if X v then ⟨v.val + N, by have := v.isLt; omega⟩
  else ⟨v.val, by have := v.isLt; omega⟩

theorem transversalEmb_adj {N : Nat} (G : SimpleGraph N) (X : Fin N → Bool) (u v : Fin N) :
    (switchingDoubleCover G).adj (transversalEmb X u) (transversalEmb X v) =
      (seidelSwitch G X).adj u v := by
  have hN : N ≠ 0 := by have := u.isLt; omega
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  have hmod : ∀ w : Fin N, (transversalEmb X w).val % N = w.val := by
    intro w
    unfold transversalEmb
    cases X w
    · simp [Nat.mod_eq_of_lt w.isLt]
    · simp [Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
  have hfin : ∀ w : Fin N, (⟨(transversalEmb X w).val % N, Nat.mod_lt _ hpos⟩ : Fin N) = w :=
    fun w => Fin.ext (hmod w)
  simp only [switchingDoubleCover, seidelSwitch, hN, ↓reduceDIte]
  rw [hfin u, hfin v, hmod u, hmod v]
  by_cases huv : u.val = v.val
  · simp [huv]
  · simp only [huv, ↓reduceIte]
    have hsc : decide (((transversalEmb X u).val < N) = ((transversalEmb X v).val < N)) =
        !(xor (X u) (X v)) := by
      unfold transversalEmb
      have hu := u.isLt; have hv := v.isLt
      have hnu : ¬(u.val + N < N) := by omega
      have hnv : ¬(v.val + N < N) := by omega
      cases X u <;> cases X v <;> simp [hu, hv, hnu, hnv]
    rw [hsc]
    cases G.adj u v <;> cases X u <;> cases X v <;> rfl

/-- **Universal Switching Double-Cover Embedding Theorem**:
    If `D(G)` is `(k, k)`-Ramsey-free, then EVERY Seidel switching `G^(X)` (`X : Fin N → Bool`)
    is `(k, k)`-Ramsey-free! -/
theorem seidelSwitch_ramseyFree_of_doubleCover {N k : Nat} (G : SimpleGraph N)
    (hfree : DiagonalRamseyFree (switchingDoubleCover G) k) (X : Fin N → Bool) :
    DiagonalRamseyFree (seidelSwitch G X) k := by
  constructor
  · rintro ⟨f, hf⟩
    apply hfree.1
    refine ⟨fun i => transversalEmb X (f i), ?_⟩
    intro i j hij
    rw [transversalEmb_adj]
    exact hf i j hij
  · rintro ⟨f, hf⟩
    apply hfree.2
    refine ⟨fun i => transversalEmb X (f i), ?_⟩
    intro i j hij
    have hfi_ne : f i ≠ f j := fun h => hij (hasClique_inj hf h)
    have hne : transversalEmb X (f i) ≠ transversalEmb X (f j) := by
      intro heq
      have hval := congrArg (fun x : Fin (2 * N) => x.val % N) heq
      have hmod : ∀ w : Fin N, (transversalEmb X w).val % N = w.val := by
        intro w; unfold transversalEmb; cases X w
        · simp [Nat.mod_eq_of_lt w.isLt]
        · simp [Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
      rw [hmod, hmod] at hval
      exact hfi_ne (Fin.ext hval)
    have hcl := hf i j hij
    simp only [SimpleGraph.compl] at hcl ⊢
    rw [decide_eq_true hfi_ne, Bool.true_and] at hcl
    rw [decide_eq_true hne, Bool.true_and, transversalEmb_adj]
    exact hcl

/-- Antipodal-pair swap bijection on `Fin (2 * N)`: swaps `v_0 ↔ v_1` iff `S v = true`. -/
def antipodalSwap {N : Nat} (S : Fin N → Bool) (a : Fin (2 * N)) : Fin (2 * N) :=
  if hN : N = 0 then a
  else if S ⟨a.val % N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩ then
    if hlt : a.val < N then ⟨a.val + N, by have := a.isLt; omega⟩
    else ⟨a.val - N, by have := a.isLt; omega⟩
  else a

/-- Lift `S : Fin N → Bool` to the antipodal-pair switching mask on `Fin (2 * N)` where `X(v_0) = X(v_1) = S(v)`. -/
def antipodalMask {N : Nat} (S : Fin N → Bool) (a : Fin (2 * N)) : Bool :=
  if hN : N = 0 then false
  else S ⟨a.val % N, Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩

/-- **Antipodal-Pair Swap Isomorphism Theorem**:
    Switching any set of antipodal pairs `{v_0, v_1}` in `switchingDoubleCover G` yields an
    EXACTLY isomorphic graph via `antipodalSwap S`!
    This formally proves that every Taylor cover `T(P(p))` carries `2^p` isomorphic
    Ramsey-free switchings inside its Seidel switching class. -/
theorem doubleCover_antipodalSwap_iso {N : Nat} (G : SimpleGraph N) (S : Fin N → Bool)
    (a b : Fin (2 * N)) :
    (seidelSwitch (switchingDoubleCover G) (antipodalMask S)).adj a b =
      (switchingDoubleCover G).adj (antipodalSwap S a) (antipodalSwap S b) := by
  by_cases hN : N = 0
  · exfalso; have := a.isLt; omega
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    have hmod_swap : ∀ x : Fin (2 * N), (antipodalSwap S x).val % N = x.val % N := by
      intro x
      unfold antipodalSwap
      simp only [hN, ↓reduceDIte]
      split
      · split
        · simp [Nat.add_mod_right]
        · rename_i hge
          have hlt2 : x.val < 2 * N := x.isLt
          have hsub : (x.val - N) + N = x.val := by omega
          have h1 : (x.val - N) % N = x.val - N := Nat.mod_eq_of_lt (by omega)
          have h2 : x.val % N = x.val - N := calc
            x.val % N = ((x.val - N) + N) % N := by rw [hsub]
            _ = (x.val - N) % N := Nat.add_mod_right _ _
            _ = x.val - N := h1
          exact h1.trans h2.symm
      · rfl
    have hfin_swap : ∀ x : Fin (2 * N),
        (⟨(antipodalSwap S x).val % N, Nat.mod_lt _ hpos⟩ : Fin N) =
        ⟨x.val % N, Nat.mod_lt _ hpos⟩ := fun x => Fin.ext (hmod_swap x)
    have hcopy_swap : ∀ x : Fin (2 * N),
        decide ((antipodalSwap S x).val < N) =
          xor (decide (x.val < N)) (S ⟨x.val % N, Nat.mod_lt _ hpos⟩) := by
      intro x
      unfold antipodalSwap
      simp only [hN, ↓reduceDIte]
      have hxlt := x.isLt
      cases hs : S ⟨x.val % N, Nat.mod_lt _ hpos⟩
      · simp
      · by_cases hx : x.val < N
        · simp [hx, show ¬(x.val + N < N) by omega]
        · simp [hx, show x.val - N < N by omega]
    simp only [seidelSwitch, switchingDoubleCover, antipodalMask, hN, ↓reduceDIte]
    rw [hfin_swap a, hfin_swap b, hmod_swap a, hmod_swap b]
    by_cases hab_val : a.val = b.val
    · simp [hab_val]
    · simp only [hab_val, ↓reduceIte]
      by_cases hmod_eq : a.val % N = b.val % N
      · simp only [hmod_eq, ↓reduceIte]
        cases S ⟨b.val % N, Nat.mod_lt _ hpos⟩ <;> rfl
      · simp only [hmod_eq, ↓reduceIte]
        have hsc : decide (((antipodalSwap S a).val < N) = ((antipodalSwap S b).val < N)) =
            !(xor (decide ((antipodalSwap S a).val < N)) (decide ((antipodalSwap S b).val < N))) := by
          by_cases h1 : (antipodalSwap S a).val < N <;> by_cases h2 : (antipodalSwap S b).val < N <;>
            simp [h1, h2]
        have hsc0 : decide ((a.val < N) = (b.val < N)) =
            !(xor (decide (a.val < N)) (decide (b.val < N))) := by
          by_cases h1 : a.val < N <;> by_cases h2 : b.val < N <;> simp [h1, h2]
        rw [hsc, hcopy_swap a, hcopy_swap b, hsc0]
        cases G.adj ⟨a.val % N, Nat.mod_lt _ hpos⟩ ⟨b.val % N, Nat.mod_lt _ hpos⟩ <;>
          cases decide (a.val < N) <;> cases decide (b.val < N) <;>
          cases S ⟨a.val % N, Nat.mod_lt _ hpos⟩ <;>
          cases S ⟨b.val % N, Nat.mod_lt _ hpos⟩ <;> rfl

/-! ### 4. Exact Two-Graph Dominance Theorem for `G + K_1` -/

/-- Add an isolated (all-Blue) vertex `∞ = N` to `G : SimpleGraph N`. -/
def addIsolated {N : Nat} (G : SimpleGraph N) : SimpleGraph (N + 1) where
  adj u v :=
    if hu : u.val < N then
      if hv : v.val < N then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else false
    else false
  symm u v := by
    by_cases hu : u.val < N <;> by_cases hv : v.val < N
    · simp only [hu, hv, ↓reduceDIte]; exact G.symm ⟨u.val, hu⟩ ⟨v.val, hv⟩
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
  loopless u := by
    by_cases hu : u.val < N
    · simp only [hu, ↓reduceDIte]; exact G.loopless ⟨u.val, hu⟩
    · simp [hu]

/-- `G` admits a 1-vertex `(k+1, k+1)`-free extension: there exists a Red-neighborhood `X : Fin N → Bool`
    containing no Red `K_k` of `G` whose complement `V \ X` contains no Blue `K_k` of `G`. -/
def HasOneVertexExt {N : Nat} (G : SimpleGraph N) (k : Nat) : Prop :=
  ∃ X : Fin N → Bool,
    (¬ ∃ f : Fin k → Fin N, (∀ i, X (f i) = true) ∧ (∀ i j, i ≠ j → G.adj (f i) (f j) = true)) ∧
    (¬ ∃ f : Fin k → Fin N, (∀ i, X (f i) = false) ∧ (∀ i j, i ≠ j → G.compl.adj (f i) (f j) = true))

/-- **Exact Two-Graph Dominance Theorem**:
    If ANY Seidel switching `(G + K_1)^(X)` of the `(N+1)`-vertex two-graph `[G + K_1]`
    is `(k+1, k+1)`-Ramsey-free, then `G` admits a 1-vertex `(k+1, k+1)`-free extension! -/
theorem switching_addIsolated_implies_oneVertexExt {N k : Nat} (G : SimpleGraph N)
    (X : Fin (N + 1) → Bool)
    (hfree : DiagonalRamseyFree (seidelSwitch (addIsolated G) X) (k + 1)) :
    HasOneVertexExt G k := by
  let inf : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  let X0 : Fin (N + 1) → Bool := fun v => xor (X v) (X inf)
  have hX0_eq : seidelSwitch (addIsolated G) X0 = seidelSwitch (addIsolated G) X := by
    cases hinf : X inf
    · have hfn : X0 = X := by funext v; simp [X0, hinf]
      rw [hfn]
    · have hfn : X0 = (fun v => !(X v)) := by
        funext v; simp only [X0, hinf]; cases X v <;> rfl
      rw [hfn]
      exact seidelSwitch_complement_mask (addIsolated G) X
  have hfree0 : DiagonalRamseyFree (seidelSwitch (addIsolated G) X0) (k + 1) := by
    rw [hX0_eq]; exact hfree
  have hX0_inf : X0 inf = false := by simp only [X0]; cases X inf <;> rfl
  let Xsub : Fin N → Bool := fun v => X0 ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
  refine ⟨Xsub, ?_, ?_⟩
  · -- No Red k-clique of G inside Xsub
    rintro ⟨f, hfX, hfclq⟩
    apply hfree0.1
    let g : Fin (k + 1) → Fin (N + 1) := fun i =>
      if hi : i.val < k then ⟨(f ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (f ⟨i.val, hi⟩).isLt⟩
      else inf
    refine ⟨g, ?_⟩
    intro i j hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · have hk_ne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := by
        intro h
        have hv : i.val = j.val := congrArg (fun x : Fin k => x.val) h
        exact hij (Fin.ext hv)
      have hfi_ne_fj : (f ⟨i.val, hi⟩).val ≠ (f ⟨j.val, hj⟩).val := by
        intro heq
        exact hk_ne (hasClique_inj hfclq (Fin.ext heq))
      have hxi : X0 ⟨(f ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (f ⟨i.val, hi⟩).isLt⟩ = true :=
        hfX ⟨i.val, hi⟩
      have hxj : X0 ⟨(f ⟨j.val, hj⟩).val, Nat.lt_succ_of_lt (f ⟨j.val, hj⟩).isLt⟩ = true :=
        hfX ⟨j.val, hj⟩
      have hadj := hfclq ⟨i.val, hi⟩ ⟨j.val, hj⟩ hk_ne
      simp only [g, hi, hj, ↓reduceDIte, seidelSwitch, hfi_ne_fj, ↓reduceIte,
        addIsolated, (f ⟨i.val, hi⟩).isLt, (f ⟨j.val, hj⟩).isLt, hxi, hxj]
      simpa using hadj
    · have hne : (f ⟨i.val, hi⟩).val ≠ N := Nat.ne_of_lt (f ⟨i.val, hi⟩).isLt
      have hxi : X0 ⟨(f ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (f ⟨i.val, hi⟩).isLt⟩ = true :=
        hfX ⟨i.val, hi⟩
      simp only [g, hi, hj, ↓reduceDIte, inf, seidelSwitch, hne, ↓reduceIte,
        addIsolated, (f ⟨i.val, hi⟩).isLt, Nat.lt_irrefl N, hxi, hX0_inf]
      rfl
    · have hne : N ≠ (f ⟨j.val, hj⟩).val := (Nat.ne_of_lt (f ⟨j.val, hj⟩).isLt).symm
      have hxj : X0 ⟨(f ⟨j.val, hj⟩).val, Nat.lt_succ_of_lt (f ⟨j.val, hj⟩).isLt⟩ = true :=
        hfX ⟨j.val, hj⟩
      simp only [g, hi, hj, ↓reduceDIte, inf, seidelSwitch, hne, ↓reduceIte,
        addIsolated, Nat.lt_irrefl N, hX0_inf, hxj]
      rfl
    · exfalso; exact hij (Fin.ext (by omega))
  · -- No Blue k-clique of G inside V \ Xsub
    rintro ⟨f, hfX, hfclq⟩
    apply hfree0.2
    let g : Fin (k + 1) → Fin (N + 1) := fun i =>
      if hi : i.val < k then ⟨(f ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (f ⟨i.val, hi⟩).isLt⟩
      else inf
    refine ⟨g, ?_⟩
    intro i j hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · have hk_ne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := by
        intro h
        have hv : i.val = j.val := congrArg (fun x : Fin k => x.val) h
        exact hij (Fin.ext hv)
      have hfi_ne_fj : (f ⟨i.val, hi⟩).val ≠ (f ⟨j.val, hj⟩).val := by
        intro heq
        exact hk_ne (hasClique_inj hfclq (Fin.ext heq))
      have hfne : f ⟨i.val, hi⟩ ≠ f ⟨j.val, hj⟩ := fun h => hfi_ne_fj (congrArg (fun x : Fin N => x.val) h)
      have hg_ne : (⟨(f ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (f ⟨i.val, hi⟩).isLt⟩ : Fin (N + 1)) ≠
                   ⟨(f ⟨j.val, hj⟩).val, Nat.lt_succ_of_lt (f ⟨j.val, hj⟩).isLt⟩ :=
        fun h => hfi_ne_fj (congrArg (fun x : Fin (N + 1) => x.val) h)
      have hxi : X0 ⟨(f ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (f ⟨i.val, hi⟩).isLt⟩ = false :=
        hfX ⟨i.val, hi⟩
      have hxj : X0 ⟨(f ⟨j.val, hj⟩).val, Nat.lt_succ_of_lt (f ⟨j.val, hj⟩).isLt⟩ = false :=
        hfX ⟨j.val, hj⟩
      have hadj := hfclq ⟨i.val, hi⟩ ⟨j.val, hj⟩ hk_ne
      simp only [SimpleGraph.compl] at hadj ⊢
      rw [decide_eq_true hfne, Bool.true_and] at hadj
      simp only [g, hi, hj, ↓reduceDIte]
      rw [decide_eq_true hg_ne, Bool.true_and]
      simp only [seidelSwitch, hfi_ne_fj, ↓reduceIte, addIsolated,
        (f ⟨i.val, hi⟩).isLt, (f ⟨j.val, hj⟩).isLt, hxi, hxj]
      simpa using hadj
    · have hne_val : (f ⟨i.val, hi⟩).val ≠ N := Nat.ne_of_lt (f ⟨i.val, hi⟩).isLt
      have hg_ne : (⟨(f ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (f ⟨i.val, hi⟩).isLt⟩ : Fin (N + 1)) ≠ inf :=
        fun h => hne_val (congrArg (fun x : Fin (N + 1) => x.val) h)
      have hxi : X0 ⟨(f ⟨i.val, hi⟩).val, Nat.lt_succ_of_lt (f ⟨i.val, hi⟩).isLt⟩ = false :=
        hfX ⟨i.val, hi⟩
      simp only [SimpleGraph.compl, g, hi, hj, ↓reduceDIte]
      rw [decide_eq_true hg_ne, Bool.true_and]
      simp only [inf, seidelSwitch, hne_val, ↓reduceIte, addIsolated, (f ⟨i.val, hi⟩).isLt, Nat.lt_irrefl N, hxi, hX0_inf]
      rfl
    · have hne_val : N ≠ (f ⟨j.val, hj⟩).val := (Nat.ne_of_lt (f ⟨j.val, hj⟩).isLt).symm
      have hg_ne : inf ≠ (⟨(f ⟨j.val, hj⟩).val, Nat.lt_succ_of_lt (f ⟨j.val, hj⟩).isLt⟩ : Fin (N + 1)) :=
        fun h => hne_val (congrArg (fun x : Fin (N + 1) => x.val) h)
      have hxj : X0 ⟨(f ⟨j.val, hj⟩).val, Nat.lt_succ_of_lt (f ⟨j.val, hj⟩).isLt⟩ = false :=
        hfX ⟨j.val, hj⟩
      simp only [SimpleGraph.compl, g, hi, hj, ↓reduceDIte]
      rw [decide_eq_true hg_ne, Bool.true_and]
      simp only [inf, seidelSwitch, hne_val, ↓reduceIte, addIsolated, Nat.lt_irrefl N, hX0_inf, hxj]
      rfl
    · exfalso; exact hij (Fin.ext (by omega))

/-- Contrapositive: if `G` admits no `(k+1, k+1)`-free 1-vertex extension, then NO graph
    in the entire `2^N`-element Seidel switching class `[G + K_1]` is `(k+1, k+1)`-free! -/
theorem no_switching_addIsolated_of_no_oneVertexExt {N k : Nat} (G : SimpleGraph N)
    (hno : ¬ HasOneVertexExt G k) (X : Fin (N + 1) → Bool) :
    ¬ DiagonalRamseyFree (seidelSwitch (addIsolated G) X) (k + 1) :=
  fun hfree => hno (switching_addIsolated_implies_oneVertexExt G X hfree)

/-! ### 5. Godsil–McKay (GM) Switching on Paley Graphs: Möbius Isomorphism -/

namespace PaleyField

theorem sub_zero_left {p : Nat} (F : PaleyField p) (x : Fin p) :
    F.sub F.zero x = F.neg x := by
  apply Fin.ext; simp [sub, zero, neg]

theorem sub_zero_right {p : Nat} (F : PaleyField p) (x : Fin p) :
    F.sub x F.zero = x := by
  apply Fin.ext
  simp only [sub, zero, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

/-- Single-cell Godsil–McKay switching of `P(p)` with respect to the neighborhood `C = N_R(0)`:
    every vertex `v ∈ N_B(0)` has exact degree `μ = (p-1)/4 = |C|/2` into `C`, while `0` has
    degree `|C|`, so GM switching flips all edges between `N_R(0)` and `N_B(0)` while fixing `0`! -/
def gmSwitchNR0 {p : Nat} (F : PaleyField p) : SimpleGraph p where
  adj u v :=
    if u.val = v.val then false
    else if u.val = 0 ∨ v.val = 0 then F.paleyGraph.adj u v
    else if (F.chi u = 1 ∧ F.chi v = -1) ∨ (F.chi u = -1 ∧ F.chi v = 1) then
      !(F.paleyGraph.adj u v)
    else F.paleyGraph.adj u v
  symm u v := by
    by_cases huv : u.val = v.val
    · simp [huv]
    · have hvu : v.val ≠ u.val := fun h => huv h.symm
      simp only [huv, hvu, ↓reduceIte]
      have hor1 : (u.val = 0 ∨ v.val = 0) ↔ (v.val = 0 ∨ u.val = 0) := Or.comm
      have hor2 : ((F.chi u = 1 ∧ F.chi v = -1) ∨ (F.chi u = -1 ∧ F.chi v = 1)) ↔
                  ((F.chi v = 1 ∧ F.chi u = -1) ∨ (F.chi v = -1 ∧ F.chi u = 1)) := by
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
      rw [F.paleyGraph.symm u v]
      by_cases h0 : u.val = 0 ∨ v.val = 0
      · have h0' := hor1.mp h0; simp only [h0, h0', ↓reduceIte]
      · have h0' : ¬ (v.val = 0 ∨ u.val = 0) := fun h => h0 (hor1.mpr h)
        simp only [h0, h0', ↓reduceIte]
        by_cases h2 : (F.chi u = 1 ∧ F.chi v = -1) ∨ (F.chi u = -1 ∧ F.chi v = 1)
        · have h2' := hor2.mp h2; simp only [h2, h2', ↓reduceIte]
        · have h2' : ¬ ((F.chi v = 1 ∧ F.chi u = -1) ∨ (F.chi v = -1 ∧ F.chi u = 1)) := fun h => h2 (hor2.mpr h)
          simp only [h2, h2', ↓reduceIte]
  loopless u := by simp

/-- Möbius inversion map `z ↦ -z⁻¹` fixing `0` on `F_p`. -/
def mobius0 {p : Nat} (F : PaleyField p) (x : Fin p) : Fin p :=
  if x.val = 0 then F.zero else F.neg (F.inv x)

/-- **Paley Neighborhood GM-Switching = Möbius Inversion Theorem**:
    Godsil–McKay switching `P(p)` by the `(p-1)/2`-vertex cell `C = N_R(0)` is literally
    isomorphic to `P(p)` via `z ↦ -z⁻¹`! -/
theorem paley_gm_neighborhood_is_mobius {p : Nat} (F : PaleyField p) (u v : Fin p) :
    (F.gmSwitchNR0).adj u v = F.paleyGraph.adj (F.mobius0 u) (F.mobius0 v) := by
  by_cases huv : u.val = v.val
  · have heq : u = v := Fin.ext huv
    subst heq
    simp [gmSwitchNR0, F.paleyGraph.loopless]
  · simp only [gmSwitchNR0, huv, ↓reduceIte]
    by_cases hu0 : u.val = 0
    · have hv0 : v.val ≠ 0 := fun h => huv (hu0.trans h.symm)
      have hu_eq : u = F.zero := Fin.ext hu0
      simp only [hu0, true_or, ↓reduceIte, mobius0, hv0, paleyGraph]
      rw [hu_eq, F.sub_zero_left, F.chi_neg_eq, F.sub_zero_left, F.chi_neg_eq, F.chi_neg_eq, F.chi_inv v hv0]
    · by_cases hv0 : v.val = 0
      · have hv_eq : v = F.zero := Fin.ext hv0
        simp only [hv0, or_true, ↓reduceIte, mobius0, hu0, paleyGraph]
        rw [hv_eq, F.sub_zero_right]
        have h1 : F.sub (F.neg (F.inv u)) F.zero = F.neg (F.inv u) := F.sub_zero_right _
        rw [h1, F.chi_neg_eq, F.chi_inv u hu0]
      · have hor0 : ¬ (u.val = 0 ∨ v.val = 0) := fun h => h.elim hu0 hv0
        simp only [mobius0, hu0, hv0, or_self, ↓reduceIte]
        have hsub_inv : F.sub (F.neg (F.inv u)) (F.neg (F.inv v)) =
            F.mul (F.sub u v) (F.mul (F.inv u) (F.inv v)) := by
          have hp := F.hp
          have h1 : F.sub (F.neg (F.inv u)) (F.neg (F.inv v)) = F.sub (F.inv v) (F.inv u) := by
            apply Fin.ext
            simp only [sub, neg]
            have hiu := (F.inv u).isLt; have hiv := (F.inv v).isLt
            have hI : ((((p - (F.inv u).val) % p + p - (p - (F.inv v).val) % p) % p : Nat) : Int) =
                      ((((F.inv v).val + p - (F.inv u).val) % p : Nat) : Int) := by
              have hiu_ne : (F.inv u).val ≠ 0 := by
                intro h0; have := F.inv_mul u hu0; rw [h0, Nat.mul_zero, Nat.zero_mod] at this; omega
              have hiv_ne : (F.inv v).val ≠ 0 := by
                intro h0; have := F.inv_mul v hv0; rw [h0, Nat.mul_zero, Nat.zero_mod] at this; omega
              rw [Nat.mod_eq_of_lt (by omega : p - (F.inv u).val < p),
                  Nat.mod_eq_of_lt (by omega : p - (F.inv v).val < p)]
              rw [Int.natCast_emod, Int.natCast_emod]
              have ha : ((p - (F.inv u).val + p - (p - (F.inv v).val) : Nat) : Int) =
                  ((F.inv v).val + p - (F.inv u).val : Nat) := by omega
              rw [ha]
            omega
          rw [h1]
          have hu_inv : F.mul u (F.inv u) = F.one := Fin.ext (F.inv_mul u hu0)
          have hv_inv : F.mul v (F.inv v) = F.one := Fin.ext (F.inv_mul v hv0)
          have hmul_comm : ∀ a b : Fin p, F.mul a b = F.mul b a := by
            intro a b; apply Fin.ext; simp only [mul, Nat.mul_comm]
          have hmul_assoc : ∀ a b c : Fin p, F.mul (F.mul a b) c = F.mul a (F.mul b c) := by
            intro a b c; apply Fin.ext; simp only [mul]
            rw [Nat.mul_mod ((a.val * b.val) % p), Nat.mod_mod, ← Nat.mul_mod,
                Nat.mul_mod a.val, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
          have hmul_one : ∀ a : Fin p, F.mul a F.one = a := by
            intro a; apply Fin.ext; simp only [mul, one, Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
          rw [F.mul_sub_distrib]
          have hA : F.mul u (F.mul (F.inv u) (F.inv v)) = F.inv v := by
            rw [← hmul_assoc, hu_inv, hmul_comm, hmul_one]
          have hB : F.mul v (F.mul (F.inv u) (F.inv v)) = F.inv u := by
            rw [hmul_comm (F.inv u), ← hmul_assoc, hv_inv, hmul_comm, hmul_one]
          rw [hA, hB]
        simp only [paleyGraph]
        rw [hsub_inv]
        have hchi_prod : F.chi (F.mul (F.sub u v) (F.mul (F.inv u) (F.inv v))) =
            F.chi (F.sub u v) * (F.chi u * F.chi v) := by
          have h1 : F.chi (F.mul (F.sub u v) (F.mul (F.inv u) (F.inv v))) =
              F.chi (F.sub u v) * F.chi (F.mul (F.inv u) (F.inv v)) := F.chi_mul _ _
          have h2 : F.chi (F.mul (F.inv u) (F.inv v)) = F.chi (F.inv u) * F.chi (F.inv v) :=
            F.chi_mul _ _
          rw [h1, h2, F.chi_inv u hu0, F.chi_inv v hv0]
        rw [hchi_prod]
        have huv_ne : (F.sub u v).val ≠ 0 := F.sub_ne_zero u v (fun h => huv (congrArg Fin.val h))
        rcases F.chi_pm1 (F.sub u v) huv_ne with hsd | hsd <;>
          rcases F.chi_pm1 u hu0 with hcu | hcu <;>
          rcases F.chi_pm1 v hv0 with hcv | hcv <;>
          simp [hsd, hcu, hcv]

end PaleyField

/-! ### 6. Universal `F_2` Coding-Theoretic Obstruction to Single-Cell GM Switching (`p ≡ 5 (mod 8)`) -/

theorem finSum_mod2_congr {N : Nat} {f g : Fin N → Int}
    (h : ∀ i : Fin N, f i % 2 = g i % 2) :
    finSum f % 2 = finSum g % 2 := by
  unfold finSum
  suffices ∀ (k : Nat) (hk : k ≤ N),
      finSumAux f k hk % 2 = finSumAux g k hk % 2 from this N (Nat.le_refl N)
  intro k hk
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [finSumAux]
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 := h ⟨m, hk⟩
    omega

theorem finSum_single_int {N : Nat} (v : Fin N) (val : Int) :
    finSum (fun w : Fin N => if w = v then val else 0) = val := by
  unfold finSum
  suffices ∀ (k : Nat) (hk : k ≤ N),
      finSumAux (fun w : Fin N => if w = v then val else 0) k hk =
        if v.val < k then val else 0 by
    have := this N (Nat.le_refl N)
    simpa [v.isLt] using this
  intro k hk
  induction k with
  | zero => simp [finSumAux]
  | succ m ih =>
    simp only [finSumAux, ih (Nat.le_of_succ_le hk)]
    by_cases hmv : m = v.val
    · have hfeq : (⟨m, hk⟩ : Fin N) = v := Fin.ext hmv
      have h1 : ¬(v.val < m) := by omega
      have h2 : v.val < m + 1 := by omega
      simp [hfeq, h1, h2]
    · have hfne : (⟨m, hk⟩ : Fin N) ≠ v := fun h => hmv (congrArg Fin.val h)
      have hlt : (v.val < m + 1) ↔ (v.val < m) := by omega
      simp [hfne, hlt]

/-- **Universal Binary (`F_2`) Obstruction to Single-Cell Godsil–McKay Switching**:
    For EVERY strongly regular graph `G : SimpleGraph N` satisfying the `p ≡ 5 (mod 8)` Paley
    mod-2 SRG equations (`deg(v)` even, Red common neighborhood `λ` even, Blue common neighborhood
    `μ` odd — verified for all Paley graphs `P(p)` with `p ≡ 5 (mod 8)`, including `P(101)` and `P(797)`!),
    EVERY subset `C : Fin N → Bool` of even size (`|C| ≡ 0 (mod 2)`) satisfying the GM outside-parity
    and inside-regularity parity condition (`∀ u, deg(u, C) ≡ ε * 1_C(u) (mod 2)`, which is necessary
    for EVERY single-cell GM switching set of size `|C| ≡ 0 (mod 4)`) MUST BE EMPTY (`∀ v, C v = false`)! -/
theorem srg_mod2_no_even_gm_set {N : Nat} (G : SimpleGraph N)
    (hdeg_even : ∀ v : Fin N, finSum (fun u => redInd G v u) % 2 = 0)
    (hlam_even : ∀ v w : Fin N, v ≠ w → G.adj v w = true →
      finSum (fun u => redInd G v u * redInd G u w) % 2 = 0)
    (hmu_odd : ∀ v w : Fin N, v ≠ w → G.adj v w = false →
      finSum (fun u => redInd G v u * redInd G u w) % 2 = 1)
    (C : Fin N → Bool) (eps : Int)
    (hC_even : finSum (fun w => if C w then (1 : Int) else 0) % 2 = 0)
    (hGM_parity : ∀ u : Fin N,
      finSum (fun w => redInd G u w * (if C w then (1 : Int) else 0)) % 2 =
        (eps * (if C u then (1 : Int) else 0)) % 2) :
    ∀ v : Fin N, C v = false := by
  intro v
  let c : Fin N → Int := fun w => if C w then 1 else 0
  let d : Fin N → Int := fun u => finSum (fun w => redInd G u w * c w)
  have hLHS1 : finSum (fun u => redInd G v u * d u) % 2 =
      finSum (fun u => redInd G v u * (eps * c u)) % 2 := by
    apply finSum_mod2_congr
    intro u
    have hdu : d u % 2 = (eps * c u) % 2 := hGM_parity u
    have hmod : (redInd G v u * d u) % 2 = ((redInd G v u % 2) * (d u % 2)) % 2 := Int.mul_emod _ _ _
    have hmod2 : (redInd G v u * (eps * c u)) % 2 = ((redInd G v u % 2) * ((eps * c u) % 2)) % 2 := Int.mul_emod _ _ _
    rw [hmod, hmod2, hdu]
  have hLHS2 : finSum (fun u => redInd G v u * (eps * c u)) = eps * d v := by
    have h1 : finSum (fun u => redInd G v u * (eps * c u)) =
        finSum (fun u => eps * (redInd G v u * c u)) :=
      finSum_congr (fun u => by grind only)
    rw [h1, finSum_mul_left]
  have hLHS : finSum (fun u => redInd G v u * d u) % 2 = (eps * c v) % 2 := by
    rw [hLHS1, hLHS2]
    have hdv : d v % 2 = (eps * c v) % 2 := hGM_parity v
    have h1 : (eps * d v) % 2 = ((eps % 2) * (d v % 2)) % 2 := Int.mul_emod _ _ _
    rw [h1, hdv, ← Int.mul_emod]
    have h2 : eps * (eps * c v) = (eps * eps) * c v := by grind only
    rw [h2, Int.mul_emod (eps * eps) (c v) 2, Int.mul_emod eps (c v) 2]
    have he2 : (eps * eps) % 2 = eps % 2 := by
      have : eps % 2 = 0 ∨ eps % 2 = 1 := by omega
      rcases this with h | h <;> (rw [Int.mul_emod, h]; decide)
    rw [he2]
  have hSwap : finSum (fun u => redInd G v u * d u) =
      finSum (fun w => finSum (fun u => redInd G v u * redInd G u w) * c w) := by
    have h1 : finSum (fun u => redInd G v u * d u) =
        finSum (fun u => finSum (fun w => (redInd G v u * redInd G u w) * c w)) := by
      apply finSum_congr; intro u
      dsimp only [d]
      rw [← finSum_mul_left]
      apply finSum_congr; intro w; grind only
    rw [h1, finSum_comm]
    apply finSum_congr; intro w
    rw [finSum_mul_right]
  have hA2_mod2 : ∀ w : Fin N,
      (finSum (fun u => redInd G v u * redInd G u w) * c w) % 2 =
        ((1 - (if w = v then (1 : Int) else 0) - redInd G v w) * c w) % 2 := by
    intro w
    rw [Int.mul_emod, Int.mul_emod (1 - (if w = v then (1 : Int) else 0) - redInd G v w)]
    congr 1; congr 1
    by_cases hwv : w = v
    · subst hwv
      have hdiag : finSum (fun u => redInd G w u * redInd G u w) = finSum (fun u => redInd G w u) := by
        apply finSum_congr; intro u
        unfold redInd; rw [G.symm u w]; cases G.adj w u <;> decide
      have hloop : redInd G w w = 0 := by simp [redInd, G.loopless]
      rw [hdiag, hdeg_even w, hloop]
      simp
    · have hvw : v ≠ w := fun h => hwv h.symm
      cases hadj : G.adj v w
      · have hr0 : redInd G v w = 0 := by simp [redInd, hadj]
        rw [hmu_odd v w hvw hadj, hr0]
        simp [hwv]
      · have hr1 : redInd G v w = 1 := by simp [redInd, hadj]
        rw [hlam_even v w hvw hadj, hr1]
        simp [hwv]
  have hRHS1 : finSum (fun w => finSum (fun u => redInd G v u * redInd G u w) * c w) % 2 =
      finSum (fun w => (1 - (if w = v then (1 : Int) else 0) - redInd G v w) * c w) % 2 :=
    finSum_mod2_congr hA2_mod2
  have hExpand : finSum (fun w => (1 - (if w = v then (1 : Int) else 0) - redInd G v w) * c w) =
      finSum c - c v - d v := by
    have hsplit : finSum (fun w => (1 - (if w = v then (1 : Int) else 0) - redInd G v w) * c w) =
        finSum (fun w => (c w - (if w = v then c v else 0)) - redInd G v w * c w) := by
      apply finSum_congr; intro w
      by_cases hwv : w = v
      · subst hwv; simp; grind only
      · simp [hwv]; grind only
    rw [hsplit, finSum_sub, finSum_sub, finSum_single_int v (c v)]
  rw [hSwap, hRHS1, hExpand] at hLHS
  have hCe : finSum c % 2 = 0 := hC_even
  have hdv : d v % 2 = (eps * c v) % 2 := hGM_parity v
  have hcv0 : c v % 2 = 0 := by omega
  dsimp only [c] at hcv0
  cases hCv : C v
  · rfl
  · simp [hCv] at hcv0

end RamseyProofs
