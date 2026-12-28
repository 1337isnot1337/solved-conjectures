import Conjectures.SmallClassUniversal.BallCount
import Conjectures.SmallClassUniversal.Packing
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# A class of chains without a host

Given for every `k` finitely many matchings `F k i`, the class consists of the chains `chainOf F x`
in which the `k`-th tree is matched by `F k (x k)`.  This file bounds its number of ball types
(`ballCount_chains`) and shows with Baire's theorem that countably many graphs of finite maximum
degree do not contain all members, if every collection `F k` is unpackable (`no_hosts`).
-/

namespace SmallClassUniversal

open Set Vtx

section
variable {h M : ℕ → ℕ} (F : ∀ k, Fin (M k) → PerfMatching (h k))

/-- The chain of trees whose `k`-th tree is matched by `F k (x k)`. -/
abbrev chainOf (x : ∀ k, Fin (M k)) : SimpleGraph (Vtx h) := chain h fun k => F k (x k)

instance : Countable (Vtx h) :=
  Function.Injective.countable (f := fun a : Vtx h => (a.k, a.j, a.q)) fun a b hab => by
    simp only [Prod.mk.injEq] at hab
    exact Vtx.ext hab.1 hab.2.1 hab.2.2

/-- The class of all chains with matchings from `F`. -/
def chainClass : Set Gph := range fun x : ∀ k, Fin (M k) => (⟨Vtx h, chainOf F x⟩ : Gph)

/-! ### Ball types -/

/-- The number of a vertex within its tree. -/
def Vtx.heap (a : Vtx h) : ℕ := if a.j ≤ h a.k then 2 ^ (h a.k - a.j) + a.q else 0

theorem heap_lt (a : Vtx h) : a.heap < 2 ^ (h a.k + 1) := by
  unfold heap
  split_ifs with hc
  · have h1 := a.hq
    have h2 : 2 ^ (h a.k - a.j) ≤ 2 ^ h a.k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  · positivity

theorem heap_inj {a b : Vtx h} (hk : a.k = b.k) (hab : a.heap = b.heap) : a = b := by
  have hkh : h a.k = h b.k := by rw [hk]
  have h1 := a.hq
  have h2 := b.hq
  have h3 : 0 < 2 ^ (h a.k - a.j) := by positivity
  have h4 : 0 < 2 ^ (h b.k - b.j) := by positivity
  unfold heap at hab
  split_ifs at hab with hc hc' hc'
  · have h5 : h a.k - a.j = h b.k - b.j := by
      rcases lt_trichotomy (h a.k - a.j) (h b.k - b.j) with h | h | h
      · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_of_lt h)
        rw [Nat.succ_eq_add_one, pow_succ] at this; omega
      · exact h
      · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.succ_le_of_lt h)
        rw [Nat.succ_eq_add_one, pow_succ] at this; omega
    rw [h5] at hab
    exact Vtx.ext hk (by omega) (by omega)
  · omega
  · omega
  · rw [eq_path (by omega : h a.k < a.j), eq_path (by omega : h b.k < b.j), hk]

theorem ballCountLE_range {ι K : Type*} [Finite K] (g : ι → Gph) (r : ℕ)
    (c : (Σ i, (g i).V) → K) (hc : ∀ p q, c p = c q →
      RootedBallIso (g p.1).graph p.2 (g q.1).graph q.2 r) :
    BallCountLE (range g) r (Nat.card K) := by
  have hex : ∀ p : Point (range g), ∃ q : Σ i, (g i).V,
      RootedBallIso p.1.1.graph p.2 (g q.1).graph q.2 r := by
    rintro ⟨⟨_, ⟨i, rfl⟩⟩, v⟩
    exact ⟨⟨i, v⟩, ⟨SimpleGraph.Iso.refl, rfl⟩⟩
  choose q hq using hex
  refine ballCountLE_of_code (fun p => c (q p)) fun p p' hpp => ?_
  obtain ⟨φ, h1⟩ := hq p
  obtain ⟨ψ, h2⟩ := hc _ _ hpp
  obtain ⟨χ, h3⟩ := hq p'
  refine ⟨(φ.trans ψ).trans χ.symm, ?_⟩
  rw [SimpleGraph.Iso.symm]
  change χ.symm (ψ (φ _)) = _
  rw [h1, h2, ← h3]
  exact χ.symm_apply_apply _

/-- The number of ball types of radius `r`, if all trees with index at least `I` are large. -/
theorem ballCount_chains {s : ℕ → ℕ} (hrow : ∀ k i, RowSystem (s k) (h k) (F k i).f) {I r : ℕ}
    (hs : ∀ k, I ≤ k → 2 * r + 1 ≤ s k - 1) (hh : ∀ k, I ≤ k → 2 * r ≤ h k) :
    BallCountLE (chainClass F) r
      (((∏ k ∈ Finset.range I, M k) * (∑ k ∈ Finset.range I, 2 ^ (h k + 1) + (r + 2) ^ 2) : ℕ)) := by
  classical
  let K := (∀ k : Fin I, Fin (M k)) ×
    ((Σ k : Fin I, Fin (2 ^ (h k + 1))) ⊕ (Fin (r + 2) × Fin (r + 2)))
  have hK : Nat.card K =
      (∏ k ∈ Finset.range I, M k) * (∑ k ∈ Finset.range I, 2 ^ (h k + 1) + (r + 2) ^ 2) := by
    rw [Nat.card_eq_fintype_card]
    simp only [K, Fintype.card_prod, Fintype.card_sum, Fintype.card_pi, Fintype.card_sigma,
      Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range, Fin.sum_univ_eq_sum_range (fun k => 2 ^ (h k + 1)), sq]
  let pos : Vtx h → (Σ k : Fin I, Fin (2 ^ (h k + 1))) ⊕ (Fin (r + 2) × Fin (r + 2)) := fun u =>
    if hk : u.k < I then Sum.inl ⟨⟨u.k, hk⟩, ⟨u.heap, heap_lt u⟩⟩
    else if hd : u.depth ≤ r then Sum.inr (⟨min (u.k - I) (r + 1), by omega⟩, ⟨u.depth, by omega⟩)
    else Sum.inr (⟨min u.j r, by omega⟩, ⟨r + 1, by omega⟩)
  rw [← hK]
  refine ballCountLE_range _ r (fun p => (fun k : Fin I => p.1 k, pos p.2)) ?_
  rintro ⟨x, u⟩ ⟨y, v⟩ hxy
  have hxy1 : ∀ k < I, F k (x k) = F k (y k) := fun k hk =>
    congrArg (F k) (congrFun (congrArg Prod.fst hxy) ⟨k, hk⟩)
  have hxy2 : pos u = pos v := congrArg Prod.snd hxy
  change RootedBallIso (chainOf F x) u (chainOf F y) v r
  simp only [pos] at hxy2
  split_ifs at hxy2 with h1
  · simp only [Sum.inl.injEq, Sigma.mk.injEq] at hxy2
    have hk : u.k = v.k := congrArg Fin.val hxy2.1
    have h3 : ∀ {k l : Fin I} (a : Fin (2 ^ (h k + 1))) (b : Fin (2 ^ (h l + 1))), k = l →
        a ≍ b → (a : ℕ) = b := by
      rintro k _ a b rfl hab; rw [eq_of_heq hab]
    have huv : u = v := heap_inj hk (h3 _ _ hxy2.1 hxy2.2)
    subst huv
    exact iso_near hxy1 hh rfl rfl (fun h => by omega) fun _ => rfl
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at hxy2
    obtain ⟨h5, h6⟩ := hxy2
    by_cases h7 : I + r + 1 ≤ u.k
    · exact iso_far (I := I) h7 (by omega) (by omega) hh h6
    · have hk : u.k = v.k := by omega
      have h8 : h u.k = h v.k := by rw [hk]
      have h9 := u.hj
      have h10 := v.hj
      refine iso_near hxy1 hh hk ?_ (fun _ => by omega) fun h => absurd h h1
      unfold depth at h6; omega
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at hxy2; omega
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at hxy2; omega
  · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at hxy2
    refine iso_deep (hrow _ _) (hs _ (by omega)) ?_ (hrow _ _) (hs _ (by omega)) ?_ hxy2.1
    · have hdu : r < u.depth := by omega
      unfold depth at hdu; omega
    · have hdv : r < v.depth := by omega
      unfold depth at hdv; omega

/-! ### No hosts -/

variable {F}

theorem mem_ball_chain (x : ∀ k, Fin (M k)) (a : Vtx h) :
    a ∈ ball (chainOf F x) (path h 0) (a.k + a.depth) := by
  have h1 : ∀ k, path h k ∈ ball (chainOf F x) (path h 0) k := by
    intro k
    induction k with
    | zero => exact mem_ball_self _ _ _
    | succ k ih => exact mem_ball_succ_of_adj ih (Or.inl (Or.inl (up_path k).symm))
  have key : ∀ n (a : Vtx h), a.depth = n → a ∈ ball (chainOf F x) (path h 0) (a.k + n) := by
    intro n
    induction n with
    | zero =>
      intro a ha
      rw [eq_path (by unfold depth at ha; omega : h a.k < a.j)]
      exact h1 a.k
    | succ n ih =>
      intro a ha
      unfold depth at ha
      obtain ⟨h2, h3, -⟩ := up_of_le (by omega : a.j ≤ h a.k)
      have h4 := ih a.up (by unfold depth; rw [h2, h3]; omega)
      rw [h2] at h4
      exact mem_ball_succ_of_adj h4 (Or.inl (Or.inr rfl))
  exact key _ a rfl

theorem map_mem_ball {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (ψ : V → W)
    (hψ : ∀ a b, G.Adj a b → H.Adj (ψ a) (ψ b)) {v w : V} {r : ℕ} (hw : w ∈ ball G v r) :
    ψ w ∈ ball H (ψ v) r := by
  induction r generalizing w with
  | zero => rw [mem_ball_zero] at hw ⊢; rw [hw]
  | succ r ih =>
    rcases mem_ball_succ.1 hw with h | ⟨u, hu, h⟩
    · exact ball_mono r.le_succ (ih h)
    · exact mem_ball_succ_of_adj (ih hu) (hψ _ _ h)

/-- The parameters `x` for which some copy of the chain in `H` sends `p_0` to `v`. -/
def copiesAt (F : ∀ k, Fin (M k) → PerfMatching (h k)) (H : Gph) (v : H.V) :
    Set (∀ k, Fin (M k)) :=
  {x | ∃ ψ : Vtx h → H.V, ψ (path h 0) = v ∧ Function.Injective ψ ∧
    ∀ a b, (chainOf F x).Adj a b → H.graph.Adj (ψ a) (ψ b)}

theorem isClosed_copiesAt (H : Gph) (hH : FiniteMaxDeg H.graph) (v : H.V) :
    IsClosed (copiesAt F H v) := by
  let _ : TopologicalSpace H.V := ⊥
  have : DiscreteTopology H.V := ⟨rfl⟩
  obtain ⟨D, hD⟩ := hH
  let B : Set (Vtx h → H.V) := univ.pi fun a => ball H.graph v (a.k + a.depth)
  have hB : IsCompact B := isCompact_univ_pi fun a =>
    (finite_of_encard_le_coe (encard_ball_le hD v _)).isCompact
  let C : Set ((∀ k, Fin (M k)) × (Vtx h → H.V)) :=
    {y | y.2 (path h 0) = v} ∩ (⋂ a, ⋂ b, {y | y.2 a = y.2 b → a = b}) ∩
      ⋂ a, ⋂ b, {y | (chainOf F y.1).Adj a b → H.graph.Adj (y.2 a) (y.2 b)}
  have hC : IsClosed C := by
    have hev : ∀ a : Vtx h, Continuous fun y : (∀ k, Fin (M k)) × (Vtx h → H.V) => y.2 a :=
      fun a => (continuous_apply a).comp continuous_snd
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact (isClosed_discrete {w | w = v}).preimage (hev _)
    · exact isClosed_iInter fun a => isClosed_iInter fun b =>
        (isClosed_discrete {w : H.V × H.V | w.1 = w.2 → a = b}).preimage ((hev a).prodMk (hev b))
    · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hx : Continuous fun y : (∀ k, Fin (M k)) × (Vtx h → H.V) =>
          (y.1 a.k, y.2 a, y.2 b) :=
        ((continuous_apply a.k).comp continuous_fst).prodMk ((hev a).prodMk (hev b))
      exact (isClosed_discrete {w : Fin (M a.k) × H.V × H.V |
        (TreeAdj a b ∨ (a.k = b.k ∧ a.j = 0 ∧ b.j = 0 ∧ b.q = (F a.k w.1).f a.q)) →
          H.graph.Adj w.2.1 w.2.2}).preimage hx
  have hK : IsCompact (univ ×ˢ B ∩ C) := (isCompact_univ.prod hB).inter_right hC
  have himg : copiesAt F H v = Prod.fst '' (univ ×ˢ B ∩ C) := by
    ext x
    constructor
    · rintro ⟨ψ, h1, h2, h3⟩
      refine ⟨(x, ψ), ⟨⟨mem_univ _, fun a _ => ?_⟩, ⟨h1, ?_⟩, ?_⟩, rfl⟩
      · have := map_mem_ball ψ h3 (mem_ball_chain x a)
        rwa [h1] at this
      · simp only [mem_iInter]; exact fun a b hab => h2 hab
      · simp only [mem_iInter]; exact h3
    · rintro ⟨⟨x, ψ⟩, ⟨-, ⟨h1, h2⟩, h3⟩, rfl⟩
      simp only [mem_iInter] at h2 h3
      exact ⟨ψ, h1, fun a b hab => h2 a b hab, h3⟩
  rw [himg]
  exact (hK.image continuous_fst).isClosed

/-- Neighbour lists for a finite part of a graph of bounded degree. -/
theorem exists_lists {V : Type} {G : SimpleGraph V} {D N : ℕ} (hG : MaxDegLE G D)
    (Q : Set V) (e : V → Fin N) (he : InjOn e Q) :
    ∃ ν : Fin N → Fin D → Fin N, ∀ y ∈ Q, ∀ z, G.Adj y z → ∃ i, e z = ν (e y) i := by
  classical
  have h1 : ∀ y, ∃ f : Fin D → V, ∀ z, G.Adj y z → ∃ i, z = f i := by
    intro y
    have hfin : (G.neighborSet y).Finite := finite_of_encard_le_coe (hG y)
    have hcard : hfin.toFinset.card ≤ D := by
      have := hG y
      rw [hfin.encard_eq_coe_toFinset_card] at this
      exact_mod_cast this
    let eq := hfin.toFinset.equivFin
    refine ⟨fun i => if hi : (i : ℕ) < hfin.toFinset.card then eq.symm ⟨i, hi⟩ else y,
      fun z hz => ?_⟩
    have hz' : z ∈ hfin.toFinset := by simpa using hz
    refine ⟨⟨eq ⟨z, hz'⟩, (eq ⟨z, hz'⟩).2.trans_le hcard⟩, ?_⟩
    simp
  choose f hf using h1
  refine ⟨fun c i => if hc : ∃ y ∈ Q, e y = c then e (f hc.choose i) else c, fun y hy z hz => ?_⟩
  obtain ⟨i, hi⟩ := hf y z hz
  have hc : ∃ y' ∈ Q, e y' = e y := ⟨y, hy, rfl⟩
  refine ⟨i, ?_⟩
  have h2 : hc.choose = y := he hc.choose_spec.1 hy hc.choose_spec.2
  simp only [hc, dite_true]
  rw [h2, ← hi]

/-- Countably many graphs of finite maximum degree do not contain all chains. -/
theorem no_hosts (hM : ∀ k, M k = (k + 2) ^ (2 * h k)) (hh : ∀ k, k + 1 ≤ h k)
    (hF : ∀ k (ν : Fin (M k) → Fin (k + 1) → Fin (M k)), ¬ ∀ i, Fits ν (F k i))
    (H : ℕ → Gph) (hH : ∀ l, FiniteMaxDeg (H l).graph) :
    ∃ g ∈ chainClass F, ∀ l, ¬ g.graph.IsContained (H l).graph := by
  classical
  by_contra hcon
  push Not at hcon
  have hMpos : ∀ k, 0 < M k := fun k => by rw [hM]; positivity
  have : ∀ k, Nonempty (Fin (M k)) := fun k => ⟨⟨0, hMpos k⟩⟩
  have hcover : ⋃ y : Σ l, (H l).V, copiesAt F (H y.1) y.2 = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨l, ⟨ψ⟩⟩ := hcon _ ⟨x, rfl⟩
    exact mem_iUnion.2 ⟨⟨l, ψ (path h 0)⟩, ψ, rfl, ψ.injective, fun a b hab => ψ.toHom.map_adj hab⟩
  obtain ⟨⟨l, v⟩, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed
    (fun y : Σ l, (H l).V => isClosed_copiesAt (H y.1) (hH y.1) y.2) hcover
  obtain ⟨J, u, hu, hsub⟩ := isOpen_pi_iff.1 isOpen_interior x₀ hx₀
  obtain ⟨D, hD⟩ := hH l
  obtain ⟨k, hkJ, hkD⟩ : ∃ k, k ∉ J ∧ D ≤ k + 1 := by
    refine ⟨J.sup id + D + 1, fun hk => ?_, by omega⟩
    have := Finset.le_sup (f := id) hk
    simp only [id] at this
    omega
  have hD' : MaxDegLE (H l).graph (k + 1) := fun w => (hD w).trans (by exact_mod_cast hkD)
  have hψ : ∀ i : Fin (M k), Function.update x₀ k i ∈ copiesAt F (H l) v := by
    intro i
    refine interior_subset (hsub fun c hc => ?_)
    rw [Function.update_of_ne (fun h : c = k => hkJ (h ▸ hc))]
    exact (hu c hc).2
  -- the part of the host near `v`
  let Q := ball (H l).graph v (2 * h k)
  have hQ : Q.encard ≤ M k := by
    rw [hM]; exact encard_ball_le hD' v _
  have hQf : Q.Finite := finite_of_encard_le_coe hQ
  obtain ⟨e, he⟩ : ∃ e : (H l).V → Fin (M k), InjOn e Q := by
    obtain ⟨e, -, he⟩ := hQf.exists_injOn_of_encard_le (t := (univ : Set (Fin (M k)))) (by
      simpa using hQ)
    exact ⟨e, he⟩
  obtain ⟨ν, hν⟩ := exists_lists hD' Q e he
  refine hF k ν fun i => ?_
  obtain ⟨ψ, h1, h2, h3⟩ := hψ i
  have hmem : ∀ a : Vtx h, a.k = k → ψ a ∈ Q := by
    intro a ha
    have h4 := map_mem_ball ψ h3 (mem_ball_chain _ a)
    rw [h1] at h4
    refine ball_mono ?_ h4
    have := hh k
    unfold depth
    rw [ha]; omega
  let node : ℕ → ℕ → Vtx h := fun j q =>
    if hc : j ≤ h k ∧ q < 2 ^ (h k - j) then ⟨k, j, q, by omega, hc.2⟩ else path h k
  have hnode : ∀ j q (hj : j ≤ h k) (hq : q < 2 ^ (h k - j)), node j q = ⟨k, j, q, by omega, hq⟩ :=
    fun j q hj hq => by simp only [node, hj, hq, and_self, dite_true]
  have hnk : ∀ j q, (node j q).k = k := by
    intro j q; simp only [node]; split_ifs <;> rfl
  refine ⟨fun j q => e (ψ (node j q)), ?_, ?_, ?_⟩
  · intro q hq q' hq' hqq
    have h4 := h2 (he (hmem _ (hnk _ _)) (hmem _ (hnk _ _)) hqq)
    rw [hnode 0 q (by omega) hq, hnode 0 q' (by omega) hq'] at h4
    exact congrArg Vtx.q h4
  · intro j hj q hq
    refine hν _ (hmem _ (hnk _ _)) _ (h3 _ _ (Or.inl (Or.inr ?_)))
    rw [hnode j q hj.le hq, hnode (j + 1) (q / 2) hj (half_lt hj.le hq)]
    obtain ⟨h4, h5, h6⟩ := up_of_le (a := (⟨k, j, q, by omega, hq⟩ : Vtx h)) hj.le
    exact Vtx.ext h4.symm h5.symm h6.symm
  · intro q hq
    refine hν _ (hmem _ (hnk _ _)) _ (h3 _ _ (Or.inr ?_))
    rw [hnode 0 q (by omega) hq, hnode 0 _ (by omega) ((F k i).lt q hq)]
    exact ⟨rfl, rfl, rfl, by simp only [Function.update_self]⟩

end

end SmallClassUniversal
