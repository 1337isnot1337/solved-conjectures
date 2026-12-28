import Conjectures.BallTouchingBlowups.CutStep

/-!
# One round in one region

`exists_round` makes cuts until all regions have measure at most `K`. The bounds for the total number
of vertices in the cuts are proved by one induction over the cut tree, with the function `g` of
`Potential`. This replaces Lemma 8 of the written proof.
-/

namespace BallTouchingBlowups

open Real
open scoped Classical

variable {V : Type*}

/-- The sum of `f` over the front of round `j` inside the region. -/
noncomputable def Region.front (R : Region V) (f : V → ℝ) (j : ℕ) : ℝ :=
  ∑ v ∈ R.U with v ∈ R.Φ j, f v

/-- The number of vertices in the slab of round `j` inside the region. -/
noncomputable def Region.slab (R : Region V) (j : ℕ) : ℝ := ((R.U.filter fun v => v ∈ R.Λ j).card : ℝ)

/-- The bound for all copies number `k` in a cut tree with factor `c`. -/
noncomputable def Par.tot (P : Par V) (c : ℝ) (k : ℕ) (μ : ℝ) : ℝ :=
  4 * P.A * pf k * (c ^ P.ε * μ ^ (1 - P.ε))

/-- The bound for the vertices of a single cut in round `i` that lie on two copies. -/
noncomputable def Par.two (P : Par V) (i : ℕ) : ℝ :=
  20 * (P.s - i : ℕ) * (P.A ^ (1 / P.ε) * P.γ ^ (1 - 1 / P.ε))

/-- The result of round `i` in the region `R`: the new regions `L`, the union `S` of the cuts, and the
deleted vertices `X`. -/
structure RoundOut (P : Par V) (G : SimpleGraph V) (i : ℕ) (K : ℝ) (R : Region V) (c z : ℝ)
    (L : List (Region V)) (S X : Finset V) : Prop where
  good : ∀ Q ∈ L, Good G P.d P.m P.τ P.s i Q ∧ P.nu G i Q ≤ K
  sub : ∀ Q ∈ L, Q.U ⊆ R.U ∧ Disjoint S Q.U
  near : ∀ Q ∈ L, Q.F ⊆ R.F ∪ S ∧ Q.X ⊆ R.X ∪ X
  S_sub : S ⊆ R.U
  cover : ∀ v ∈ R.U, v ∈ S ∨ v ∈ X ∨ ∃ Q ∈ L, v ∈ Q.U
  disj : L.Pairwise fun Q Q' => Disjoint Q.U Q'.U
  S_card : (S.card : ℝ) ≤ P.tot c 0 R.U.card
  X_card : (X.card : ℝ) ≤ c * P.two i +
    ∑ j ∈ Finset.Icc i P.s, P.tot c (j - i) (highDeg P.d R.U (P.τ j))
  deg : ∀ j, i < j → j ≤ P.s → (L.map fun Q => Q.front (fun v => P.d v) j).sum ≤
    R.front (fun v => P.d v) j + P.tot c (j - i) (lowDeg P.ε P.d R.U (P.τ j))
  card : ∀ j, i < j → j ≤ P.s → (L.map fun Q => Q.front 1 j).sum ≤
    R.front 1 j + P.tot c (j - i) R.U.card
  slab : ∀ Q ∈ L, ∀ j, i < j → j ≤ P.s → Q.slab j ≤ R.slab j + z

lemma highDeg_eq (d : V → ℕ) (U : Finset V) (τ : ℕ) :
    highDeg d U τ = ∑ v ∈ U, if τ ≤ d v then (1 : ℝ) else 0 := by
  rw [highDeg, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]; simp

lemma lowDeg_eq (ε : ℝ) (d : V → ℕ) (U : Finset V) (τ : ℕ) :
    lowDeg ε d U τ = ∑ v ∈ U, if d v < τ then (d v : ℝ) ^ (1 / (1 - ε)) else 0 := by
  rw [lowDeg, Finset.sum_filter]

lemma card_eq_sum (U : Finset V) : (U.card : ℝ) = ∑ _v ∈ U, (1 : ℝ) := by simp

section child

variable {R : Region V} {i : ℕ} {Y : Finset V} {D : V → ℕ} {side : V → Bool}

lemma child_U_sub (b : Bool) : (R.child i Y D side b).U ⊆ R.U :=
  (Finset.filter_subset _ _).trans Finset.sdiff_subset

lemma child_disjoint :
    Disjoint (R.child i Y D side true).U (R.child i Y D side false).U := by
  refine Finset.disjoint_left.2 fun v hv hv' => ?_
  have h2 := (Finset.mem_filter.1 hv).2.2
  have h3 := (Finset.mem_filter.1 hv').2.2
  rw [h2] at h3; exact absurd h3 (by simp)

lemma sum_child_le {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ∑ v ∈ (R.child i Y D side true).U, f v + ∑ v ∈ (R.child i Y D side false).U, f v ≤
      ∑ v ∈ R.U, f v := by
  rw [← Finset.sum_union child_disjoint]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.union_subset (child_U_sub _) (child_U_sub _)) fun _ _ _ => hf _

lemma front_child_le {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (j : ℕ) :
    (R.child i Y D side true).front f j + (R.child i Y D side false).front f j ≤
      R.front f j + ∑ v ∈ layer R Y D (2 * (j - i)), f v := by
  unfold Region.front
  rw [← Finset.sum_union (Finset.disjoint_filter_filter child_disjoint)]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := (R.U.filter fun v => v ∈ R.Φ j) ∪ layer R Y D (2 * (j - i))) (fun v hv => ?_)
      fun _ _ _ => hf _) ?_
  · have : ∃ b, v ∈ (R.child i Y D side b).U ∧ v ∈ (R.child i Y D side b).Φ j := by
      rcases Finset.mem_union.1 hv with hv | hv
      · exact ⟨_, Finset.mem_filter.1 hv⟩
      · exact ⟨_, Finset.mem_filter.1 hv⟩
    obtain ⟨b, h1, h2⟩ := this
    rcases Finset.mem_union.1 h2 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨child_U_sub b h1, h2⟩)
    · obtain ⟨h3, -, h4⟩ := Finset.mem_filter.1 h2
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h3, h4⟩)
  · rw [← Finset.sum_union_inter]
    linarith [Finset.sum_nonneg fun v (_ : v ∈ (R.U.filter fun v => v ∈ R.Φ j) ∩
      layer R Y D (2 * (j - i))) => hf v]

lemma slab_child_le (b : Bool) (j : ℕ) :
    (R.child i Y D side b).slab j ≤ R.slab j + (layer R Y D (2 * (j - i) - 1)).card := by
  unfold Region.slab
  have : (R.child i Y D side b).U.filter (fun v => v ∈ (R.child i Y D side b).Λ j) ⊆
      (R.U.filter fun v => v ∈ R.Λ j) ∪ layer R Y D (2 * (j - i) - 1) := by
    intro v hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    rcases Finset.mem_union.1 h2 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨child_U_sub b h1, h2⟩)
    · obtain ⟨h3, -, h4⟩ := Finset.mem_filter.1 h2
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h3, h4⟩)
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)

end child

namespace Par.Valid

variable {P : Par V} {G : SimpleGraph V} (h : P.Valid G)
include h

lemma tot_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ P.tot c k μ := by
  have := pf_pos k
  have := h.A_pos
  unfold Par.tot; positivity

lemma two_nonneg (i : ℕ) : 0 ≤ P.two i := by
  have := h.A_pos
  have := h.γ_pos
  unfold Par.two; positivity

/-- A region of small measure is not cut. -/
lemma round_leaf {i : ℕ} {K c z : ℝ} {R : Region V} (hR : Good G P.d P.m P.τ P.s i R)
    (hK : P.nu G i R ≤ K) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    RoundOut P G i K R c z [R] ∅ ∅ where
  good := by simpa using ⟨hR, hK⟩
  sub := by simp
  near := by simp
  S_sub := by simp
  cover v hv := by simp [hv]
  disj := by simp
  S_card := by simpa using h.tot_nonneg hc 0 (Nat.cast_nonneg R.U.card)
  X_card := by
    rw [Finset.card_empty, Nat.cast_zero]
    exact add_nonneg (mul_nonneg hc (h.two_nonneg i))
      (Finset.sum_nonneg fun j _ => h.tot_nonneg hc _ (Nat.cast_nonneg _))
  deg j _ _ := by
    have := h.tot_nonneg hc (j - i) (μ := lowDeg P.ε P.d R.U (P.τ j))
      (Finset.sum_nonneg fun v _ => by positivity)
    simpa using this
  card j _ _ := by simpa using h.tot_nonneg hc (j - i) (Nat.cast_nonneg R.U.card)
  slab := by simpa using fun _ _ _ => hz

/-- The results for the two sides of a cut are combined. -/
lemma round_node {i : ℕ} {K c c₁ c₂ z z' : ℝ} {R : Region V} {Y : Finset V} {D : V → ℕ}
    {side : V → Bool} (his : i ≤ P.s) (hb : LayerBounds P i R Y D)
    (hY : (Y.card : ℝ) ≤ P.two i + ∑ j ∈ Finset.Icc i P.s, P.cost (j - i) (highDeg P.d R.U (P.τ j)))
    (hcount : 1 + c₁ + c₂ ≤ c)
    (hhol : ∀ μ μ₁ μ₂ : ℝ, 0 ≤ μ₁ → 0 ≤ μ₂ → μ₁ + μ₂ ≤ μ → μ ^ (1 - P.ε) +
      (c₁ ^ P.ε * μ₁ ^ (1 - P.ε) + c₂ ^ P.ε * μ₂ ^ (1 - P.ε)) ≤ c ^ P.ε * μ ^ (1 - P.ε))
    (hz : 20 * (P.s * P.γ) * R.U.card + z' ≤ z) {L₁ L₂ : List (Region V)} {S₁ S₂ X₁ X₂ : Finset V}
    (o₁ : RoundOut P G i K (R.child i Y D side true) c₁ z' L₁ S₁ X₁)
    (o₂ : RoundOut P G i K (R.child i Y D side false) c₂ z' L₂ S₂ X₂) :
    RoundOut P G i K R c z (L₁ ++ L₂) (layer R Y D 0 ∪ (S₁ ∪ S₂)) (Y ∪ (X₁ ∪ X₂)) := by
  have hA := h.A_pos
  have hU₁ := child_U_sub (R := R) (i := i) (Y := Y) (D := D) (side := side) true
  have hU₂ := child_U_sub (R := R) (i := i) (Y := Y) (D := D) (side := side) false
  have hd := child_disjoint (R := R) (i := i) (Y := Y) (D := D) (side := side)
  have hlay : ∀ b, Disjoint (layer R Y D 0) (R.child i Y D side b).U := by
    intro b
    refine Finset.disjoint_left.2 fun v hv hv' => ?_
    have h1 := (Finset.mem_filter.1 hv).2
    have h2 := (Finset.mem_filter.1 hv').2.1
    omega
  -- the bound for one weight
  have comb : ∀ (k : ℕ) (f : V → ℝ), (∀ v, 0 ≤ f v) → P.cost k (∑ v ∈ R.U, f v) +
      (P.tot c₁ k (∑ v ∈ (R.child i Y D side true).U, f v) +
        P.tot c₂ k (∑ v ∈ (R.child i Y D side false).U, f v)) ≤ P.tot c k (∑ v ∈ R.U, f v) := by
    intro k f hf
    have h1 := hhol _ _ _ (Finset.sum_nonneg fun v _ => hf v) (Finset.sum_nonneg fun v _ => hf v)
      (sum_child_le (R := R) (i := i) (Y := Y) (D := D) (side := side) hf)
    have := pf_pos k
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * P.A * pf k)
    unfold Par.cost Par.tot
    linarith
  have cu : ∀ A B C : Finset V, ((A ∪ (B ∪ C)).card : ℝ) ≤ A.card + (B.card + C.card) := by
    intro A B C
    exact_mod_cast (Finset.card_union_le A (B ∪ C)).trans
      (Nat.add_le_add_left (Finset.card_union_le B C) _)
  constructor
  · intro Q hQ
    rcases List.mem_append.1 hQ with hQ | hQ
    · exact o₁.good Q hQ
    · exact o₂.good Q hQ
  · intro Q hQ
    rcases List.mem_append.1 hQ with hQ | hQ
    · obtain ⟨h1, h2⟩ := o₁.sub Q hQ
      exact ⟨h1.trans hU₁, Finset.disjoint_union_left.2 ⟨(hlay _).mono_right h1,
        Finset.disjoint_union_left.2 ⟨h2, (hd.symm.mono_left o₂.S_sub).mono_right h1⟩⟩⟩
    · obtain ⟨h1, h2⟩ := o₂.sub Q hQ
      exact ⟨h1.trans hU₂, Finset.disjoint_union_left.2 ⟨(hlay _).mono_right h1,
        Finset.disjoint_union_left.2 ⟨(hd.mono_left o₁.S_sub).mono_right h1, h2⟩⟩⟩
  · intro Q hQ
    have hF : ∀ b, (R.child i Y D side b).F = R.F ∪ layer R Y D 0 := fun _ => rfl
    have hX : ∀ b, (R.child i Y D side b).X = R.X ∪ Y := fun _ => rfl
    rcases List.mem_append.1 hQ with hQ | hQ
    · obtain ⟨h1, h2⟩ := o₁.near Q hQ
      rw [hF] at h1; rw [hX] at h2
      refine ⟨h1.trans fun v hv => ?_, h2.trans fun v hv => ?_⟩ <;>
        simp only [Finset.mem_union] at hv ⊢ <;> tauto
    · obtain ⟨h1, h2⟩ := o₂.near Q hQ
      rw [hF] at h1; rw [hX] at h2
      refine ⟨h1.trans fun v hv => ?_, h2.trans fun v hv => ?_⟩ <;>
        simp only [Finset.mem_union] at hv ⊢ <;> tauto
  · exact Finset.union_subset ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      (Finset.union_subset (o₁.S_sub.trans hU₁) (o₂.S_sub.trans hU₂))
  · intro v hv
    simp only [Finset.mem_union, List.mem_append]
    by_cases hvY : v ∈ Y
    · exact .inr (.inl (.inl hvY))
    have hv' : v ∈ R.U \ Y := Finset.mem_sdiff.2 ⟨hv, hvY⟩
    rcases Nat.eq_zero_or_pos (D v) with h0 | h0
    · exact .inl (.inl (Finset.mem_filter.2 ⟨hv', h0⟩))
    · have hvc : v ∈ (R.child i Y D side (side v)).U := Finset.mem_filter.2 ⟨hv', h0, rfl⟩
      cases hs : side v with
      | true =>
        rw [hs] at hvc
        rcases o₁.cover v hvc with h1 | h1 | ⟨Q, hQ, h1⟩
        · tauto
        · tauto
        · exact .inr (.inr ⟨Q, .inl hQ, h1⟩)
      | false =>
        rw [hs] at hvc
        rcases o₂.cover v hvc with h1 | h1 | ⟨Q, hQ, h1⟩
        · tauto
        · tauto
        · exact .inr (.inr ⟨Q, .inr hQ, h1⟩)
  · refine List.pairwise_append.2 ⟨o₁.disj, o₂.disj, fun Q hQ Q' hQ' => ?_⟩
    exact (hd.mono_left (o₁.sub Q hQ).1).mono_right (o₂.sub Q' hQ').1
  · have h1 := hb.card i le_rfl his
    rw [Nat.sub_self, mul_zero] at h1
    have h2 := comb 0 (fun _ => 1) (fun _ => zero_le_one)
    simp only [← card_eq_sum] at h2
    linarith [o₁.S_card, o₂.S_card, cu (layer R Y D 0) S₁ S₂]
  · have h1 : ∑ j ∈ Finset.Icc i P.s, P.cost (j - i) (highDeg P.d R.U (P.τ j)) +
        (∑ j ∈ Finset.Icc i P.s, P.tot c₁ (j - i) (highDeg P.d (R.child i Y D side true).U (P.τ j)) +
        ∑ j ∈ Finset.Icc i P.s, P.tot c₂ (j - i) (highDeg P.d (R.child i Y D side false).U (P.τ j)))
        ≤ ∑ j ∈ Finset.Icc i P.s, P.tot c (j - i) (highDeg P.d R.U (P.τ j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [highDeg_eq]
      exact comb (j - i) _ fun v => by split_ifs <;> norm_num
    have h2 := mul_le_mul_of_nonneg_right hcount (h.two_nonneg i)
    linarith [o₁.X_card, o₂.X_card, cu Y X₁ X₂]
  · intro j hij hjs
    rw [List.map_append, List.sum_append]
    have h1 := hb.deg j hij.le hjs
    have h2 := front_child_le (R := R) (i := i) (Y := Y) (D := D) (side := side)
      (f := fun v => P.d v) (fun v => Nat.cast_nonneg _) j
    have h3 := comb (j - i) (fun v => if P.d v < P.τ j then (P.d v : ℝ) ^ (1 / (1 - P.ε)) else 0)
      (fun v => by split_ifs <;> positivity)
    simp only [← lowDeg_eq] at h3
    linarith [o₁.deg j hij hjs, o₂.deg j hij hjs]
  · intro j hij hjs
    rw [List.map_append, List.sum_append]
    have h1 := hb.card j hij.le hjs
    have h2 := front_child_le (R := R) (i := i) (Y := Y) (D := D) (side := side)
      (f := 1) (fun v => zero_le_one) j
    have h3 := comb (j - i) (fun _ => 1) (fun _ => zero_le_one)
    simp only [← card_eq_sum] at h3
    simp only [Pi.one_apply, ← card_eq_sum] at h2
    linarith [o₁.card j hij hjs, o₂.card j hij hjs]
  · intro Q hQ j hij hjs
    have h1 := hb.slab j hij hjs
    rcases List.mem_append.1 hQ with hQ | hQ
    · linarith [o₁.slab Q hQ j hij hjs,
        slab_child_le (R := R) (i := i) (Y := Y) (D := D) (side := side) true j]
    · linarith [o₂.slab Q hQ j hij hjs,
        slab_child_le (R := R) (i := i) (Y := Y) (D := D) (side := side) false j]

/-- One round in one region. -/
theorem exists_round {K : ℝ} {g ψ : ℝ → ℝ} (hK : 15 * P.A₀ ≤ K)
    (hK2 : ∀ x, K < x → 1000 * P.A * x ^ (1 - P.ε) ≤ P.σ / 2 * x)
    (hg : Potential P.ε P.σ (1000 * P.A) K g) (hψ : ∀ x, 0 ≤ ψ x)
    (hψ2 : ∀ x y, K < x → y ≤ (1 - P.σ / 2) * x → 1 + ψ y ≤ ψ x)
    (hcard : ∀ S : Finset V, (S.card : ℝ) ≤ P.n) {i : ℕ} (hi : 1 ≤ i) (his : i ≤ P.s)
    {R : Region V} (hR : Good G P.d P.m P.τ P.s i R) :
    ∃ L S X, RoundOut P G i K R (2 * P.nu G i R) (ψ (P.nu G i R) * (20 * (P.s * P.γ) * P.n))
      L S X := by
  have hγ := h.γ_pos
  have hn := h.n_pos
  have hZ : 0 ≤ 20 * (P.s * P.γ) * P.n := by positivity
  rcases le_or_gt (P.nu G i R) K with hx | hx
  · exact ⟨_, _, _, h.round_leaf hR hx (mul_nonneg zero_le_two (h.nu_nonneg i R))
      (mul_nonneg (hψ _) hZ)⟩
  have main : ∀ (N : ℕ) (R : Region V), R.U.card = N → Good G P.d P.m P.τ P.s i R →
      ∃ L S X, RoundOut P G i K R (g (P.nu G i R)) (ψ (P.nu G i R) * (20 * (P.s * P.γ) * P.n))
        L S X := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro R hN hR
    rcases le_or_gt (P.nu G i R) K with hx | hx
    · exact ⟨_, _, _, h.round_leaf hR hx (hg.nonneg _) (mul_nonneg (hψ _) hZ)⟩
    obtain ⟨Y, D, side, hYU, hb, hgood, hν, hsum, hY⟩ :=
      h.exists_cut_step hi his hR (hK.trans_lt hx)
    have hν2 : ∀ b, P.nu G i (R.child i Y D side b) ≤ (1 - P.σ / 2) * P.nu G i R := fun b => by
      linarith [hν b, hK2 _ hx]
    have hlt : ∀ b, (R.child i Y D side b).U.card < N := by
      intro b
      rw [← hN]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨child_U_sub b, fun he => ?_⟩)
      -- a side with all vertices would have at least the measure of the region
      have h1 : P.nu G i R ≤ P.nu G i (R.child i Y D side b) := by
        unfold Par.nu
        rw [he]
        refine Finset.sum_le_sum fun v _ => ?_
        have hm := h.m_pos
        unfold Par.wt
        refine add_le_add (add_le_add le_rfl ?_) (Finset.sum_le_sum fun j _ => ?_)
        · refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card
            (Finset.filter_subset_filter _ ?_))) hm.le
          exact Finset.subset_union_left
        · have h3 : v ∈ R.Φ j → v ∈ (R.child i Y D side b).Φ j :=
            fun hv => Finset.mem_union_left _ hv
          have h4 : 0 ≤ P.lam i j * (P.d v / P.m) + 4 * (1 / 4) ^ (j - i) / P.m := by
            have := h.lam_pos i j; positivity
          split_ifs with c1 c2 c2 <;> first | exact le_rfl | exact h4 | exact absurd (h3 c1) c2
      have h2 : 0 < P.nu G i R := by linarith [h.A₀_pos]
      nlinarith [hν2 b, h.σ_pos]
    obtain ⟨L₁, S₁, X₁, o₁⟩ := ih _ (hlt true) _ rfl (hgood true)
    obtain ⟨L₂, S₂, X₂, o₂⟩ := ih _ (hlt false) _ rfl (hgood false)
    have weak : ∀ {b L S X}, RoundOut P G i K (R.child i Y D side b)
        (g (P.nu G i (R.child i Y D side b)))
        (ψ (P.nu G i (R.child i Y D side b)) * (20 * (P.s * P.γ) * P.n)) L S X →
        RoundOut P G i K (R.child i Y D side b) (g (P.nu G i (R.child i Y D side b)))
        ((ψ (P.nu G i R) - 1) * (20 * (P.s * P.γ) * P.n)) L S X := by
      intro b L S X o
      refine { o with slab := fun Q hQ j hij hjs => (o.slab Q hQ j hij hjs).trans ?_ }
      have := mul_le_mul_of_nonneg_right (by linarith [hψ2 _ _ hx (hν2 b)] :
        ψ (P.nu G i (R.child i Y D side b)) ≤ ψ (P.nu G i R) - 1) hZ
      linarith
    refine ⟨_, _, _, h.round_node his hb hY
      (hg.count _ _ _ hx (hν2 true) (hν2 false) hsum) (fun μ μ₁ μ₂ h1 h2 h3 =>
        hg.holder h.ε_pos h.ε_lt hx (hν2 true) (hν2 false) hsum h1 h2 h3) ?_ (weak o₁) (weak o₂)⟩
    have := mul_le_mul_of_nonneg_left (hcard R.U) (by positivity : 0 ≤ 20 * (P.s * P.γ))
    linarith
  obtain ⟨L, S, X, o⟩ := main _ R rfl hR
  have hg2 := hg.le_two_mul _ hx
  have hg0 := hg.nonneg (P.nu G i R)
  have ht : ∀ k {μ : ℝ}, 0 ≤ μ → P.tot (g (P.nu G i R)) k μ ≤ P.tot (2 * P.nu G i R) k μ := by
    intro k μ hμ
    have := pf_pos k
    have := h.A_pos
    have := rpow_le_rpow hg0 hg2 h.ε_pos.le
    unfold Par.tot
    gcongr
  refine ⟨L, S, X, { o with S_card := ?_, X_card := ?_, deg := ?_, card := ?_ }⟩
  · exact o.S_card.trans (ht 0 (Nat.cast_nonneg _))
  · exact o.X_card.trans (add_le_add (mul_le_mul_of_nonneg_right hg2 (h.two_nonneg i))
      (Finset.sum_le_sum fun j _ => ht _ (Nat.cast_nonneg _)))
  · exact fun j hij hjs => (o.deg j hij hjs).trans (add_le_add le_rfl (ht _
      (Finset.sum_nonneg fun v _ => by positivity)))
  · exact fun j hij hjs => (o.card j hij hjs).trans (add_le_add le_rfl (ht _ (Nat.cast_nonneg _)))

end Par.Valid

end BallTouchingBlowups
