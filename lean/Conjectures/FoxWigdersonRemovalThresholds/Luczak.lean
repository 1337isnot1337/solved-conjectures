import Conjectures.FoxWigdersonRemovalThresholds.Cluster

/-!
# Triangle-free graphs of large minimum degree

Łuczak's theorem: for every `β > 0` there is `M` such that every triangle-free graph on `n` vertices
with minimum degree at least `(1/3 + β) n` is homomorphic to a triangle-free graph with at most `M`
vertices. In the proof a vertex is mapped to the set of the clusters of a regular partition in which
it has many neighbours.
-/

namespace FoxWigdersonRemovalThresholds.Luczak

open Finset SimpleGraph

local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

variable {V κ : Type} [Fintype V] [Fintype κ] {G : SimpleGraph V} {Q : κ → Finset V}
  {R : SimpleGraph κ} {ε d η β : ℝ}

open Classical in
/-- The neighbours of `v` in the cluster `Q i`. -/
noncomputable def nbr (G : SimpleGraph V) (Q : κ → Finset V) (v : V) (i : κ) : Finset V :=
  (Q i).filter fun w => G.Adj v w

omit [Fintype V] [Fintype κ] in
theorem mem_nbr {v w : V} {i : κ} : w ∈ nbr G Q v i ↔ w ∈ Q i ∧ G.Adj v w := by simp [nbr]

omit [Fintype V] [Fintype κ] in
theorem nbr_subset (v : V) (i : κ) : nbr G Q v i ⊆ Q i := fun _ h => (mem_nbr.1 h).1

open Classical in
/-- The clusters in which `v` has many neighbours. -/
noncomputable def rich (G : SimpleGraph V) (Q : κ → Finset V) (ε : ℝ) (v : V) : Finset κ :=
  univ.filter fun i => ε * ‖Q i‖ < ‖nbr G Q v i‖

omit [Fintype V] in
theorem mem_rich {v : V} {i : κ} : i ∈ rich G Q ε v ↔ ε * ‖Q i‖ < ‖nbr G Q v i‖ := by simp [rich]

omit [Fintype V] in
theorem not_adj_of_rich (hG : G.CliqueFree 3) (hε : 0 < ε) (hd : 0 < d)
    (hR : ∀ i j, R.Adj i j → LowerReg G ε d (Q i) (Q j)) {v : V} {i j : κ}
    (hi : i ∈ rich G Q ε v) (hj : j ∈ rich G Q ε v) : ¬ R.Adj i j := by
  classical
  intro hij
  rw [mem_rich] at hi hj
  have h1 := hR i j hij (nbr G Q v j) (filter_subset _ _) hj.le
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ nbr G Q v i,
      d * ‖nbr G Q v j‖ ≤ ‖(nbr G Q v j).filter fun b => G.Adj a b‖ := by
    by_contra! h
    refine absurd (h1.trans_lt hi) (not_lt.2 (Nat.cast_le.2 (card_le_card fun a ha => ?_)))
    refine mem_filter.2 ⟨(mem_filter.1 ha).1, ?_⟩
    convert h a ha
  have h2 : (0 : ℝ) < ‖(nbr G Q v j).filter fun b => G.Adj a b‖ :=
    lt_of_lt_of_le (mul_pos hd (lt_of_le_of_lt (by positivity) hj)) ha'
  obtain ⟨b, hb⟩ := card_pos.1 (Nat.cast_pos.1 h2)
  rw [mem_filter] at hb
  have hva := (mem_filter.1 ha).2
  have hvb := (mem_filter.1 hb.1).2
  exact hG {v, a, b} (is3Clique_triple_iff.2 ⟨hva, hvb, hb.2⟩)

theorem sum_card_le (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) :
    ∑ i, ‖Q i‖ ≤ Fintype.card V := by
  classical
  rw [← Nat.cast_sum, ← card_biUnion fun i _ j _ h => hQ i j h]
  exact Nat.cast_le.2 (card_le_univ _)

theorem sum_rich_ge [DecidableRel G.Adj] (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (hε : 0 < ε)
    (hη : (1 - η) * Fintype.card V ≤ ∑ j, ‖Q j‖) {v : V}
    (hv : (1 / 3 + β) * Fintype.card V ≤ G.degree v) :
    (1 / 3 + β - ε - η) * Fintype.card V ≤ ∑ i ∈ rich G Q ε v, ‖nbr G Q v i‖ := by
  classical
  have h1 : G.neighborFinset v ⊆ (univ.biUnion fun i => nbr G Q v i) ∪ (univ.biUnion Q)ᶜ := by
    intro w hw
    rw [mem_union, mem_compl]
    by_cases h : w ∈ univ.biUnion Q
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
      exact .inl (mem_biUnion.2 ⟨i, mem_univ _, mem_nbr.2 ⟨hi, by simpa using hw⟩⟩)
    · exact .inr h
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_biUnion_le _))
  rw [card_neighborFinset_eq_degree, card_compl, card_biUnion fun i _ j _ h => hQ i j h] at h2
  have h3 : ∑ i, (Q i).card ≤ Fintype.card V := by exact_mod_cast sum_card_le hQ
  have h4 : (G.degree v : ℝ) ≤ ∑ i, ‖nbr G Q v i‖ + (Fintype.card V - ∑ i, ‖Q i‖) := by
    have := Nat.cast_le (α := ℝ).2 h2
    rwa [Nat.cast_add, Nat.cast_sub h3, Nat.cast_sum, Nat.cast_sum] at this
  have h5 : ∑ i, ‖nbr G Q v i‖ ≤ ∑ i ∈ rich G Q ε v, ‖nbr G Q v i‖ + ε * ∑ i, ‖Q i‖ := by
    rw [← sum_add_sum_compl (rich G Q ε v), mul_sum]
    gcongr
    refine (sum_le_sum fun i hi => ?_).trans
      (sum_le_univ_sum_of_nonneg fun i => by positivity)
    rw [mem_compl, mem_rich, not_lt] at hi
    exact hi
  have h6 := mul_le_mul_of_nonneg_left (sum_card_le hQ) hε.le
  linarith

theorem disjoint_rich [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hV : 0 < Fintype.card V)
    (hQ : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (hε : 0 < ε) (hd : 0 < d)
    (hR : ∀ i j, R.Adj i j → LowerReg G ε d (Q i) (Q j))
    (hη : (1 - η) * Fintype.card V ≤ ∑ j, ‖Q j‖)
    (hRd : ∀ i, ∃ N : Finset κ, (∀ j ∈ N, R.Adj i j) ∧
      (1 / 3 + β - η) * Fintype.card V ≤ ∑ j ∈ N, ‖Q j‖)
    (hv : ∀ v, (1 / 3 + β) * Fintype.card V ≤ G.degree v) (hβ : 3 * η + 2 * ε < 3 * β) {v w : V}
    (hvw : G.Adj v w) : Disjoint (rich G Q ε v) (rich G Q ε w) := by
  classical
  refine disjoint_left.2 fun i hi hi' => ?_
  obtain ⟨N, hN, hN'⟩ := hRd i
  have h1 : ∑ j ∈ rich G Q ε v, ‖nbr G Q v j‖ ≤ ∑ j ∈ Nᶜ, ‖nbr G Q v j‖ :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => mem_compl.2 fun h =>
      not_adj_of_rich hG hε hd hR hi hj (hN j h)) fun _ _ _ => Nat.cast_nonneg _
  have h2 : ∑ j ∈ rich G Q ε w, ‖nbr G Q w j‖ ≤ ∑ j ∈ Nᶜ, ‖nbr G Q w j‖ :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => mem_compl.2 fun h =>
      not_adj_of_rich hG hε hd hR hi' hj (hN j h)) fun _ _ _ => Nat.cast_nonneg _
  have h3 : ∑ j ∈ Nᶜ, ‖nbr G Q v j‖ + ∑ j ∈ Nᶜ, ‖nbr G Q w j‖ ≤ ∑ j ∈ Nᶜ, ‖Q j‖ := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← Nat.cast_add, ← card_union_of_disjoint]
    · exact Nat.cast_le.2 (card_le_card (union_subset (nbr_subset _ _) (nbr_subset _ _)))
    · refine disjoint_left.2 fun x hx hx' => ?_
      exact hG {v, w, x} (is3Clique_triple_iff.2 ⟨hvw, (mem_nbr.1 hx).2, (mem_nbr.1 hx').2⟩)
  have h4 := sum_card_le hQ
  rw [← sum_add_sum_compl N] at h4
  have h5 := sum_rich_ge hQ hε hη (hv v)
  have h6 := sum_rich_ge hQ hε hη (hv w)
  have h7 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  nlinarith

/-- **Theorem C** (Łuczak). -/
theorem exists_target {β : ℝ} (hβ : 0 < β) : ∃ M : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.CliqueFree 3 → (1 / 3 + β) * Fintype.card V ≤ G.minDegree →
      ∃ (T : Type) (_ : Fintype T) (F : SimpleGraph T), Fintype.card T ≤ M ∧ F.CliqueFree 3 ∧
        Nonempty (G →g F) := by
  classical
  obtain ⟨M, n₀, hM, h⟩ := exists_clusters (η := β / 4) (d := β / 32) (ε := β / 4)
    (by positivity) (by positivity) (by positivity) (by linarith)
  refine ⟨max n₀ (2 ^ M), fun V _ G _ hG hd => ?_⟩
  rcases lt_or_ge (Fintype.card V) n₀ with hn | hn
  · exact ⟨V, inferInstance, G, hn.le.trans (le_max_left _ _), hG, ⟨Hom.id⟩⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · exact ⟨V, inferInstance, G, by omega, hG, ⟨Hom.id⟩⟩
  have hV' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hdeg : ∀ v, (1 / 3 + β) * Fintype.card V ≤ G.degree v := fun v =>
    hd.trans (Nat.cast_le.2 (G.minDegree_le_degree v))
  obtain ⟨κ, _, Q, R, hκ, hQ, -, hR, hRd, hη⟩ := h V G (1 / 3 + β) hn hV fun v => by
    convert hdeg v
  have hdis : ∀ {v w}, G.Adj v w → Disjoint (rich G Q (β / 4) v) (rich G Q (β / 4) w) :=
    fun {v w} hvw => disjoint_rich (β := β) hG hV hQ (by positivity) (by positivity) hR hη
      (fun i => ⟨_, fun j hj => (mem_filter.1 hj).2, hRd i⟩) hdeg (by linarith) hvw
  have hbig : ∀ v, (Fintype.card V : ℝ) < 3 * ∑ i ∈ rich G Q (β / 4) v, ‖Q i‖ := fun v => by
    have h1 := sum_rich_ge hQ (ε := β / 4) (by positivity) hη (hdeg v)
    have h2 : ∑ i ∈ rich G Q (β / 4) v, ‖nbr G Q v i‖ ≤ ∑ i ∈ rich G Q (β / 4) v, ‖Q i‖ :=
      sum_le_sum fun i _ => Nat.cast_le.2 (card_le_card (nbr_subset _ _))
    nlinarith
  let F : SimpleGraph (Finset κ) :=
    { Adj := fun S S' => ∃ v w, G.Adj v w ∧ rich G Q (β / 4) v = S ∧ rich G Q (β / 4) w = S'
      symm := ⟨fun _ _ ⟨v, w, h, h1, h2⟩ => ⟨w, v, h.symm, h2, h1⟩⟩
      loopless := ⟨fun S ⟨v, w, h, h1, h2⟩ => by
        have h3 := hdis h
        rw [h1, h2, disjoint_self_iff_empty] at h3
        have h4 := hbig v
        rw [h1, h3, sum_empty] at h4
        linarith⟩ }
  have hF : ∀ {S S'}, F.Adj S S' → Disjoint S S' ∧ (Fintype.card V : ℝ) < 3 * ∑ i ∈ S, ‖Q i‖ := by
    rintro _ _ ⟨v, w, h, rfl, rfl⟩
    exact ⟨hdis h, hbig v⟩
  refine ⟨Finset κ, inferInstance, F, ?_, ?_, ⟨⟨rich G Q (β / 4), fun {v w} hvw =>
    ⟨v, w, hvw, rfl, rfl⟩⟩⟩⟩
  · rw [Fintype.card_finset]
    exact (Nat.pow_le_pow_right two_pos hκ).trans (le_max_right _ _)
  · intro s hs
    obtain ⟨A, B, C, h1, h2, h3, -⟩ := is3Clique_iff.1 hs
    obtain ⟨d1, m1⟩ := hF h1
    obtain ⟨d2, -⟩ := hF h2
    obtain ⟨d3, m2⟩ := hF h3
    obtain ⟨-, m3⟩ := hF h3.symm
    have h4 : ∑ i ∈ A ∪ B ∪ C, ‖Q i‖ ≤ Fintype.card V :=
      (sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _).trans (sum_card_le hQ)
    rw [sum_union (disjoint_union_left.2 ⟨d2, d3⟩), sum_union d1] at h4
    linarith

end FoxWigdersonRemovalThresholds.Luczak
