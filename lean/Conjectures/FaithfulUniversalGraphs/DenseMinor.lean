import Conjectures.FaithfulUniversalGraphs.Basic

/-!
# A small dense minor

`exists_dense_minor`: a graph with `n ≥ 1` vertices and at least `2 d n` ordered pairs of adjacent vertices has a
minor with at most `2 d` vertices and minimum degree at least `d`.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass ApexForestBlowups

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

lemma arcs_deleteEdge {x y : V} (h : G.Adj x y) : arcs G = arcs (G.deleteEdges {s(x, y)}) + 2 := by
  rw [arcs_eq, arcs_eq, edgeSet_deleteEdges]
  have h1 := Set.ncard_sdiff_singleton_add_one (s := G.edgeSet) (a := s(x, y)) h (Set.toFinite _)
  omega

/-- A subgraph with only as many edges as are needed. -/
lemma exists_le_arcs {k : ℕ} (h : 2 * k ≤ arcs G) : ∃ H ≤ G, arcs H = 2 * k := by
  obtain ⟨j, hj⟩ : ∃ j, arcs G = 2 * k + 2 * j := ⟨G.edgeSet.ncard - k, by rw [arcs_eq] at h ⊢; omega⟩
  clear h
  induction j generalizing G with
  | zero => exact ⟨G, le_rfl, by simpa using hj⟩
  | succ j ih =>
    obtain ⟨x, y, hxy⟩ : ∃ x y, G.Adj x y := by
      by_contra! h0
      have h1 : arcs G = 0 := by
        unfold arcs
        rw [card_eq_zero]
        exact filter_eq_empty_iff.2 fun p _ => h0 _ _
      omega
    have h1 := arcs_deleteEdge hxy
    obtain ⟨H, hH, h2⟩ := ih (G := G.deleteEdges {s(x, y)}) (by omega)
    exact ⟨H, hH.trans (deleteEdges_le _), h2⟩

lemma isMinor_of_isContained {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'} (h : H ⊑ H') :
    IsMinor H H' := by
  obtain ⟨f⟩ := h
  refine ⟨fun x => {f x}, fun x => conn_singleton _, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · exact Set.disjoint_singleton.2 fun h => hxy (f.injective h)
  · exact ⟨_, rfl, _, rfl, f.toHom.map_adj hxy⟩

/-- Deleting a vertex without neighbours keeps all edges. -/
lemma arcs_le_induce {v : V} (hv : ∀ x, ¬ G.Adj v x) : arcs G ≤ arcs (G.induce {x | x ≠ v}) := by
  unfold arcs
  rw [← card_map (Function.Embedding.prodMap (Function.Embedding.subtype (· ∈ {x | x ≠ v}))
    (Function.Embedding.subtype (· ∈ {x | x ≠ v})))]
  refine card_le_card fun p hp => ?_
  have hp := (mem_filter.1 hp).2
  exact mem_map.2 ⟨(⟨p.1, fun h => hv p.2 (h ▸ hp)⟩, ⟨p.2, fun h => hv p.1 (h ▸ hp.symm)⟩),
    mem_filter.2 ⟨mem_univ _, hp⟩, rfl⟩

/-- **A small dense minor.** -/
theorem exists_dense_minor {d : ℕ} (hd : 0 < d) : ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n → 0 < n → 2 * (d * n) ≤ arcs G →
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), IsMinor H G ∧ 0 < Fintype.card W ∧
      Fintype.card W ≤ 2 * d ∧ ∀ x, d ≤ (univ.filter (H.Adj x)).card := by
  intro n
  induction n with
  | zero => exact fun _ _ h => absurd h (lt_irrefl 0)
  | succ n ih =>
    intro V _ G' hV _ hG'
    obtain ⟨G, hGG, hG⟩ := exists_le_arcs hG'
    suffices h : ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W), IsMinor H G ∧ 0 < Fintype.card W ∧
        Fintype.card W ≤ 2 * d ∧ ∀ x, d ≤ (univ.filter (H.Adj x)).card by
      obtain ⟨W, i, H, h1, h2⟩ := h
      exact ⟨W, i, H, isMinor_trans h1 (isMinor_of_isContained (IsContained.of_le hGG)), h2⟩
    by_cases hc : ∃ u v, G.Adj u v ∧ (univ.filter fun x => G.Adj u x ∧ G.Adj v x).card < d
    · obtain ⟨u, v, huv, hc⟩ := hc
      have h1 := arcs_le_contract huv
      have h2 : Fintype.card {x : V // x ≠ v} = n := by
        rw [Fintype.card_subtype_compl, hV, Fintype.card_subtype_eq]; rfl
      have h3 : 0 < n := h2 ▸ Fintype.card_pos_iff.2 ⟨⟨u, huv.ne⟩⟩
      obtain ⟨W, i, H, h4, h5⟩ := ih (contract G u v) h2 h3 (by rw [mul_add] at hG; omega)
      exact ⟨W, i, H, isMinor_trans h4 (isMinor_contract huv), h5⟩
    push Not at hc
    obtain ⟨v, hv⟩ : ∃ v, (univ.filter (G.Adj v)).card ≤ 2 * d := by
      by_contra! h0
      have h1 : Fintype.card V * (2 * d + 1) ≤ arcs G := by
        rw [arcs_eq_sum, ← card_univ, ← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun v _ => h0 v
      rw [hG, hV] at h1
      have : 2 * (d * (n + 1)) = (n + 1) * (2 * d) := by ring
      rw [this, mul_add] at h1
      omega
    by_cases h0 : ∀ x, ¬ G.Adj v x
    · have h1 := arcs_le_induce h0
      have h2 : Fintype.card {x | x ≠ v} = n := by
        change Fintype.card {x : V // x ≠ v} = n
        rw [Fintype.card_subtype_compl, hV, Fintype.card_subtype_eq]; rfl
      have h3 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h
          have : IsEmpty ({x | x ≠ v} : Set V) := Fintype.card_eq_zero_iff.1 h2
          have h4 : arcs (G.induce {x | x ≠ v}) = 0 := by
            unfold arcs
            rw [univ_eq_empty, filter_empty, card_empty]
          omega
        · exact h
      obtain ⟨W, i, H, h4, h5⟩ := ih (G.induce {x | x ≠ v}) h2 h3 (by rw [mul_add] at hG; omega)
      exact ⟨W, i, H, isMinor_trans h4 (isMinor_of_isContained ⟨(Embedding.induce _).toCopy⟩), h5⟩
    push Not at h0
    obtain ⟨x, hvx⟩ := h0
    refine ⟨{x | G.Adj v x}, inferInstance, G.induce {x | G.Adj v x},
      isMinor_of_isContained ⟨(Embedding.induce _).toCopy⟩, Fintype.card_pos_iff.2 ⟨⟨x, hvx⟩⟩, ?_, fun y => ?_⟩
    · refine le_trans (le_of_eq ?_) hv
      exact Fintype.card_subtype _
    · refine (hc v y y.2).trans ?_
      rw [← card_map (Function.Embedding.subtype (· ∈ {x | G.Adj v x}))]
      refine card_le_card fun z hz => ?_
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
      exact mem_map.2 ⟨⟨z, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩

end FaithfulUniversalGraphs
