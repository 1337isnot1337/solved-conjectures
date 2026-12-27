import StarVertexDegree
import StarVertexMaximum

/-!
# Peeling an isolated complete component

For the binomial vertex cap, a total deficit smaller than the number of
vertices forces a vertex at equality. Its complete component can be split
off without losing any crossing edge.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A]
    {V : Finset A} {H : Finset (Finset A)} {j r t : ℕ}

private theorem cliques_in_ground (high : j+1 ≤ r) (inside : ∀ T ∈ H, T ⊆ V) :
    ∀ F ∈ cliques H j r, F ⊆ V := by
  intro F hf x hx
  have size := cliques_uniform H j r F hf
  obtain ⟨Q, xq, qf, hq⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (show ({x} : Finset A).card ≤ j+1 by simp) (high.trans_eq size.symm)
  exact inside Q ((mem_filter.mp hf).2 (mem_powersetCard.mpr ⟨qf, hq⟩))
    (singleton_subset_iff.mp xq)

/-- A deficit of less than one per vertex forces an isolated complete
block of size `t+1`, even without the short-support hypothesis. -/
theorem vertex_forced_block (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ t.choose j)
    (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1) (inside : ∀ T ∈ H, T ⊆ V)
    (many : V.card * t.choose (r-1) < (cliques H j r).card * r + V.card) :
    ∃ X ⊆ V, X.card = t+1 ∧ X.powersetCard (j+1) ⊆ H ∧
      (∀ T ∈ H, ¬Disjoint T X → T ⊆ X) ∧
      ∀ F ∈ cliques H j r, ¬Disjoint F X → F ⊆ X := by
  have onV := cliques_in_ground high.le inside
  have sat : ∃ x : A, linkDegree (cliques H j r) {x} = t.choose (r-1) := by
    by_contra! none
    have smaller (P : Finset A) (hp : P ∈ V.powersetCard 1) :
        linkDegree (cliques H j r) P + 1 ≤ t.choose (r-1) := by
      obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hp).2
      exact lt_of_le_of_ne (clique_vertex_degree degree low high fit Subset.rfl x) (none x)
    have h := sum_le_card_nsmul (V.powersetCard 1)
      (fun P => linkDegree (cliques H j r) P + 1) _ smaller
    rw [sum_add_distrib, sum_linkDegree_on (cliques_uniform H j r) 1 V onV] at h
    exact many.not_ge (by simpa using h)
  obtain ⟨x, hx⟩ := sat
  obtain ⟨X, xv, size, _, full, _, sealedH, sealedE⟩ :=
    clique_vertex_block degree low high fit Subset.rfl onV hx
  exact ⟨X, xv, size, full, sealedH, sealedE⟩

/-- Removing the forced block bounds the old maximum by the residual
maximum plus the contribution of one complete component. -/
theorem vertexMax_peel (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (many : V.card * t.choose (r-1) < vertexMax V j r (t.choose j) * r + V.card) :
    ∃ W ⊆ V, W.card + (t+1) = V.card ∧
      vertexMax V j r (t.choose j) ≤ vertexMax W j r (t.choose j) + (t+1).choose r := by
  obtain ⟨H, hu, deg, inside, value⟩ := (vertexMax_spec V j r (t.choose j)).1
  rw [← value] at many ⊢
  obtain ⟨X, xv, size, _, _, closed⟩ := vertex_forced_block deg low high fit inside many
  refine ⟨V \ X, sdiff_subset, by rw [← size, card_sdiff_add_card_eq_card xv], ?_⟩
  let H' := H.filter (fun T => Disjoint T X)
  have rest : (cliques H' j r).card ≤ vertexMax (V \ X) j r (t.choose j) := by
    apply (vertexMax_spec (V \ X) j r (t.choose j)).2
    refine ⟨H', fun T ht => hu T (mem_filter.mp ht).1, ?_, ?_, rfl⟩
    · intro P hp
      refine le_trans ?_ (deg P hp)
      apply card_le_card
      intro F hf
      obtain ⟨fh, pf⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨(mem_filter.mp fh).1, pf⟩
    intro T ht x hx
    obtain ⟨th, dis⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨inside T th hx, disjoint_left.mp dis hx⟩
  have cover : cliques H j r ⊆ cliques H' j r ∪ X.powersetCard r := by
    intro F hf
    by_cases dis : Disjoint F X
    · refine mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hf).1, ?_⟩)
      intro T ht
      exact mem_filter.mpr ⟨(mem_filter.mp hf).2 ht, dis.mono_left (mem_powersetCard.mp ht).1⟩
    exact mem_union_right _ (mem_powersetCard.mpr ⟨closed F hf dis, cliques_uniform H j r F hf⟩)
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add rest ?_))
  rw [card_powersetCard, size]

end Stars
