import StarDefs

/-!
# Counting a continuation and excluding a generalized star

The new vertices are the disjoint union of the levels below the prefix.
Every one occurs in a host edge containing that prefix. This lets us use
a bound on the union of the edges through each possible prefix.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {d : ℕ → ℕ}
    {k r i : ℕ} {P U : Finset A}

private theorem product_head (d : ℕ → ℕ) {i j : ℕ} (h : i < j) :
    blockProduct d i j = d i * blockProduct d (i+1) j := by
  unfold blockProduct
  rw [← prod_Ico_consecutive d (Nat.le_succ i) h]
  simp

/-- Exact vertex count below a nonempty prefix, summed by level. -/
theorem Branch.card_levels (b : Branch E d k P U) (lo : 1 ≤ P.card) (size : P.card + k = r) :
    U.card = ∑ j ∈ Ico P.card r, blockProduct d P.card (j+1) := by
  induction b with
  | leaf edge => simp [← size]
  | @step k P C count fresh apart next ih =>
    have lt : P.card < r := by omega
    have child (c : A × Finset A) (hc : c ∈ C) :
        (used c).card = (∑ j ∈ Ico (P.card+1) r, blockProduct d (P.card+1) (j+1)) + 1 := by
      have eq := card_insert_of_notMem (fresh c hc).1
      have he := ih c hc (by omega) (by omega)
      rw [eq] at he
      rw [used, card_insert_of_notMem (fresh c hc).2, he]
    rw [card_biUnion apart, sum_const_nat child, count, fan, ite_eq_right (by omega),
      mul_add, mul_one, add_comm,
      ← sum_Ico_consecutive _ (Nat.le_succ P.card) lt, Nat.Ico_succ_singleton,
      sum_singleton, product_head d (Nat.lt_succ_self P.card), mul_sum]
    simp only [blockProduct, Ico_self, prod_empty, mul_one]
    apply congrArg (d P.card + ·)
    refine sum_congr rfl fun j hj => ?_
    exact (product_head d (show P.card < j+1 by
      have := mem_Ico.mp hj
      omega)).symm

/-- Continue to any later level. At the dummy parent, the unique child
is the root. -/
theorem Branch.at_level (b : Branch E d k P U) (pos : ∀ j ∈ Ico 1 r, 0 < d j)
    (size : P.card + k = r) (lo : P.card ≤ i) (hi : i ≤ r) :
    ∃ P' U', P ⊆ P' ∧ P'.card = i ∧ Branch E d (r-i) P' U' := by
  induction b with
  | @leaf P edge =>
    rw [show r-i = 0 by omega]
    exact ⟨P, ∅, Subset.rfl, by omega, .leaf edge⟩
  | @step k P C count fresh apart next ih =>
    by_cases eq : P.card = i
    · rw [show r-i = k+1 by omega]
      exact ⟨P, C.biUnion used, Subset.rfl, eq, .step C count fresh apart next⟩
    have ne : 0 < C.card := by
      rw [count, fan]
      split
      · exact Nat.zero_lt_one
      · exact pos _ (mem_Ico.mpr (by omega))
    obtain ⟨c,hc⟩ := card_pos.mp ne
    have hn := card_insert_of_notMem (fresh c hc).1
    obtain ⟨P',U',sub,hp,branch⟩ := ih c hc (by omega) (by omega)
    exact ⟨P', U', (subset_insert _ _).trans sub, hp, branch⟩

/-- Every new vertex is outside the prefix and belongs to a leaf edge
through the prefix. -/
theorem Branch.support (b : Branch E d k P U) (pos : ∀ j ∈ Ico 1 r, 0 < d j)
    (size : P.card + k = r) :
    U ⊆ ((E.filter fun e => P ⊆ e).biUnion id) \ P := by
  induction b with
  | leaf edge => exact empty_subset _
  | @step k P C count fresh apart next ih =>
    intro x hx
    obtain ⟨c,hc,hu⟩ := mem_biUnion.mp hx
    have sz : (insert c.1 P).card + k = r := by
      rw [card_insert_of_notMem (fresh c hc).1]
      omega
    rcases mem_insert.mp hu with hx | hx
    · subst x
      obtain ⟨Q,W,sub,_,leaf⟩ := (next c hc).at_level pos sz (by omega) (le_refl r)
      rw [Nat.sub_self] at leaf
      cases leaf with
      | leaf edge =>
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨Q,
          mem_filter.mpr ⟨edge, (subset_insert _ _).trans sub⟩, sub (mem_insert_self ..)⟩,
          (fresh c hc).1⟩
    · obtain ⟨h,n⟩ := mem_sdiff.mp (ih c hc sz hx)
      obtain ⟨e,he,xe⟩ := mem_biUnion.mp h
      obtain ⟨he,sub⟩ := mem_filter.mp he
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,
        mem_filter.mpr ⟨he, (subset_insert _ _).trans sub⟩, xe⟩,
        fun h => n (mem_insert_of_mem h)⟩

end Stars
