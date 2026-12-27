import StarVertexMaximum
import StarConvex

/-!
# Extending a host by a disjoint complete block

An extremizer on W may be extended by a complete host on the remaining
vertices if there are at most t+1 of them. The two families of cliques
are disjoint. Repeating the extension gives the rounded lower bound.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {V W : Finset A} {j r t : ℕ}

/-- Include a full or partial last block. -/
private theorem add_complete (high : j+1 ≤ r) (sub : W ⊆ V) (small : (V \ W).card ≤ t+1) :
    vertexMax W j r (t.choose j) + (V \ W).card.choose r ≤ vertexMax V j r (t.choose j) := by
  obtain ⟨H, unif, degree, onW, count⟩ := (vertexMax_spec W j r (t.choose j)).1
  let X := V \ W
  let K := H ∪ powersetCard (j+1) X
  have allowed (P : Finset A) (hp : P.card = 1) : linkDegree K P ≤ t.choose j := by
    obtain ⟨x, rfl⟩ := card_eq_one.mp hp
    rw [linkDegree, filter_union]
    by_cases hx : x ∈ X
    · have empty : H.filter ({x} ⊆ ·) = ∅ := by
        refine eq_empty_of_forall_notMem fun T ht => ?_
        obtain ⟨mem, subT⟩ := mem_filter.mp ht
        exact (mem_sdiff.mp hx).2 (onW T mem (singleton_subset_iff.mp subT))
      rw [empty, empty_union, card_filter_powersetCard_subset _ _ _
        (singleton_subset_iff.mpr hx) (by omega), hp, Nat.succ_sub_one]
      exact Nat.choose_le_choose j (Nat.sub_le_iff_le_add.mpr small)
    have empty : (powersetCard (j+1) X).filter ({x} ⊆ ·) = ∅ := by
      refine eq_empty_of_forall_notMem fun T ht => ?_
      obtain ⟨mem, subT⟩ := mem_filter.mp ht
      exact hx ((mem_powersetCard.mp mem).1 (singleton_subset_iff.mp subT))
    rw [empty, union_empty]
    exact degree _ hp
  have valid : (cliques K j r).card ≤ vertexMax V j r (t.choose j) := by
    refine (vertexMax_spec V j r (t.choose j)).2 ⟨K, ?_, allowed, ?_, rfl⟩
    · intro T ht
      exact (mem_union.mp ht).elim (unif T) fun h => (mem_powersetCard.mp h).2
    intro T ht
    exact (mem_union.mp ht).elim (fun h => (onW T h).trans sub)
      fun h => (mem_powersetCard.mp h).1.trans sdiff_subset
  have apart : Disjoint (cliques H j r) (powersetCard r X) := by
    refine disjoint_left.mpr fun T ht xt => ?_
    obtain ⟨tx, size⟩ := mem_powersetCard.mp xt
    obtain ⟨P, pt, sp⟩ := exists_subset_card_eq (high.trans_eq size.symm)
    have edge := (mem_filter.mp ht).2 (mem_powersetCard.mpr ⟨pt, sp⟩)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card by omega)
    exact (mem_sdiff.mp (tx (pt hx))).2 (onW P edge hx)
  have incl : cliques H j r ∪ powersetCard r X ⊆ cliques K j r := by
    intro T ht
    rcases mem_union.mp ht with old | new
    · obtain ⟨mem, all⟩ := mem_filter.mp old
      exact mem_filter.mpr ⟨mem, all.trans subset_union_left⟩
    obtain ⟨tx, size⟩ := mem_powersetCard.mp new
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, size⟩,
      (powersetCard_mono tx).trans subset_union_right⟩
  have bound := (card_le_card incl).trans valid
  rwa [card_union_of_disjoint apart, count, card_powersetCard] at bound

/-- Adding t+1 new vertices permits at least one full block of new cliques. -/
theorem vertexMax_extend (_low : 1 ≤ j) (high : j+1 < r) (_fit : r ≤ t+1)
    (sub : W ⊆ V) (size : W.card + (t+1) = V.card) :
    vertexMax W j r (t.choose j) + (t+1).choose r ≤ vertexMax V j r (t.choose j) := by
  have full : (V \ W).card = t+1 := by rw [card_sdiff_of_subset sub]; omega
  exact full ▸ add_complete high.le sub full.le

/-- A partition into full blocks and one remainder attains the rounded lower bound. -/
theorem vertexMax_rounded (V : Finset A) (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1) :
    rounded V.card (t+1) r ≤ vertexMax V j r (t.choose j) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases small : V.card < t+1
    · have bound := add_complete (t := t) high.le (empty_subset V) (by rw [sdiff_empty]; omega)
      rw [sdiff_empty] at bound
      rw [rounded, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, Nat.zero_mul, Nat.zero_add]
      exact (Nat.le_add_left _ _).trans bound
    obtain ⟨W, sub, card⟩ := exists_subset_card_eq (Nat.sub_le V.card (t+1))
    have size : W.card + (t+1) = V.card := by omega
    have strict : W ⊂ V := Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => by subst W; omega⟩
    have grow := (Nat.add_le_add_right (ih W strict) _).trans (vertexMax_extend low high fit sub size)
    rw [← size, rounded, Nat.add_div_right _ (Nat.succ_pos _), Nat.add_mod_right, Nat.succ_mul,
      Nat.add_right_comm]
    exact grow

end Stars
