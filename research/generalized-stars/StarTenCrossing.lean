import StarTenDefs

/-!
# Pairs of external triples in crossing four-cliques

Mark an unordered pair of distinct triples by a common vertex in the
block. Every crossing four-clique supplies at least three marked pairs.
The union of the two triples recovers the four-clique.
-/

namespace Stars.Ten
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {F C : Finset A}

/-- Of the three triples through x, subtract the triples inside the block. -/
private theorem external_triples (f : F.card = 4) {x : A} (hx : x ∈ F ∩ C) :
    (outside (powersetCard 3 F) C x).card = 3 - ((F ∩ C).card - 1).choose 2 := by
  have inside : (through x F).filter (· ⊆ C) = through x (F ∩ C) := by
    ext T
    simp only [through, mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  have rest : (through x F).filter (fun T => ¬ T ⊆ C) = outside (powersetCard 3 F) C x := by
    ext T
    simp only [through, outside, mem_filter, singleton_subset_iff, and_assoc]
  have count := card_filter_add_card_filter_not (s := through x F) (· ⊆ C)
  rw [inside, rest, through_count hx, through_count (mem_inter.mp hx).1, f,
    show ((4 : ℕ) - 1).choose 2 = 3 by decide] at count
  omega

/-- With one or two old vertices, each marks three pairs. With three
old vertices, each marks one pair. -/
private theorem three_marks (f : F.card = 4) (meet : ¬ Disjoint F C) (out : ¬ F ⊆ C) :
    3 ≤ ∑ x ∈ C, (outside (powersetCard 3 F) C x).card.choose 2 := by
  obtain ⟨x, hx, xc⟩ := not_disjoint_iff.mp meet
  have pos : 0 < (F ∩ C).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, xc⟩⟩
  have lt : (F ∩ C).card < F.card :=
    card_lt_card ⟨inter_subset_left, fun h => out (h.trans inter_subset_right)⟩
  refine le_trans ?_ (sum_le_sum_of_subset (inter_subset_right (s₁ := F)))
  rw [sum_const_nat (fun _ h => congrArg (fun n : ℕ => n.choose 2) (external_triples f h))]
  rcases (show (F ∩ C).card = 1 ∨ (F ∩ C).card = 2 ∨ (F ∩ C).card = 3 by omega)
    with h | h | h <;> rw [h] <;> decide

variable [Fintype A]

/-- At a fixed vertex the pairs used by distinct four-cliques are
disjoint, since two distinct four-sets share at most one triple. -/
private theorem pairs_at_vertex (sub : E ⊆ cliques H 2 4) (C : Finset A) (x : A) :
    (∑ F ∈ E, (outside (powersetCard 3 F) C x).card.choose 2) ≤
      (outside H C x).card.choose 2 := by
  let P (F : Finset A) := powersetCard 2 (outside (powersetCard 3 F) C x)
  have apart : (↑E : Set (Finset A)).PairwiseDisjoint P := by
    intro F hf G hg ne
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨pf, sz⟩ := mem_powersetCard.mp hp
    have both : p ⊆ powersetCard 3 (F ∩ G) := by
      rw [powersetCard_inter]
      exact subset_inter (pf.trans (filter_subset _ _))
        ((mem_powersetCard.mp hq).1.trans (filter_subset _ _))
    have few := pair_small (cliques_uniform _ _ _ _ (sub hf))
      (cliques_uniform _ _ _ _ (sub hg)) ne
    have h := card_le_card both
    rw [card_powersetCard] at h
    have := (h.trans (Nat.choose_le_choose 3 few)).trans_eq (Nat.choose_self 3)
    omega
  have use : E.biUnion P ⊆ powersetCard 2 (outside H C x) := by
    intro p hp
    obtain ⟨F, hf, fp⟩ := mem_biUnion.mp hp
    refine powersetCard_mono ?_ fp
    intro T hT
    obtain ⟨tf, ext⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨(mem_filter.mp (sub hf)).2 tf, ext⟩
  have count := card_le_card use
  rw [card_biUnion apart, card_powersetCard] at count
  simpa only [P, card_powersetCard] using count

/-- The crossing estimate holds for a block of any size. -/
theorem crossing_bound (sub : E ⊆ cliques H 2 4) (C : Finset A) :
    3 * (crossing E C).card ≤ ∑ x ∈ C, (outside H C x).card.choose 2 := by
  calc
    _ = ∑ _ ∈ crossing E C, (3 : ℕ) := by simp [mul_comm]
    _ ≤ ∑ F ∈ crossing E C, ∑ x ∈ C, (outside (powersetCard 3 F) C x).card.choose 2 := by
      refine sum_le_sum fun F hF => ?_
      obtain ⟨hf, meet, out⟩ := mem_filter.mp hF
      exact three_marks (cliques_uniform _ _ _ _ (sub hf)) meet out
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun x _ => pairs_at_vertex ((filter_subset _ _).trans sub) C x

end Stars.Ten
