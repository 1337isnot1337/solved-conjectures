import WildTightGraph

/-!
# Square counts from the graph of tight pairs

The edge predicate is evaluated on the actual alternating squares of
the one-factorization. Only two-element arguments enter the graph.
-/

namespace WildFour.Factorization.Rooted.Design
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  (F : Factorization V C)

abbrev tight (P : Finset C) := (pieces F P).card = 7

/-- Count all squares first by the pair of colours. -/
theorem squares_by_colour :
    allSquares F = ∑ P ∈ (univ : Finset C).powersetCard 2, (pieces F P).card := by
  simp only [pieces, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← card_filter,← card_powersetCard]
  apply congrArg Finset.card
  ext P
  simp [mem_powersetCard,and_comm]

/-- Each tight pair contributes one above a baseline of six per pair. -/
theorem squares_excess (nv : Fintype.card V = 34) :
    allSquares F ≤ 3168 + (Tight.edges (tight F) univ).card := by
  obtain ⟨z,_⟩ := card_pos.mp (show 0 < (univ : Finset V).card by rw [card_univ,nv]; decide)
  have nc : (univ : Finset C).card = 33 := by rw [card_univ,colour_count F z nv]
  have row (P) (hp : P ∈ (univ : Finset C).powersetCard 2) :
      (pieces F P).card ≤ 6 + (if tight F P then 1 else 0) := by
    have cap := pieces_le F nv (mem_powersetCard.mp hp).2
    unfold tight
    split <;> omega
  rw [squares_by_colour]
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,← card_filter,sum_const_nat (fun _ _ => rfl),card_powersetCard,nc,
    show Nat.choose 33 2 = 528 by decide]
  exact le_rfl

/-- The unrestricted upper bound conditional on the outside-neighbour
statement for the graph of tight pairs. -/
theorem tight_squares (nv : Fintype.card V = 34) (sparse : Tight.Sparse (tight F)) :
    (Tight.edges (tight F) univ).card ≤ 363 ∧ allSquares F ≤ 3531 := by
  obtain ⟨z,_⟩ := card_pos.mp (show 0 < (univ : Finset V).card by rw [card_univ,nv]; decide)
  have nc : (univ : Finset C).card = 33 := by rw [card_univ,colour_count F z nv]
  have h := Tight.pairs_bound _ sparse _ nc
  have bound := squares_excess F nv
  exact ⟨h,by omega⟩

end WildFour.Factorization.Rooted.Design
