import StarGreedy
import StarFourTailDefs

/-!
# Conditional supports on complements

A rich set has no coordinate that can be read at the specified cost
once its complement is known. If a set contains no nonempty rich piece,
we can read it one coordinate at a time at this cost.
-/

namespace Stars.FourTail
open Finset

variable {r n b : ℕ} {R : Finset (Fin r → Fin n)} {S T : Finset (Fin r)}

def Rich (R : Finset (Fin r → Fin n)) (b : ℕ) (S : Finset (Fin r)) : Prop :=
  ∀ x ∈ S, b < peak R Sᶜ x

theorem Rich.union (hs : Rich R b S) (ht : Rich R b T) : Rich R b (S ∪ T) := by
  intro x hx
  rcases mem_union.mp hx with xs | xt
  · exact (hs x xs).trans_le (peak_mono R (compl_le_compl subset_union_left) x)
  · exact (ht x xt).trans_le (peak_mono R (compl_le_compl subset_union_right) x)

/-- Each coordinate of the initial projection can be read freely. -/
theorem prefix_count (R : Finset (Fin r → Fin n)) (S : Finset (Fin r)) :
    (words R S.toList).card ≤ n^S.card := by
  have size : (univ : Finset (S → Fin n)).card = n^S.card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [← size]
  apply card_le_card_of_surjOn (fun f => S.toList.attach.map fun i => f ⟨i.1, mem_toList.mp i.2⟩)
  intro p hp
  obtain ⟨x, _, rfl⟩ := mem_image.mp hp
  exact ⟨fun i => x i, mem_univ _, by simp⟩

private theorem count_no_piece (bad : ∀ T ⊆ S, T.Nonempty → ¬ Rich R b T)
    (l : List (Fin r)) (known : l.toFinset = Sᶜ) :
    R.card ≤ (words R l).card * b^S.card := by
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · rw [card_empty, pow_zero, mul_one]
      refine le_of_eq (card_image_of_injective _ ?_).symm
      intro u v eq
      exact funext fun x => List.map_eq_map_iff.mp eq x
        (List.mem_toFinset.mp (by simp [known]))
    have fail := bad S (Subset.refl _) ne
    unfold Rich at fail
    push Not at fail
    obtain ⟨x, xs, cost⟩ := fail
    have rest := ih _ (erase_ssubset xs)
      (fun T ht => bad T (ht.trans (erase_subset _ _))) (l ++ [x])
      (by simp [known, compl_erase])
    rw [← known] at cost
    refine rest.trans ((Nat.mul_le_mul_right _ (words_step R l x cost)).trans_eq ?_)
    rw [← card_erase_add_one xs, pow_succ, Nat.mul_right_comm, Nat.mul_assoc]

/-- When the relation exceeds the volume bound for S, a nonempty subset of S is rich. -/
theorem rich_piece (big : n^(r-S.card) * b^S.card < R.card) :
    ∃ T ⊆ S, T.Nonempty ∧ Rich R b T := by
  by_contra! bad
  have bound := count_no_piece bad _ (toList_toFinset _)
  apply big.not_ge
  refine bound.trans (Nat.mul_le_mul_right _ ?_)
  simpa only [card_compl, Fintype.card_fin] using prefix_count R Sᶜ

end Stars.FourTail
