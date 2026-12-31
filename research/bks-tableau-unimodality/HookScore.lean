import HookMoves

/-!
# Upper bounds and additive constraints for the matching scores

If the targets are vacant positions and P is the set of occupied
positions, the score cannot exceed the number of inversions.
-/

namespace HookAudit.Moves
open Finset

def mass (X : Finset ℕ) := ∑ i ∈ X, i

private theorem minimum (X : Finset ℕ) : mass (range X.card) ≤ mass X := by
  let R := range X.card
  let D := R \ X
  let E := X \ R
  have hc : D.card = E.card := by
    unfold D E
    rw [card_sdiff,card_sdiff,inter_comm,show R.card = X.card from card_range _]
  have lo : mass D ≤ ∑ _ ∈ D, X.card := by
    apply sum_le_sum
    intro x hx
    exact (mem_range.mp (mem_sdiff.mp hx).1).le
  have hi : (∑ _ ∈ E, X.card) ≤ mass E := by
    apply sum_le_sum
    intro x hx
    exact Nat.le_of_not_lt fun h => (mem_sdiff.mp hx).2 (mem_range.mpr h)
  rw [sum_const,hc,← sum_const] at lo
  have cmp := lo.trans hi
  have a : mass D + mass (R ∩ X) = mass R := by
    unfold D mass
    rw [← sdiff_inter_self_left, sum_sdiff inter_subset_left]
  have b : mass E + mass (R ∩ X) = mass X := by
    unfold E mass
    rw [← sdiff_inter_self_right,sum_sdiff inter_subset_right]
  change mass R ≤ mass X
  omega

variable {P H : Finset ℕ} {A : ℕ → Finset ℕ} {f : ℕ → ℕ}

/-- In a matching, replace each source used by its target. The new
source set has the same cardinality, so its sum is at least triangular. -/
theorem budget (d : Board P H A) (m : Matching P H A f) :
    score H f + mass (range P.card) ≤ mass P := by
  let T := H.image f
  have size : T.card = H.card := card_image_of_injOn m.inj
  have sub : T ⊆ P ∪ H := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    rcases m.ok b hb with h|h
    · rw [h]
      exact mem_union_right _ hb
    exact mem_union_left _ h.1
  have eq : score H f + mass H = mass T := by
    unfold score mass T
    rw [sum_image m.inj,← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    apply Nat.sub_add_cancel
    rcases m.ok b hb with h|h
    · exact h.ge
    exact (d.edge _ h.1 b h.2).2.le
  have card : ((P ∪ H) \ T).card = P.card := by
    rw [card_sdiff_of_subset sub,card_union_of_disjoint d.apart,size,Nat.add_sub_cancel]
  have total : mass ((P ∪ H) \ T) + mass T = mass P + mass H := by
    unfold mass
    rw [sum_sdiff sub,sum_union d.apart]
  have low := minimum ((P ∪ H) \ T)
  rw [card] at low
  omega

theorem additive (m : Matching P H A f) (S : Set ℕ)
    (zero : 0 ∈ S) (add : ∀ a ∈ S, ∀ b ∈ S, a+b ∈ S)
    (ok : ∀ p ∈ P, ∀ b ∈ A p, p-b ∈ S) : score H f ∈ S := by
  have good (T : Finset ℕ) (h : T ⊆ H) : score T f ∈ S := by
    induction T using Finset.induction_on with
    | empty => simpa [score] using zero
    | @insert b T ht ih =>
      obtain ⟨hb,sub⟩ := insert_subset_iff.mp h
      rw [score,sum_insert ht]
      refine add _ ?_ _ (ih sub)
      rcases m.ok b hb with e|e
      · simpa only [e,Nat.sub_self] using zero
      exact ok _ e.1 _ e.2
  exact good H (Subset.rfl)

end HookAudit.Moves
