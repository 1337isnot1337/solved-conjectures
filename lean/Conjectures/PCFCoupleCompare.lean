import Conjectures.PCFCouplePartial

/-! Charge two singletons for each disagreement. Count even the
vertices outside U at this rate, using the spare numerical margin. -/

namespace PCF
open Finset
open scoped Classical
noncomputable section

variable {V C D : Type} [DecidableEq V] [DecidableEq C] [DecidableEq D]

theorem lifted_singles (f : V → Option C) (S : Finset V) :
    singles (fun y => (f y).map (Sum.inl (β:=V))) S = singles f S := by
  have eq (i j : V) : (f i).map (Sum.inl (β:=V)) = (f j).map Sum.inl ↔ f i = f j := by
    cases f i <;> cases f j <;> simp
  ext i
  simp only [singles,mem_filter,eq,ne_eq,Option.map_eq_none_iff]

theorem restrict_singles (g : V → Option D) {S T : Finset V} (sub : S ⊆ T) :
    singles (fun y => if y ∈ S then g y else none) T = singles g S := by
  ext i
  simp only [singles,mem_filter]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    constructor
    · exact fun ⟨_,ne,p⟩ => ⟨hi,ne,fun j hj e => p j (sub hj) (by rw [ite_eq_left hj,e])⟩
    rintro ⟨_,ne,p⟩
    refine ⟨sub hi,ne,fun j hj e => ?_⟩
    by_cases m : j ∈ S
    · rw [ite_eq_left m] at e
      exact p j m e
    rw [ite_eq_right m] at e
    exact False.elim (ne e.symm)
  simp [hi]

theorem compare_singles {S T X : Finset V} (sub : S ⊆ T) {f : V → Option C}
    {g : V → Option (C ⊕ V)} (h : ∀ y ∈ S, y ∉ X → g y = (f y).map Sum.inl) :
    (singles g S).card ≤ (singles f T).card + 2*((T \ S).card + X.card) := by
  rw [← restrict_singles g sub,← lifted_singles f T]
  refine le_trans (singles_loss (X:=(T \ S) ∪ X) ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_union_le _ _)) _)
  intro i hi no
  have m : i ∈ S := by_contradiction fun n => no (mem_union_left _ (mem_sdiff.mpr ⟨hi,n⟩))
  rw [ite_eq_left m]
  exact h _ m (fun n => no (mem_union_right _ n))

end
end PCF
