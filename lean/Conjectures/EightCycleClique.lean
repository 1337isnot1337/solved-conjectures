import Conjectures.EightCycleIntersection

namespace EightCycle.Shifts.System
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (S : System C F M D R) {i j h : C} {x y z : M × M} {a b' : M}

variable {S}

theorem clique [Fintype C] [Fintype F] (hc : (Fintype.card C)^2 ≤ Fintype.card F)
    {A : Finset M} (ha : ∀ x ∈ A, ∀ y ∈ A, ∃ j, x-y ∈ S.U j) : A.card ≤ D := by
  rcases A.eq_empty_or_nonempty with he|⟨a,ha'⟩
  · simp [he]
  by_cases h : ∃ i, ∀ x ∈ A, x-a ∈ S.U i
  · obtain ⟨i,hi⟩ := h
    exact translate hi
  push Not at h
  apply le_of_mul_le_mul_left _ (Fintype.card_pos (α:=F))
  suffices Fintype.card F * A.card ≤
      (univ : Finset C).card * ((univ : Finset C).card * D) by
    rw [card_univ,← mul_assoc,← sq] at this
    exact this.trans (Nat.mul_le_mul_right _ hc)
  refine tally univ (fun i x => x-a ∈ S.U i) ?_ ?_
  · intro x hx
    obtain ⟨i,hi⟩ := ha x hx a ha'
    exact ⟨i,mem_univ _,hi⟩
  intro i _ B hb hi
  obtain ⟨b,hb',hne⟩ := h i
  refine tally univ (fun j x => i ≠ j ∧ x-b ∈ S.U j) ?_ ?_
  · intro x hx
    obtain ⟨j,hj⟩ := ha _ (hb hx) b hb'
    refine ⟨j,mem_univ _,?_,hj⟩
    rintro rfl
    apply hne
    simpa only [sub_sub_sub_cancel_left] using (S.U i).sub_mem (hi _ hx) hj
  intro j _ T ht hj
  rcases T.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  exact intersection (hj _ hx).1 (fun _ hz => hi _ (ht hz)) (fun _ hz => (hj _ hz).2)

end
end EightCycle.Shifts.System
