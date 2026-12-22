import Conjectures.PCFDiscardDefs

/-! Apart from the changed coordinate, any new loss must be a collision
with that coordinate. There can be at most one such loss. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

namespace Discard

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}

private theorem collision {u v : Tape V C}
    (same : ∀ i, i ≠ x → u i = v i)
    (ne : y ≠ x) (new : y ∈ losses A L B J S u \ losses A L B J S v) :
    x ∈ S ∧ select (L x) (u x) = select (L y) (v y) := by
  obtain ⟨yes,no⟩ := mem_sdiff.mp new
  obtain ⟨ys,loss⟩ := mem_filter.mp yes
  have safe : ¬ Lost A L B J S v y := fun h => no (mem_filter.mpr ⟨ys,h⟩)
  rcases loss with ⟨c,eq,late⟩|used|⟨z,hz,eq⟩
  · rw [same _ ne] at eq
    unfold lateAt at late
    rw [same _ ne] at late
    exact (safe (.inl ⟨c,eq,late⟩)).elim
  · rw [same _ ne] at used
    exact (safe (.inr (.inl used))).elim
  rw [same _ ne] at eq
  by_cases e : z = x
  · subst z
    exact ⟨(mem_erase.mp hz).2,eq⟩
  rw [same _ e] at eq
  exact (safe (.inr (.inr ⟨z,hz,eq⟩))).elim

theorem loss_diff (A L : V → Finset C) (B : V → Finset (Option C)) (J : ℕ)
    (S : Finset V) (x : V) (u v : Tape V C) (same : ∀ i, i ≠ x → u i = v i) :
    (losses A L B J S u \ losses A L B J S v).card ≤ if x ∈ S then 2 else 0 := by
  let D := losses A L B J S u \ losses A L B J S v
  have member : ∀ i ∈ D, i ∈ S := fun _ hi => (mem_filter.mp (mem_sdiff.mp hi).1).1
  by_cases hx : x ∈ S
  · have one : (D.erase x).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      obtain ⟨ix,mi⟩ := mem_erase.mp hi
      obtain ⟨jx,mj⟩ := mem_erase.mp hj
      have eq := (collision same ix mi).2.symm.trans (collision same jx mj).2
      by_contra e
      exact (mem_sdiff.mp mj).2 (mem_filter.mpr ⟨member _ mj,.inr
        (.inr ⟨i,mem_erase.mpr ⟨e,member _ mi⟩,eq⟩)⟩)
    rw [ite_eq_left hx]
    have sub : D ⊆ insert x (D.erase x) := by
      intro i hi
      by_cases e : i = x
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_erase.mpr ⟨e,hi⟩)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ one))
  have empty : D = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have ne : i ≠ x := fun e => hx (e ▸ member i hi)
    exact hx (collision same ne hi).1
  rw [ite_eq_right hx]
  exact (congrArg Finset.card empty).le

end Discard

end
end PCF
