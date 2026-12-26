import GrekosDensityDefs

/-! Attach the prescribed grid offsets to an active array. Each label can
use its own sequence of shifts, with the same number of steps for all. -/

namespace GrekosDensity
open GrekosGroupOrders (Wseq gF gval gval_mem gval_update)
open Pointwise

/-- Subtract one term per label at each step. The offsets are independent
of the row, so all positive coordinates of the initial array remain positive. -/
theorem attach_grid {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ}
    {pool : Finset H} {A : Set H} {S : Fin n → Finset H}
    (hm : 2 ≤ m) (moves : Moves pool A m S) (I : Finset (Fin n))
    (f : Row H n → H) (hi : I.card = P m) (hp : Positive I (fun t (_ : Grid m) => f t))
    (act : Active pool A m S (warm m) (seed m 0) (fun t _ => f t))
    (a : Fin (d m) → H) (ha : ∀ i, a i ∈ A) (e : H) (he : e ∈ A) :
    Active pool A m S (warm m + L m) (seed m (L m)) (fun t w => f t + gval m a e w) := by
  let F := insert e (Finset.univ.image a)
  have hF : ∀ x ∈ F, x ∈ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact he
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ha i
  have shifts : ∀ j ≤ L m, ∀ u : Grid m → H, (∀ w, u w ∈ Wseq F j) →
      Active pool A m S (warm m + j) (seed m j) (fun t w => f t + u w) := by
    intro j
    induction j with
    | zero =>
      intro _ u hu
      have hz : ∀ w, u w = 0 := by simpa [Wseq] using hu
      simpa only [hz, add_zero, Nat.add_zero] using act
    | succ j ih =>
      intro hj u hu
      -- Peel the last subtraction off each label before the induction step.
      have hlast : ∀ w, ∃ x ∈ Wseq F j, ∃ y ∈ F, x - y = u w :=
        fun w => Finset.mem_sub.mp (hu w)
      choose x hx y hy hxy using hlast
      have hpos : Positive I (fun t w => f t + x w) := by
        intro t w i h c
        rw [add_right_comm, hp t w i h c, add_right_comm]
      have hj' : warm m + j < J m := by unfold J; omega
      have hcost : LossStep m I.card (seed m j) (seed m j.succ) := by
        refine Or.inr ⟨hi, ?_⟩
        simp only [seed, decay, pow_succ', mul_assoc]
      have h := (moves.step I (fun _ w => y w) hj' (hi ▸ (sizes hm).1) hi.le hpos
        (fun _ _ w => hF _ (hy w)) hcost (relax (ih (by omega) x hx))).1
      simpa only [add_sub_assoc, hxy, Nat.succ_eq_add_one, Nat.add_assoc] using h
  exact shifts (L m) le_rfl _ (gval_mem m a e F
    (fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    (Finset.mem_insert_self e _))

/-- Each closed neighbor inherits the offset of a surviving label after one
subtraction and one addition. A stationary label uses the same term twice. -/
theorem offset_move {H : Type*} [AddCommGroup H] {m : ℕ} {A : Set H}
    (a : Fin (d m) → H) (ha : ∀ i, a i ∈ A) (e : H) (he : e ∈ A)
    (W : Finset (Grid m)) (w : Grid m) (hw : w ∈ neighbors W) :
    ∃ x ∈ W, ∃ v ∈ A, ∃ v' ∈ A, gval m a e w = gval m a e x - v + v' := by
  classical
  obtain ⟨x, hx, step⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨x, hx, ?_⟩
  rcases step with rfl | ⟨i, r, rfl, hlo, hhi⟩
  · exact ⟨e, he, e, he, (sub_add_cancel _ _).symm⟩
  have inc (s t : Fin (m+1)) (hst : t.val = s.val + 1) :
      gF m a e i t = gF m a e i s + a i - e := by
    unfold gF
    rw [show m - s.val = m - t.val + 1 by omega, succ_nsmul, hst, succ_nsmul]
    abel
  rw [gval_update]
  rcases (show r.val = (x i).val + 1 ∨ (x i).val = r.val + 1 ∨
      r = x i by omega) with h | h | h
  · refine ⟨a i, ha i, e, he, ?_⟩
    rw [inc _ _ h]
    abel
  · refine ⟨e, he, a i, ha i, ?_⟩
    rw [inc _ _ h]
    abel
  · refine ⟨e, he, e, he, ?_⟩
    rw [h, add_sub_cancel_right, sub_add_cancel]

end GrekosDensity
