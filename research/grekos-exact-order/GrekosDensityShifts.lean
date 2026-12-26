import GrekosDensityDefs

/-! Attach the prescribed grid offsets to an active array. Each label can
use its own sequence of shifts, with the same number of steps for all. -/

namespace GrekosDensity
open GrekosGroupOrders (Wseq gval gval_mem)
open Pointwise

/-- Subtract one term per label at each step. The offsets are independent
of the row, so all positive coordinates of the initial array remain positive. -/
theorem attach_grid {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ}
    {pool : Finset H} {A : Set H} {S : Fin n → Finset H}
    (hm : 2 ≤ m) (moves : Moves pool A m S) (I : Finset (Fin n))
    (f : Row H n → H) (hi : I.card = P m) (hp : Positive I (fun t (_ : Grid m) => f t))
    (act : Active pool A m S (P m + 1) 0 (fun t _ => f t))
    (a : Fin (d m) → H) (ha : ∀ i, a i ∈ A) (e : H) (he : e ∈ A) :
    Active pool A m S (J m) ((m*d m)*((m-1)*G m)) (fun t w => f t + gval m a e w) := by
  let F := insert e (Finset.univ.image a)
  have hF : ∀ x ∈ F, x ∈ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact he
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ha i
  have shifts : ∀ j ≤ m*d m, ∀ u : Grid m → H, (∀ w, u w ∈ Wseq F j) →
      Active pool A m S (P m + 1 + j) (j*((m-1)*G m)) (fun t w => f t + u w) := by
    intro j
    induction j with
    | zero =>
      intro _ u hu
      have hz : ∀ w, u w = 0 := by simpa [Wseq] using hu
      simpa only [hz, add_zero, zero_mul] using act
    | succ j ih =>
      intro hj u hu
      -- Peel the last subtraction off each label before the induction step.
      have hlast : ∀ w, ∃ x ∈ Wseq F j, ∃ y ∈ F, x - y = u w :=
        fun w => Finset.mem_sub.mp (hu w)
      choose x hx y hy hxy using hlast
      have hpos : Positive I (fun t w => f t + x w) := by
        intro t w i h c
        rw [add_right_comm, hp t w i h c, add_right_comm]
      have hj' : P m + 1 + j < J m := Nat.add_lt_add_left hj _
      have hcost : LossStep m I.card (j*((m-1)*G m)) (j.succ*((m-1)*G m)) :=
        Or.inr ⟨hi, Nat.succ_mul _ _⟩
      have h := moves.step I (fun _ w => y w) hj' (hi ▸ (sizes hm).1) hi.le hpos
        (fun _ _ w => hF _ (hy w)) hcost (ih (by omega) x hx)
      simpa only [add_sub_assoc, hxy, Nat.succ_eq_add_one, Nat.add_assoc] using h
  exact shifts (m*d m) le_rfl _ (gval_mem m a e F
    (fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    (Finset.mem_insert_self e _))

end GrekosDensity
