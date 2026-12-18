import Conjectures.SaxtonPermanent

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

theorem swap_permanent (c : I → J → K) (e : R ≃ B) :
    (square (flip c) B R e.symm).permanent = (square c R B e).permanent := by
  rw [← Matrix.permanent_transpose (square c R B e),Matrix.permanent,Matrix.permanent]
  rw [← (Equiv.permCongr e).sum_comp]
  refine sum_congr rfl fun σ _ => ?_
  rw [← e.prod_comp]
  simp [square,Equiv.permCongr_apply,flip]

theorem swap_weight (c : I → J → K) (e : R ≃ B) :
    weight (flip c) (fun _ => 1) B R = weight c (fun _ => 1) R B := by
  rw [← permanent_eq _ e,← permanent_eq _ e.symm, swap_permanent]
end
end Saxton
