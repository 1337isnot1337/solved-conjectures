import Conjectures.OddEquationExpansion

namespace OddEquation.Design
open Finset
noncomputable section

variable {B : Type} [Fintype B] {E : B → Law} (P : Design E)

variable {θ : B → ℝ}

theorem rational_total (hθ : RationalVec θ) (b : B) : Q (P.total θ b) := by
  rw [← mul_div_cancel_left₀ (P.total θ b) (P.norm_pos b).ne',← P.expansion]
  apply Q.div _ ((Q.nat _).inv.pow _)
  apply Q.sum
  intro u
  apply Q.mul (Q.prod fun _ => P.jump_Q hθ _)
  apply Q.mul (Q.prod fun _ => Q.one.ite Q.one.neg)
  apply Q.pow
  have hm := (Q.sum (s:=univ) (fun i => (Q.int ((E b).a i)).mul (P.location_Q (u i)))).neg
  rw [max_def]
  exact hm.ite Q.zero

theorem rational_gain (hθ : RationalVec θ) (b : B) : Q (P.gain θ b) := by
  have hn : RationalVec (-θ) := fun c => (hθ c).neg
  have h := P.total_pair θ b
  rw [show P.gain θ b =
    P.total 0 b - (P.total θ b + P.total (-θ) b)/(1+1) by linarith]
  exact (P.rational_total (fun _ => Q.zero) b).sub
    (((P.rational_total hθ b).add (P.rational_total hn b)).div (Q.one.add Q.one))

end
end OddEquation.Design
