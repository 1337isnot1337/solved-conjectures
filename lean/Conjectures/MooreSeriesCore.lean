import Conjectures.MooreSeriesTerms

/-! Exact polynomial remainder after inserting the three correction terms. -/

namespace MooreGap.Series
open Roots
noncomputable section

def displacement (w a b u : ℝ) := -w + u*(a + u*b)

def rest (x w a b u : ℝ) :=
  let g := displacement w a b u
  let l := a + u*b
  E x * (-2*w*b + l^2) + J x*l*(g^2-w*g+w^2) + K x*b +
    H x*l*(g-w) + 5*x*g^4 + u*g^5 + 4*x*g^3 + u*g^4

theorem taylor (x w a b u : ℝ) :
    let y := x + u*displacement w a b u
    p 5 y + u*p 4 y =
      p 5 x + u*first x w + u^2*second x w a + u^3*third x w a b + u^4*rest x w a b u := by
  dsimp only
  norm_num [first,second,third,rest,D,E,J,K,H,displacement,p,P]
  ring

def offset (i : Fin 5) (u : ℝ) :=
  displacement (weight i) (A (alpha i)) (B (alpha i)) u

def residue (i : Fin 5) (u : ℝ) :=
  rest (alpha i) (weight i) (A (alpha i)) (B (alpha i)) u

theorem equation (i : Fin 5) (u : ℝ) :
    let y := alpha i + u*offset i u
    p 5 y + u*p 4 y = u^4*residue i u := by
  simpa only [offset,residue,root,coeff₁,coeff₂,coeff₃,mul_zero,zero_add] using
    taylor (alpha i) (weight i) (A (alpha i)) (B (alpha i)) u

theorem offset_cont (i : Fin 5) : Continuous (offset i) := by
  unfold offset displacement
  fun_prop

theorem residue_cont (i : Fin 5) : Continuous (residue i) := by
  unfold residue rest displacement
  dsimp only
  fun_prop

end
end MooreGap.Series
