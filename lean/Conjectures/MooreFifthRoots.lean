import Conjectures.MooreFifthBasic

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

variable {z a x : ℝ}

theorem bounds (hz : 8 ≤ z) (sm : 8*a ≤ z)
    (eq : |x^2-5*z^2| ≤ 4*a) : 2*z ≤ |x| ∧ |x| ≤ 9/4*z := by
  obtain ⟨lo,hi⟩ := abs_le.mp eq
  rw [← sq_abs x] at lo hi
  constructor
  · by_contra! lt
    nlinarith [abs_nonneg x]
  · by_contra! lt
    nlinarith [abs_nonneg x]

theorem ordered (hz : 8 ≤ z) (sm : 8*a ≤ z)
    {t r : ℤ} (ht : |(t:ℝ)^2-5*z^2| ≤ 4*a)
    (hr : |(r:ℝ)^2-5*z^2| ≤ 4*a) : |t| ≤ |r| := by
  by_contra! h
  have gap : |(r:ℝ)| + 1 ≤ |(t:ℝ)| := by
    exact_mod_cast (show |r|+1 ≤ |t| by omega)
  have lower := (bounds hz sm hr).1
  have te := (abs_le.mp ht).2
  have re := (abs_le.mp hr).1
  rw [← sq_abs] at te re
  nlinarith

theorem same_square (hz : 8 ≤ z) (sm : 8*a ≤ z)
    {t r : ℤ} (ht : |(t:ℝ)^2-5*z^2| ≤ 4*a)
    (hr : |(r:ℝ)^2-5*z^2| ≤ 4*a) : (t:ℝ)^2 = (r:ℝ)^2 := by
  have eq : |(t:ℝ)| = |(r:ℝ)| :=
    by exact_mod_cast (ordered hz sm ht hr).antisymm (ordered hz sm hr ht)
  rw [← sq_abs,eq,sq_abs]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem close (hs : |σ| = 1) (U : Joint.Data G d 4 c σ) {l : V}
    (h : l ∈ other U) :
    |(y U l)^2 - 5*((d:ℝ)-1)^2| ≤ 4*Joint.gap V d 4 := by
  rw [relation hs U h,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_mul,hs,mul_one,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  exact mul_le_mul_of_nonneg_left (U.bound l) (by norm_num)

end
end MooreGap.Fifth
