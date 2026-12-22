import Conjectures.MooreSeriesBasic

/-! Collect the coefficients through order three in the normalized
cubic expansion of the root. -/

namespace MooreGap.Series
open Roots
noncomputable section

def D (x : ℝ) := 5*x^4 - 12*x^2 + 3
def E (x : ℝ) := 10*x^3 - 12*x
def J (x : ℝ) := 10*x^2 - 4
def K (x : ℝ) := 4*x^3 - 6*x
def H (x : ℝ) := 6*x^2 - 3

def first (x w : ℝ) := p 4 x - D x * w
def second (x w a : ℝ) := D x * a + E x * w^2 - K x * w
def third (x w a b : ℝ) :=
  D x * b - 2 * E x * w * a - J x * w^3 + K x * a + H x * w^2

theorem coeff₁ (i : Fin 5) : first (alpha i) (weight i) = 0 := by
  have h := derivative_weight i
  change slope 5 (alpha i) (alpha i) * weight i = p 4 (alpha i) at h
  have diag (x : ℝ) : slope 5 x x = D x := by
    norm_num [slope,D,p,P]
    ring
  rw [first,← h,diag,sub_self]

theorem coeff₂ (i : Fin 5) : second (alpha i) (weight i) (A (alpha i)) = 0 := by
  rw [weight_eq]
  have r := root i
  rw [shape] at r
  unfold second D E K A W
  linear_combination (25*(4-alpha i^2)/288) * r

theorem coeff₃ (i : Fin 5) :
    third (alpha i) (weight i) (A (alpha i)) (B (alpha i)) = 0 := by
  rw [weight_eq]
  have r := root i
  rw [shape] at r
  unfold third D E J K H A B W
  linear_combination (5*alpha i*(alpha i^2-4)/162) * r

end
end MooreGap.Series
