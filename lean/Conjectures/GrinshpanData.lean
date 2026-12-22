import Conjectures.GrinshpanTest
import Conjectures.GrinshpanCauchy

namespace Grinshpan.Flow
open Finset
noncomputable section


open Scalar
variable {p j : ℕ}

def data (hp : 3 ≤ p) : Parameters where
  d j := d p j
  e j := e p j
  h j := h p j
  w j := W p j
  q j := q p j
  dp j := by exact_mod_cast d_pos hp j
  ep j := by exact_mod_cast e_pos hp j
  hp j := by exact_mod_cast h_pos hp j
  wp j := by exact_mod_cast Scalar.weight_pos hp j
  q0 := by exact_mod_cast q_zero hp
  qp j := by exact_mod_cast q_pos hp j
  first j := by
    have hq : d p j * h p j * (1-q p j) = W p j := by
      rw [q,sub_sub_cancel,mul_div_cancel₀ _ (mul_pos (d_pos hp _) (h_pos hp _)).ne']
    exact_mod_cast hq
  second j := by
    have hq : d p (j+1) * h p (j+1) * q p (j+1) = h p j * e p j := by
      rw [Scalar.recurrence hp,q_next hp,mul_div_cancel₀ _ (add_pos (Scalar.weight_pos hp _)
        (mul_pos (e_pos hp _) (h_pos hp _))).ne',mul_comm]
    exact_mod_cast hq

theorem gap (hp : 3 ≤ p) (j : ℕ) : (data hp).d j = (data hp).e j + 2 := by
  change ((d p j : ℚ) : ℝ) = ((e p j : ℚ) : ℝ) + 2
  rw [d,e]
  exact_mod_cast (by omega : p+j = p-2+j+2)

def lossWeight (p j : ℕ) : ℝ := (1+(tailBound p j : ℝ)/3)*(source p : ℝ)
def commonWeight (p j : ℕ) : ℝ := zeroBound p j
def localWeight (j : ℕ) : ℝ := left j
def nextWeight (j : ℕ) : ℝ := right j

theorem local_pos (j : ℕ) : 0 < localWeight j := by
  unfold localWeight left
  split <;> norm_num

theorem next_pos (j : ℕ) : 0 < nextWeight j := by
  unfold nextWeight right
  split <;> norm_num

theorem share (j : ℕ) : 1 / localWeight (j+1) + 1 / nextWeight j = 1 := by
  unfold localWeight nextWeight left right
  by_cases h : j = 0
  · subst j; norm_num
  simp [h]
  norm_num

theorem comparison (hp : 3 ≤ p) (hw : Window p (j+1)) :
    let a := data hp
    multiplier a j * ((lossWeight p j + localWeight j * a.q j) / a.w j +
      (commonWeight p j + nextWeight j * (1 / a.q (j+1))) / a.w (j+1)) < 1 := by
  have h := all_tests hw
  rw [repaired,testWith,← q_inv hp] at h
  dsimp only [multiplier,lossWeight,localWeight,commonWeight,nextWeight,data]
  exact_mod_cast h

end
end Grinshpan.Flow
