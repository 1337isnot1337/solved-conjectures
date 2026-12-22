import Conjectures.GrinshpanPrescribe
import Conjectures.GrinshpanConvex

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def w (p m : ℕ) := weight (m+p+1) p 1

def ratio (p m : ℝ) :=
  ((m+2*p+2)*(m+p)*(m+p+2)) / ((m+1)*(m+p+1)*(m+p+3))

theorem w_pos (hp : 0 < p) (m : ℕ) : 0 < w p m := weight_pos Nat.zero_lt_one hp (by omega)

theorem w_eq (p m : ℕ) :
    w p m =
      2 * ((m+p+1+p).factorial:ℝ) /
        (((p+1).factorial:ℝ) * ((p-1).factorial:ℝ) *
          (m.factorial:ℝ) * ((m:ℝ)+p) * ((m:ℝ)+p+2)) := by
  rw [w,weight,show m+p+1-p-1=m by omega]
  push_cast
  have he : ((m:ℝ)+p+1)^2-1^2 = ((m:ℝ)+p)*((m:ℝ)+p+2) := by ring
  rw [he,← mul_assoc]
  ring

theorem w_step (hp : 0 < p) (m : ℕ) :
    w p (m+1) = w p m * ratio p m := by
  rw [w_eq,w_eq,ratio,show m+1+p+1+p=m+p+1+p+1 by omega,
    Nat.factorial_succ (m+p+1+p),Nat.factorial_succ m]
  have ha := factorial_pos (p+1)
  have hb := factorial_pos (p-1)
  have hc := factorial_pos m
  push_cast
  field_simp
  ring

theorem ratio_two {p : ℝ} (hp : 0 ≤ p) : 2 ≤ ratio (p+2) 0 := by
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem ratio_convex {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    2 * ratio (p+2) m ≤ ratio (p+2) m * ratio (p+2) (m+1) + 1 := by
  unfold ratio
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

end
end Grinshpan
