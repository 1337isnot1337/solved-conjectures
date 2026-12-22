import Conjectures.SumCurveRefine
import Conjectures.SumCurveLower

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {R : ℕ} {k : ℕ → ℕ}

theorem Profile.score_fine (h : Profile n w) (hr : 0 < R) :
    (R:ℝ)*score n w ≤ score (n*R) (fine R w) := by
  have hp : 0 < (R:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  conv_rhs =>
    rw [score,← mul_assoc,Rohrbach.split_sum,sum_comm,mul_sum]
  have hx : (R:ℝ) * ((R:ℝ)*score n w) =
      ∑ _ ∈ range R, (R:ℝ)*score n w := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [hx]
  apply sum_le_sum
  intro r hrr
  have ht := mem_range.mp hrr
  rw [mul_sum]
  apply le_trans _ (sum_le_sum fun i _ => smooth_cap ht w i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,h.prev_total,← score,
    Nat.cast_sub (show r+1 ≤ R from ht)]
  exact le_of_eq (by ring)

theorem Density.refined (hk : Density k c) (hd : Dirichlet)
    (h : Profile n w) (hn : 0 < n) (ha : total n w < a) (hq : 0 < Q)
    (hf : overhead Q*a < c * Real.sqrt n) (hr : 0 < R) :
    kept (n*R) Q (fine R w) / ((n*R:ℕ)+6:ℝ) ≤ lower k := by
  have hw : total (n*R) (fine R w) < a*Real.sqrt R := by
    rw [total_fine hr]
    exact mul_lt_mul_of_pos_right ha (by positivity)
  obtain ⟨D,d,hD,hδ,hu⟩ := (h.finer hr).construction hd (mul_pos hn hr) hq hw
  apply hk.from_seq hD hδ hu
  rw [← mul_assoc]
  apply (mul_lt_mul_of_pos_right hf (by positivity : 0 < Real.sqrt R)).trans_le
  rw [mul_assoc,← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by rw [Nat.cast_mul];linarith))
    hk.pos.le

end
end SumCurve
