import Conjectures.ABSSNumPower

namespace ABSS.Numeric
open Real Filter
noncomputable section

def limit (d B : ℝ) := 2*(((10:ℝ)^12)⁻¹*log d/d)*B

variable {d B p : ℝ} (h : Large d)
include h

theorem Large.column (bp : 0 < B) :
    B ≤ d*limit d B ∧ d*limit d B ≤ d^(0.001:ℝ)*B := by
  have dp := h.pos
  have id : d*limit d B = (2*((10:ℝ)^12)⁻¹*log d)*B := by
    unfold limit
    field_simp
  rw [id]
  have l : 1 ≤ 2*((10:ℝ)^12)⁻¹*log d := by linarith only [h.log_lo]
  have u : 2*((10:ℝ)^12)⁻¹*log d ≤ d^(0.001:ℝ) := by
    linarith only [h.log_hi,h.log_lo]
  exact ⟨le_mul_of_one_le_left bp.le l,mul_le_mul_of_nonneg_right u bp.le⟩

theorem Large.minimum (lo : d^(1.45:ℝ) ≤ B) : d^(0.45:ℝ) ≤ limit d B := by
  have dp := h.pos
  have bp : 0 < B := lt_of_lt_of_le (by positivity) lo
  apply le_of_mul_le_mul_left _ dp
  refine le_trans ?_ (lo.trans (h.column bp).1)
  rw [mul_comm,← rpow_add_one dp.ne']
  norm_num

theorem Large.wide (lo : d^(1.45:ℝ) ≤ B) :
    4*(d+limit d B+1) ≤ d^(-0.4:ℝ)*B := by
  have dp := h.pos
  have bp : 0 < B := lt_of_lt_of_le (by positivity) lo
  have dl : d ≤ d^(-0.45:ℝ)*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [← rpow_add dp]
    norm_num
  have ql : limit d B ≤ d^(-0.45:ℝ)*B := by
    apply le_of_mul_le_mul_left _ dp
    refine (h.column bp).2.trans ?_
    rw [← mul_assoc,mul_comm d,← rpow_add_one dp.ne']
    exact mul_le_mul_of_nonneg_right (h.power (by norm_num)) bp.le
  have growth : 12*d^(-0.45:ℝ) ≤ d^(-0.4:ℝ) := h.absorb (by norm_num) (by norm_num)
  linarith only [dl,ql,h.d1,mul_le_mul_of_nonneg_right growth bp.le]

theorem Large.slack (bp : 0 < B) :
    256*d*limit d B ≤ B*log (d^(0.0001:ℝ))/1000 := by
  have dp := h.pos
  rw [log_rpow dp]
  have id : 256*d*limit d B = (512*((10:ℝ)^12)⁻¹)*(B*log d) := by
    unfold limit
    field_simp
    ring
  rw [id]
  linarith only [mul_nonneg bp.le (log_nonneg h.d1)]

theorem Large.enough {u : ℝ} (low : d^(0.45:ℝ) ≤ u) : 8 ≤ d^(-0.4:ℝ)*u := by
  have dp := h.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
  rw [← rpow_add dp]
  exact h.constant (by norm_num) (by norm_num)

end
end ABSS.Numeric
