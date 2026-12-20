import Conjectures.ABSSNumRange

namespace ABSS.Numeric
open Real Filter
noncomputable section

variable {d B p : ℝ} (h : Large d)
include h

theorem Large.control {u a b : ℝ} (bp : 0 < B) (seed : d^(-0.01:ℝ)/2 ≤ p)
    (size : u ≤ d^a*B) (e : 0.001+(a+0.0001) ≤ b + -0.01) :
    u * (16*d^(0.0001:ℝ)/(p*B/2)) ≤ d^b := by
  have dp := h.pos
  have pp : 0 < p := lt_of_lt_of_le (by positivity) seed
  have gain : 64*(d^a*d^(0.0001:ℝ)) ≤ d^b*d^(-0.01:ℝ) := by
    rw [← rpow_add dp,← rpow_add dp]
    exact h.absorb (by norm_num) e
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right gain bp.le,
    mul_le_mul_of_nonneg_right seed (show 0 ≤ d^b*B by positivity),
    mul_le_mul_of_nonneg_right size (show 0 ≤ d^(0.0001:ℝ) by positivity)]

theorem Large.upper (bp : 0 < B) (seed : d^(-0.01:ℝ)/2 ≤ p) :
    d*limit d B*(16*d^(0.0001:ℝ)/(p*B/2)) ≤ d^(0.025:ℝ) :=
  h.control bp seed (h.column bp).2 (by norm_num)

theorem Large.narrow (lo : d^(1.8:ℝ) ≤ B) (seed : d^(-0.01:ℝ)/2 ≤ p) :
    (1+d+limit d B)*(16*d^(0.0001:ℝ)/(p*B/2)) ≤ d^(-0.125:ℝ) := by
  have dp := h.pos
  have bp : 0 < B := lt_of_lt_of_le (by positivity) lo
  apply h.control (a:=-0.65) bp seed _ (by norm_num)
  linarith only [h.wide lo,show 0 ≤ d^(-0.65:ℝ)*B by positivity]

end
end ABSS.Numeric
