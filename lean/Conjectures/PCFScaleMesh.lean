import Conjectures.PCFScaleOrder

/-! The denominator gives the desired mesh. It is also a valid bound
on the inspected portion of each tape. -/

namespace PCF
open Real Filter

namespace Parameters

theorem mesh {k : ℕ} (hk : 0 < k) (R : ℕ) (hR : R = 10000*k^4096) :
    (((k:ℝ)⁻¹)^1024)^4*R = 10000 := by
  have h : ((k:ℝ)^4096) ≠ 0 := by positivity
  rw [← pow_mul,show 1024*4 = 4096 by decide,inv_pow,hR,Nat.cast_mul,Nat.cast_pow,
    mul_left_comm,inv_mul_cancel₀ h,mul_one]
  norm_num

theorem tape {ε : ℝ} {R : ℕ} (hp : 0 < ε) (hs : ε ≤ 1)
    (pos : 0 < R) (e : ε^4*R = 10000) :
    1/(R:ℝ) ≤ ε^4 ∧ 8 ≤ ε^2*R := by
  have hr : (0:ℝ) < R := by exact_mod_cast pos
  have le : ε^4 ≤ ε^2 := pow_le_pow_of_le_one hp.le hs (by decide)
  constructor
  · rw [div_le_iff₀ hr,e]
    norm_num
  linarith only [e,mul_le_mul_of_nonneg_right le hr.le]

end Parameters
end PCF
