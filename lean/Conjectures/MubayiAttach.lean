import Conjectures.MubayiPolys

/-! Normalize the cone over one tree and n singleton parts. The two
choices n = 8 and n = 16 place the resulting intervals in different
numerical windows. -/
namespace LiuMubayiNonjump.Canopy
noncomputable section

def attached (n : ℕ) (z x t p : ℝ) : ℝ :=
  z*((1-z)^2/2-(1-z-x)^2/(2*n)-x^2/2+x^2*t*(1-t))+x^3*p

def attachLo (n : ℕ) : ℝ := if n = 8 then 1803/1000 else 17/9
def attachHi (n : ℕ) : ℝ := if n = 8 then 293/161 else 525/277

lemma attached_mono {n : ℕ} {z x t p q : ℝ} (hx : 0 ≤ x) (h : p ≤ q) :
    attached n z x t p ≤ attached n z x t q := by
  unfold attached
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (pow_nonneg hx _))

lemma apex_max {z : ℝ} (hz : z ≤ 1) : z*(1-z)^2 ≤ 4/27 := by
  linarith only [mul_nonneg (show 0 ≤ 4/3-z by linarith) (sq_nonneg (z-1/3))]

end
end LiuMubayiNonjump.Canopy
