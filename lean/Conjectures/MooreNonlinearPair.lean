import Conjectures.MooreNonlinearBasic

/-! Use the same two scales for the discriminant and the linear resultant. -/

namespace MooreGap.Nonlinear
open Finset Real
noncomputable section

def width (z s : ℝ) := if s = 1 then z⁻¹ else z

variable {S : Finset ℝ} {z b e x y : ℝ}

theorem log_control {r L : ℝ} (hz : 1 ≤ z) (hl : 0 < L) (he : |e| = 1)
    (hr : 0 < r) (up : r ≤ L * width z e) :
    log r ≤ log L - e*log z := by
  have zp := zero_lt_one.trans_le hz
  have wp : 0 < width z e := by unfold width; split <;> positivity
  refine (log_le_log hr up).trans_eq ?_
  rw [log_mul hl.ne' wp.ne']
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · simp [width,sub_eq_add_neg]
  · norm_num [width]

theorem sqrt_five : √5 ≤ 3 := by
  exact (sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

theorem Geometry.top (h : Geometry S z b) (hx : x ∈ S) : |x| ≤ 8*b*z := by
  have hz := h.hz
  have hb := h.hb
  have xp := h.near x hx
  have xp' := xp.trans (div_le_self (by positivity) hz)
  have up := abs_add_le (x - side x * (√5*z)) (side x * (√5*z))
  rw [sub_add_cancel,abs_mul (side x),side_abs,one_mul,abs_of_nonneg
    (show 0 ≤ √5*z by positivity)] at up
  have l := mul_le_mul_of_nonneg_right sqrt_five (show 0 ≤ z by positivity)
  linarith only [xp',hb,l,up,le_mul_of_one_le_left (show 0 ≤ z by positivity) hb,
    le_mul_of_one_le_right (show 0 ≤ b by positivity) hz]

theorem Geometry.pair (h : Geometry S z b) (hx : x ∈ S) (hy : y ∈ S) (he : |e| = 1) :
    |side y*x - e*y| ≤ (16*b) * width z (e*side x) := by
  unfold width
  split
  next hs =>
    have eq : e = side x := by
      simpa only [mul_assoc,side_sq,mul_one,one_mul] using congrArg (· * side x) hs
    rw [eq,show side y*x - side x*y =
      side y*(x-side x*(√5*z))-side x*(y-side y*(√5*z)) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul (side x),side_abs,side_abs,one_mul,one_mul,← div_eq_mul_inv]
    have hb := h.hb
    have hz := h.hz
    linarith only [h.near x hx,h.near y hy,show 0 ≤ b/z by positivity,
      show 4*b/z = 4*(b/z) by ring,show 16*b/z = 16*(b/z) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul e,side_abs,he,one_mul,one_mul]
  linarith only [h.top hx,h.top hy]

end
end MooreGap.Nonlinear
