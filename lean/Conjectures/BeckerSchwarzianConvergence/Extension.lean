import Conjectures.BeckerSchwarzianConvergence.Basic
import Conjectures.BeckerSchwarzianConvergence.Quasiconformal
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Becker's question: quasiconformal extensions of the functions `f_n`

In the strip coordinate `ζ = U(z)` the extension of `f_n` uses the piecewise affine map
`L(x + iy) = x + iy + n h(y)`, where `h = 0` for `|y| ≤ π/2`, `h(y) = (y - π/2)/π` for
`π/2 ≤ y ≤ 3π/2` and `h(y + 2π) = h(y) + 1`. As `L(ζ + 2πi) = L(ζ) + ω_n`, the map
`e^ζ ↦ exp (α_n L(ζ))` is well defined on `ℂ \ {0}`. On the second strip it is the composition of
the reflection of the written proof with the reflection `z ↦ 1 / z̄` in the unit circle.
-/

open Filter Topology
open scoped NNReal

namespace BeckerSchwarzianConvergence

noncomputable section

/-! ### The piecewise affine map -/

/-- The `2π`-periodic function that equals `y` for `|y| ≤ π/2` and `π - y` for
`π/2 ≤ y ≤ 3π/2`. -/
def zigzag (y : ℝ) : ℝ := Real.pi / 2 - ‖((y - Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))‖

/-- `h(y) = (y - zigzag y) / (2π)`. -/
def shift (y : ℝ) : ℝ := (y - zigzag y) / (2 * Real.pi)

lemma zigzag_of_abs_le {y : ℝ} (hy : |y| ≤ Real.pi / 2) : zigzag y = y := by
  have h := abs_le.mp hy
  have hp := Real.pi_pos
  have h1 : ‖((y - Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))‖ = |y - Real.pi / 2| := by
    rw [AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne', abs_of_pos Real.two_pi_pos, abs_le]
    constructor <;> linarith
  rw [zigzag, h1, abs_of_nonpos (by linarith)]
  ring

lemma shift_of_abs_le {y : ℝ} (hy : |y| ≤ Real.pi / 2) : shift y = 0 := by
  rw [shift, zigzag_of_abs_le hy, sub_self, zero_div]

lemma shift_add_int (y : ℝ) (k : ℤ) : shift (y + k * (2 * Real.pi)) = shift y + k := by
  have h : zigzag (y + k * (2 * Real.pi)) = zigzag y := by
    rw [zigzag, zigzag, show y + k * (2 * Real.pi) - Real.pi / 2 =
      (y - Real.pi / 2) + k • (2 * Real.pi) by rw [zsmul_eq_mul]; ring, AddCircle.coe_add,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have := Real.pi_pos
  rw [shift, shift, h]
  field_simp
  ring

lemma abs_zigzag_sub_le (y y' : ℝ) : |zigzag y - zigzag y'| ≤ |y - y'| := by
  have h1 := abs_norm_sub_norm_le ((y' - Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
    ((y - Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
  have h2 : ‖((y' - y : ℝ) : AddCircle (2 * Real.pi))‖ ≤ |y' - y| := by
    simpa using QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi)) (m := y' - y)
  rw [← AddCircle.coe_sub, sub_sub_sub_cancel_right] at h1
  rw [zigzag, zigzag, sub_sub_sub_cancel_left, abs_sub_comm y]
  exact h1.trans h2

lemma abs_shift_sub_le (y y' : ℝ) : |shift y - shift y'| ≤ |y - y'| := by
  have h := abs_zigzag_sub_le y y'
  have hp := Real.pi_gt_three
  rw [shift, shift, ← sub_div, abs_div, abs_of_pos Real.two_pi_pos,
    div_le_iff₀ Real.two_pi_pos]
  have h1 : |y - zigzag y - (y' - zigzag y')| ≤ |y - y'| + |zigzag y - zigzag y'| := by
    rw [show y - zigzag y - (y' - zigzag y') = (y - y') - (zigzag y - zigzag y') by ring]
    exact abs_sub _ _
  nlinarith [abs_nonneg (y - y')]

/-- The map `L(x + iy) = x + iy + n h(y)`. -/
def shear (n : ℕ) (ζ : ℂ) : ℂ := ζ + ((n * shift ζ.im : ℝ) : ℂ)

lemma shear_im (n : ℕ) (ζ : ℂ) : (shear n ζ).im = ζ.im := by
  rw [shear, Complex.add_im, Complex.ofReal_im, add_zero]

lemma shear_of_abs_le {n : ℕ} {ζ : ℂ} (h : |ζ.im| ≤ Real.pi / 2) : shear n ζ = ζ := by
  simp [shear, shift_of_abs_le h]

lemma shear_zero (n : ℕ) : shear n 0 = 0 :=
  shear_of_abs_le (by simpa using Real.pi_div_two_pos.le)

lemma shear_injective (n : ℕ) : Function.Injective (shear n) := by
  intro ζ ζ' h
  have h1 : ζ.im = ζ'.im := by rw [← shear_im n ζ, h, shear_im]
  rw [shear, shear, h1] at h
  exact add_right_cancel h

lemma shear_surjective (n : ℕ) : Function.Surjective (shear n) := by
  intro η
  refine ⟨η - ((n * shift η.im : ℝ) : ℂ), ?_⟩
  have h : (η - ((n * shift η.im : ℝ) : ℂ)).im = η.im := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  rw [shear, h, sub_add_cancel]

lemma shear_add_int (n : ℕ) (ζ : ℂ) (k : ℤ) :
    shear n (ζ + k * (2 * Real.pi * Complex.I)) = shear n ζ + k * omega n := by
  have h : (ζ + k * (2 * Real.pi * Complex.I)).im = ζ.im + k * (2 * Real.pi) := by simp
  rw [shear, h, shift_add_int, shear, omega]
  push_cast
  ring

lemma norm_shear_sub (n : ℕ) (ζ ζ' : ℂ) :
    ‖ζ - ζ'‖ ≤ (1 + n) * ‖shear n ζ - shear n ζ'‖ ∧
      ‖shear n ζ - shear n ζ'‖ ≤ (1 + n) * ‖ζ - ζ'‖ := by
  set t : ℝ := n * shift ζ.im - n * shift ζ'.im with ht
  have e : shear n ζ - shear n ζ' = (ζ - ζ') + (t : ℂ) := by
    rw [shear, shear, ht]; push_cast; ring
  have ht' : |t| ≤ n * |ζ.im - ζ'.im| := by
    rw [ht, ← mul_sub, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (abs_shift_sub_le _ _) (Nat.cast_nonneg n)
  have hn : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : |ζ.im - ζ'.im| ≤ ‖ζ - ζ'‖ := by simpa using Complex.abs_im_le_norm (ζ - ζ')
  have h2 : |ζ.im - ζ'.im| ≤ ‖shear n ζ - shear n ζ'‖ := by
    simpa [shear_im] using Complex.abs_im_le_norm (shear n ζ - shear n ζ')
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · have h3 : ‖ζ - ζ'‖ ≤ ‖shear n ζ - shear n ζ'‖ + ‖(t : ℂ)‖ := by
      rw [show ζ - ζ' = (shear n ζ - shear n ζ') - (t : ℂ) by rw [e]; ring]
      exact norm_sub_le _ _
    nlinarith [mul_le_mul_of_nonneg_left h2 hn0]
  · have h3 := norm_add_le (ζ - ζ') (t : ℂ)
    rw [← e] at h3
    nlinarith [mul_le_mul_of_nonneg_left h1 hn0]

lemma powerLike_shear (n : ℕ) (ζ : ℂ) : PowerLike (shear n) ζ 1 ((1 + n) ^ 2) := by
  have hn : (0 : ℝ) < 1 + n := by positivity
  refine ⟨(1 + n : ℝ)⁻¹, inv_pos.mpr hn, Eventually.of_forall fun a => ?_⟩
  have h := norm_shear_sub n a ζ
  rw [Real.rpow_one]
  constructor
  · rw [inv_mul_le_iff₀ hn]; exact h.1
  · rw [show (1 + n : ℝ) ^ 2 * (1 + n : ℝ)⁻¹ = 1 + n by field_simp]; exact h.2

/-! ### The map on the plane minus the origin -/

/-- `w ↦ exp (α_n L(log w))`. -/
def spiral (n : ℕ) (w : ℂ) : ℂ := Complex.exp (alpha n * shear n (Complex.log w))

lemma spiral_exp (n : ℕ) (ζ : ℂ) : spiral n (Complex.exp ζ) = Complex.exp (alpha n * shear n ζ) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (Complex.exp_log (Complex.exp_ne_zero ζ))
  rw [spiral, hk, shear_add_int, mul_add, mul_left_comm, alpha_mul_omega,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma spiral_inj {n : ℕ} {w w' : ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0) (h : spiral n w = spiral n w') :
    w = w' := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  rw [← alpha_mul_omega n, mul_left_comm, ← mul_add] at hk
  have h1 := mul_left_cancel₀ (alpha_ne_zero n) hk
  rw [← shear_add_int] at h1
  rw [← Complex.exp_log hw, shear_injective n h1, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hw']

lemma spiral_one (n : ℕ) : spiral n 1 = 1 := by
  simp [spiral, shear_zero]

lemma spiral_ne_one {n : ℕ} {w : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1) : spiral n w - 1 ≠ 0 := by
  intro h
  exact hw1 (spiral_inj hw one_ne_zero ((sub_eq_zero.mp h).trans (spiral_one n).symm))

lemma exists_spiral_eq (n : ℕ) {v : ℂ} (hv : v ≠ 0) : ∃ w, w ≠ 0 ∧ spiral n w = v := by
  obtain ⟨ζ, hζ⟩ := shear_surjective n (Complex.log v / alpha n)
  refine ⟨Complex.exp ζ, Complex.exp_ne_zero _, ?_⟩
  rw [spiral_exp, hζ, mul_div_cancel₀ _ (alpha_ne_zero n), Complex.exp_log hv]

/-- The constant in the comparison of `|spiral w|` with `|w| ^ Re α_n`. -/
def spiralBound (n : ℕ) : ℝ := Real.exp (‖alpha n‖ * (Real.pi + n * Real.pi))

lemma spiralBound_pos (n : ℕ) : 0 < spiralBound n := Real.exp_pos _

lemma norm_spiral {n : ℕ} {w : ℂ} (hw : w ≠ 0) :
    (spiralBound n)⁻¹ * ‖w‖ ^ (alpha n).re ≤ ‖spiral n w‖ ∧
      ‖spiral n w‖ ≤ spiralBound n * ‖w‖ ^ (alpha n).re := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set ζ := Complex.log w with hζ
  set v : ℂ := ζ.im * Complex.I + ((n * shift ζ.im : ℝ) : ℂ) with hv
  have e : shear n ζ = (ζ.re : ℂ) + v := by
    rw [shear, hv, ← add_assoc, Complex.re_add_im]
  have him : |ζ.im| ≤ Real.pi := by rw [hζ, Complex.log_im]; exact Complex.abs_arg_le_pi w
  have hs0 : shift 0 = 0 := shift_of_abs_le (by simpa using Real.pi_div_two_pos.le)
  have hsh : |shift ζ.im| ≤ Real.pi := by
    have := abs_shift_sub_le ζ.im 0
    rw [hs0, sub_zero, sub_zero] at this
    exact this.trans him
  have hvn : ‖v‖ ≤ Real.pi + n * Real.pi := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa using him
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left hsh (Nat.cast_nonneg n)
  have hb : |(alpha n * v).re| ≤ ‖alpha n‖ * (Real.pi + n * Real.pi) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hvn (norm_nonneg _)
  have hre : (alpha n * shear n ζ).re = Real.log ‖w‖ * (alpha n).re + (alpha n * v).re := by
    rw [e, mul_add, Complex.add_re, Complex.re_mul_ofReal, hζ, Complex.log_re, mul_comm]
  have hb' := abs_le.mp hb
  rw [spiral, Complex.norm_exp, ← hζ, hre, Real.rpow_def_of_pos hw', spiralBound,
    ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  constructor <;> apply Real.exp_le_exp.mpr <;> linarith

/-! ### The extension -/

/-- The extension of `f_n` to the plane. -/
def extension (n : ℕ) (z : ℂ) : ℂ :=
  if z = -1 then -2 * alpha n else 2 * alpha n / (spiral n ((z + 1) / (z - 1)) - 1)

lemma extension_neg_one (n : ℕ) : extension n (-1) = -2 * alpha n := ite_eq_left rfl

lemma extension_of_ne {n : ℕ} {z : ℂ} (hz : z ≠ -1) :
    extension n z = 2 * alpha n / (spiral n ((z + 1) / (z - 1)) - 1) := ite_eq_right hz

lemma extension_one (n : ℕ) : extension n 1 = 0 := by
  rw [extension_of_ne (by norm_num)]
  simp [spiral, shear_zero]

lemma extension_eqOn (n : ℕ) : Set.EqOn (extension n) (approximant n) exterior := by
  intro z hz
  have h1 : z ≠ -1 := fun h => add_one_ne hz (by rw [h]; ring)
  rw [extension_of_ne h1, approximant, spiral]
  change 2 * alpha n / (Complex.exp (alpha n * shear n (stripMap z)) - 1) = _
  rw [shear_of_abs_le (abs_stripMap_im_lt hz).le]

lemma moebius_ne_zero {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) : (z + 1) / (z - 1) ≠ 0 :=
  div_ne_zero (fun h => h2 (eq_neg_of_add_eq_zero_left h)) (sub_ne_zero.mpr h1)

lemma extension_ne_zero {n : ℕ} {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) : extension n z ≠ 0 := by
  rw [extension_of_ne h2]
  exact div_ne_zero (mul_ne_zero two_ne_zero (alpha_ne_zero n))
    (spiral_ne_one (moebius_ne_zero h1 h2) (moebius_ne_one z))

lemma extension_add {n : ℕ} {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) :
    extension n z + 2 * alpha n = 2 * alpha n * spiral n ((z + 1) / (z - 1)) /
      (spiral n ((z + 1) / (z - 1)) - 1) := by
  rw [extension_of_ne h2]
  have := spiral_ne_one (n := n) (moebius_ne_zero h1 h2) (moebius_ne_one z)
  field_simp
  ring

lemma extension_ne_neg {n : ℕ} {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -1) :
    extension n z ≠ -2 * alpha n := by
  intro h
  have h3 := extension_add (n := n) h1 h2
  rw [h, neg_mul, neg_add_cancel] at h3
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (alpha_ne_zero n))
    (Complex.exp_ne_zero _)) (spiral_ne_one (moebius_ne_zero h1 h2) (moebius_ne_one z)) h3.symm

lemma extension_injective (n : ℕ) : Function.Injective (extension n) := by
  have ha : 2 * alpha n ≠ 0 := mul_ne_zero two_ne_zero (alpha_ne_zero n)
  have hneg : -2 * alpha n ≠ 0 := by simpa using alpha_ne_zero n
  intro z w h
  by_cases hz1 : z = 1
  · by_cases hw1 : w = 1
    · rw [hz1, hw1]
    · exfalso
      rw [hz1, extension_one] at h
      by_cases hw2 : w = -1
      · rw [hw2, extension_neg_one] at h
        exact hneg h.symm
      · exact extension_ne_zero hw1 hw2 h.symm
  by_cases hz2 : z = -1
  · by_cases hw2 : w = -1
    · rw [hz2, hw2]
    · exfalso
      rw [hz2, extension_neg_one] at h
      by_cases hw1 : w = 1
      · rw [hw1, extension_one] at h
        exact hneg h
      · exact extension_ne_neg hw1 hw2 h.symm
  by_cases hw1 : w = 1
  · rw [hw1, extension_one] at h
    exact absurd h (extension_ne_zero hz1 hz2)
  by_cases hw2 : w = -1
  · rw [hw2, extension_neg_one] at h
    exact absurd h (extension_ne_neg hz1 hz2)
  have a := moebius_ne_zero hz1 hz2
  have b := moebius_ne_zero hw1 hw2
  rw [extension_of_ne hz2, extension_of_ne hw2, div_eq_div_iff
    (spiral_ne_one a (moebius_ne_one z)) (spiral_ne_one b (moebius_ne_one w))] at h
  have h' := mul_left_cancel₀ ha h
  exact moebius_inj hz1 hw1 (spiral_inj a b (by linear_combination -h'))

lemma extension_surjective (n : ℕ) : Function.Surjective (extension n) := by
  have ha : 2 * alpha n ≠ 0 := mul_ne_zero two_ne_zero (alpha_ne_zero n)
  intro v
  by_cases hv0 : v = 0
  · exact ⟨1, by rw [extension_one, hv0]⟩
  by_cases hv1 : v = -2 * alpha n
  · exact ⟨-1, by rw [extension_neg_one, hv1]⟩
  have hv : 1 + 2 * alpha n / v ≠ 0 := by
    intro h
    apply hv1
    field_simp at h
    linear_combination h
  obtain ⟨w, hw0, hw⟩ := exists_spiral_eq n hv
  have hw1 : w - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, spiral_one] at hw
    exact div_ne_zero ha hv0 (by linear_combination -hw)
  have hz : (w + 1) / (w - 1) ≠ -1 := by
    rw [Ne, div_eq_iff hw1]
    intro h
    exact hw0 (by linear_combination h / 2)
  refine ⟨(w + 1) / (w - 1), ?_⟩
  have e : ((w + 1) / (w - 1) + 1) / ((w + 1) / (w - 1) - 1) = w := by
    rw [div_add_one hw1, div_sub_one hw1, div_div_div_cancel_right₀ hw1]
    ring_nf
  rw [extension_of_ne hz, e, hw, add_sub_cancel_left, div_div_cancel₀ ha]

/-! ### Local estimates -/

/-- The constant for the local distortion of the extension. -/
def distortionConstant (n : ℕ) : ℝ := max (3 * (1 + n) ^ 2 * 3) (12 * spiralBound n ^ 2)

lemma PowerLike.mono {F : ℂ → ℂ} {x : ℂ} {ρ M M' : ℝ} (h : PowerLike F x ρ M) (hM : M ≤ M') :
    PowerLike F x ρ M' := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, h.mono fun a ha => ⟨ha.1, ha.2.trans ?_⟩⟩
  have := Real.rpow_nonneg (norm_nonneg (a - x)) ρ
  gcongr

/-- Away from `±1` the extension is a composition of the shear with conformal maps. -/
lemma powerLike_extension (n : ℕ) {x : ℂ} (h1 : x ≠ 1) (h2 : x ≠ -1) :
    PowerLike (extension n) x 1 (distortionConstant n) := by
  have ha : 2 * alpha n ≠ 0 := mul_ne_zero two_ne_zero (alpha_ne_zero n)
  set w₀ := (x + 1) / (x - 1) with hw₀
  have hw0 : w₀ ≠ 0 := moebius_ne_zero h1 h2
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr h1
  set G : ℂ → ℂ := fun z => Complex.log w₀ + Complex.log ((z + 1) / (z - 1) / w₀) with hG
  have hGx : G x = Complex.log w₀ := by
    simp only [hG]
    rw [← hw₀, div_self hw0, Complex.log_one, add_zero]
  have hGd : HasDerivAt G (((1 * (x - 1) - (x + 1) * 1) / (x - 1) ^ 2 / w₀) / (w₀ / w₀)) x := by
    refine HasDerivAt.const_add _ (HasDerivAt.clog ?_ ?_)
    · exact (((hasDerivAt_id x).add_const 1).div ((hasDerivAt_id x).sub_const 1) hx1).div_const w₀
    · rw [← hw₀, div_self hw0]; exact Complex.one_mem_slitPlane
  have hGd0 : ((1 * (x - 1) - (x + 1) * 1) / (x - 1) ^ 2 / w₀) / (w₀ / w₀) ≠ 0 := by
    refine div_ne_zero (div_ne_zero (div_ne_zero ?_ (pow_ne_zero 2 hx1)) hw0)
      (div_ne_zero hw0 hw0)
    rw [show 1 * (x - 1) - (x + 1) * 1 = -2 by ring]
    norm_num
  set K : ℂ → ℂ := fun η => 2 * alpha n / (Complex.exp (alpha n * η) - 1) with hK
  have hne : Complex.exp (alpha n * shear n (G x)) - 1 ≠ 0 := by
    rw [hGx]
    exact spiral_ne_one hw0 (moebius_ne_one x)
  have hKd := (hasDerivAt_const (shear n (G x)) (2 * alpha n)).div
    ((((hasDerivAt_id (shear n (G x))).const_mul (alpha n)).cexp).sub_const 1) hne
  have hKd0 : (0 * (Complex.exp (alpha n * shear n (G x)) - 1) - 2 * alpha n *
      (Complex.exp (alpha n * shear n (G x)) * (alpha n * 1))) /
      (Complex.exp (alpha n * shear n (G x)) - 1) ^ 2 ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero 2 hne)
    rw [zero_mul, zero_sub, neg_ne_zero, mul_one]
    exact mul_ne_zero ha (mul_ne_zero (Complex.exp_ne_zero _) (alpha_ne_zero n))
  have hKp : PowerLike K (shear n (G x)) 1 3 := powerLike_of_hasDerivAt hKd hKd0
  have hS : PowerLike (fun z => shear n (G z)) x 1 (3 * (1 + n) ^ 2) :=
    (powerLike_shear n (G x)).comp (powerLike_of_hasDerivAt hGd hGd0) (by positivity)
  have hc := PowerLike.comp (F := fun z => shear n (G z)) hKp hS (by norm_num)
  refine (hc.mono (le_max_left _ _)).congr ?_
  filter_upwards [isOpen_ne.mem_nhds h1, isOpen_ne.mem_nhds h2] with z hz1 hz2
  have hz : Complex.exp (G z) = (z + 1) / (z - 1) := by
    simp only [hG]
    rw [Complex.exp_add, Complex.exp_log hw0,
      Complex.exp_log (div_ne_zero (moebius_ne_zero hz1 hz2) hw0), mul_div_cancel₀ _ hw0]
  rw [extension_of_ne hz2, ← hz, spiral_exp]

lemma tendsto_rpow_norm_sub (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun z : ℂ => ‖z - x‖ ^ ρ) (𝓝 x) (𝓝 0) := by
  have h : ContinuousAt (fun z : ℂ => ‖z - x‖ ^ ρ) x :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inr hρ.le)
  simpa [ContinuousAt, Real.zero_rpow hρ.ne'] using h

lemma alpha_re_le_one (n : ℕ) : (alpha n).re ≤ 1 := by
  have := Real.pi_pos
  rw [alpha_re, div_le_one (by positivity)]
  nlinarith [sq_nonneg (n : ℝ)]

/-- For `0 ≤ t ≤ 3` and `0 < ρ ≤ 1` one has `t ^ ρ ≤ 3`. -/
lemma rpow_le_three {t ρ : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 3) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    t ^ ρ ≤ 3 := by
  calc t ^ ρ ≤ 3 ^ ρ := Real.rpow_le_rpow h0 ht hρ.le
    _ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1
    _ = 3 := Real.rpow_one 3

lemma powerLike_extension_one (n : ℕ) :
    PowerLike (extension n) 1 (alpha n).re (distortionConstant n) := by
  have hρ := alpha_re_pos n
  have hρ1 := alpha_re_le_one n
  have hB := spiralBound_pos n
  have hA : 0 < 2 * ‖alpha n‖ := by
    have := norm_pos_iff.mpr (alpha_ne_zero n)
    positivity
  set ρ := (alpha n).re
  set B := spiralBound n with hBdef
  have key : PowerLike (extension n) 1 ρ (12 * B ^ 2) := by
    refine ⟨2 * ‖alpha n‖ / (6 * B), by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) one_pos,
      (tendsto_rpow_norm_sub 1 hρ).eventually_lt_const
        (show (0 : ℝ) < (2 * B)⁻¹ by positivity)] with z hz hsmall
    rw [extension_one, sub_zero]
    by_cases hz1 : z = 1
    · simp [hz1, extension_one, Real.zero_rpow hρ.ne']
    have hz' : ‖z - 1‖ < 1 := by simpa [dist_eq_norm] using hz
    have hs : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
    have hz2 : z ≠ -1 := by rintro rfl; norm_num at hz'
    have hp1 : 1 ≤ ‖z + 1‖ := by
      have := norm_sub_norm_le (2 : ℂ) (1 - z)
      rw [show (2 : ℂ) - (1 - z) = z + 1 by ring, Complex.norm_two, norm_sub_rev] at this
      linarith
    have hp2 : ‖z + 1‖ ≤ 3 := by
      have := norm_add_le (z - 1) 2
      rw [show z - 1 + 2 = z + 1 by ring, Complex.norm_two] at this
      linarith
    have hw := norm_spiral (n := n) (moebius_ne_zero hz1 hz2)
    rw [norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _)] at hw
    set W := spiral n ((z + 1) / (z - 1))
    set s := ‖z - 1‖ ^ ρ with hsdef
    have hspos : 0 < s := Real.rpow_pos_of_pos hs ρ
    have hp1' : 1 ≤ ‖z + 1‖ ^ ρ := Real.one_le_rpow hp1 hρ.le
    have hp2' : ‖z + 1‖ ^ ρ ≤ 3 := rpow_le_three (norm_nonneg _) hp2 hρ hρ1
    have hlow : 1 ≤ ‖W‖ * (B * s) := by
      have h3 : B⁻¹ * (1 / s) ≤ ‖W‖ := le_trans (by gcongr) hw.1
      calc 1 = B⁻¹ * (1 / s) * (B * s) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
    have hup : ‖W‖ * s ≤ 3 * B := by
      have h3 : ‖W‖ ≤ B * (3 / s) := hw.2.trans (by gcongr)
      calc ‖W‖ * s ≤ B * (3 / s) * s := mul_le_mul_of_nonneg_right h3 hspos.le
        _ = 3 * B := by field_simp
    have hBs : B * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsmall.le hB.le
      rwa [show B * (2 * B)⁻¹ = 1 / 2 by field_simp] at this
    have hW2 : 2 ≤ ‖W‖ := by nlinarith [norm_nonneg W]
    have t1 := norm_sub_norm_le W 1
    have t2 := norm_sub_le W 1
    rw [norm_one] at t1 t2
    have hpos : 0 < ‖W - 1‖ := by linarith
    rw [extension_of_ne hz2, norm_div, norm_mul, Complex.norm_two]
    constructor
    · rw [le_div_iff₀ hpos, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : s * ‖W - 1‖ ≤ 6 * B := by nlinarith
      nlinarith
    · rw [div_le_iff₀ hpos]
      have : 1 ≤ 2 * B * s * ‖W - 1‖ := by nlinarith [mul_pos hB hspos]
      calc 2 * ‖alpha n‖ ≤ 2 * ‖alpha n‖ * (2 * B * s * ‖W - 1‖) :=
            le_mul_of_one_le_right hA.le this
        _ = 12 * B ^ 2 * (2 * ‖alpha n‖ / (6 * B)) * s * ‖W - 1‖ := by field_simp; ring
  exact key.mono (le_max_right _ _)

lemma powerLike_extension_neg_one (n : ℕ) :
    PowerLike (extension n) (-1) (alpha n).re (distortionConstant n) := by
  have hρ := alpha_re_pos n
  have hρ1 := alpha_re_le_one n
  have hB := spiralBound_pos n
  have hA : 0 < 2 * ‖alpha n‖ := by
    have := norm_pos_iff.mpr (alpha_ne_zero n)
    positivity
  set ρ := (alpha n).re
  set B := spiralBound n with hBdef
  have key : PowerLike (extension n) (-1) ρ (12 * B ^ 2) := by
    refine ⟨2 * ‖alpha n‖ / (6 * B), by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (-1 : ℂ) one_pos,
      (tendsto_rpow_norm_sub (-1) hρ).eventually_lt_const
        (show (0 : ℝ) < (2 * B)⁻¹ by positivity)] with z hz hsmall
    by_cases hz2 : z = -1
    · simp [hz2, Real.zero_rpow hρ.ne']
    rw [sub_neg_eq_add] at *
    have hz' : ‖z + 1‖ < 1 := by simpa [dist_eq_norm] using hz
    have hs : 0 < ‖z + 1‖ :=
      norm_pos_iff.mpr fun h => hz2 (eq_neg_of_add_eq_zero_left h)
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz'
    have hp1 : 1 ≤ ‖z - 1‖ := by
      have := norm_sub_norm_le (2 : ℂ) (z + 1)
      rw [show (2 : ℂ) - (z + 1) = -(z - 1) by ring, Complex.norm_two, norm_neg] at this
      linarith
    have hp2 : ‖z - 1‖ ≤ 3 := by
      have := norm_sub_le (z + 1) 2
      rw [show z + 1 - 2 = z - 1 by ring, Complex.norm_two] at this
      linarith
    have hw := norm_spiral (n := n) (moebius_ne_zero hz1 hz2)
    rw [norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _)] at hw
    rw [extension_neg_one, neg_mul, sub_neg_eq_add, extension_add hz1 hz2, norm_div, norm_mul,
      norm_mul, Complex.norm_two]
    have hne := spiral_ne_one (n := n) (moebius_ne_zero hz1 hz2) (moebius_ne_one z)
    set W := spiral n ((z + 1) / (z - 1))
    set s := ‖z + 1‖ ^ ρ with hsdef
    have hspos : 0 < s := Real.rpow_pos_of_pos hs ρ
    have hp1' : 1 ≤ ‖z - 1‖ ^ ρ := Real.one_le_rpow hp1 hρ.le
    have hp2' : ‖z - 1‖ ^ ρ ≤ 3 := rpow_le_three (norm_nonneg _) hp2 hρ hρ1
    have hlow : s ≤ 3 * B * ‖W‖ := by
      have h3 : B⁻¹ * (s / 3) ≤ ‖W‖ := le_trans (by gcongr) hw.1
      calc s = 3 * B * (B⁻¹ * (s / 3)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hup : ‖W‖ ≤ B * s := by
      refine hw.2.trans (mul_le_mul_of_nonneg_left ?_ hB.le)
      exact div_le_self hspos.le hp1'
    have hBs : B * s ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hsmall.le hB.le
      rwa [show B * (2 * B)⁻¹ = 1 / 2 by field_simp] at this
    have t1 := norm_sub_norm_le 1 W
    have t2 := norm_sub_le W 1
    rw [norm_one, norm_sub_rev] at t1
    rw [norm_one] at t2
    have hpos : 0 < ‖W - 1‖ := norm_pos_iff.mpr hne
    constructor
    · rw [le_div_iff₀ hpos, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : s * ‖W - 1‖ ≤ 6 * B * ‖W‖ := by nlinarith
      nlinarith
    · rw [div_le_iff₀ hpos]
      have : ‖W‖ ≤ 2 * B * s * ‖W - 1‖ := by nlinarith [mul_pos hB hspos]
      calc 2 * ‖alpha n‖ * ‖W‖ ≤ 2 * ‖alpha n‖ * (2 * B * s * ‖W - 1‖) :=
            mul_le_mul_of_nonneg_left this hA.le
        _ = 12 * B ^ 2 * (2 * ‖alpha n‖ / (6 * B)) * s * ‖W - 1‖ := by field_simp; ring
  exact key.mono (le_max_right _ _)

/-! ### The extension is quasiconformal -/

lemma exists_powerLike_extension (n : ℕ) (x : ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ PowerLike (extension n) x ρ (distortionConstant n) := by
  by_cases h1 : x = 1
  · exact ⟨_, alpha_re_pos n, alpha_re_le_one n, h1 ▸ powerLike_extension_one n⟩
  by_cases h2 : x = -1
  · exact ⟨_, alpha_re_pos n, alpha_re_le_one n, h2 ▸ powerLike_extension_neg_one n⟩
  exact ⟨1, one_pos, le_rfl, powerLike_extension n h1 h2⟩

lemma continuous_extension (n : ℕ) : Continuous (extension n) :=
  continuous_iff_continuousAt.mpr fun x =>
    let ⟨_, h0, _, h⟩ := exists_powerLike_extension n x
    h.continuousAt h0

/-- For large `|z|` the extension satisfies `|z| / 2 ≤ |F(z)| ≤ 2 |z|`. -/
lemma extension_near_infty (n : ℕ) :
    ∃ R > 0, ∀ z, R ≤ ‖z‖ → ‖z‖ ≤ 2 * ‖extension n z‖ ∧ ‖extension n z‖ ≤ 2 * ‖z‖ := by
  obtain ⟨c, hc⟩ := approximant_tendsto n
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hc.norm.eventually_lt_const (lt_add_one ‖c‖)))
  refine ⟨max 2 (max (2 / δ) (2 * (‖c‖ + 1))), by positivity, fun z hz => ?_⟩
  have h1 : 2 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have h2 : 2 / δ ≤ ‖z‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
  have h3 : 2 * (‖c‖ + 1) ≤ ‖z‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hz)
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at h1
  have hzpos : 0 < ‖z‖ := by linarith
  have h4 : dist z⁻¹ 0 < δ := by
    rw [dist_zero_right, norm_inv, inv_lt_comm₀ hzpos hδ]
    rw [div_eq_mul_inv] at h2
    have := inv_pos.mpr hδ
    linarith
  have h5 := h h4 (inv_ne_zero hz0)
  rw [inv_inv, ← extension_eqOn n (show 1 < ‖z‖ by linarith)] at h5
  have h6 := norm_sub_norm_le z (extension n z)
  have h7 := norm_sub_norm_le (extension n z) z
  rw [norm_sub_rev] at h6
  constructor <;> linarith

lemma isHomeomorph_extension (n : ℕ) : IsHomeomorph (extension n) := by
  have hinf : Tendsto (extension n) (cocompact ℂ) (cocompact ℂ) := by
    obtain ⟨R, -, h⟩ := extension_near_infty n
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h1 : Tendsto (fun z : ℂ => ‖z‖ / 2) (Bornology.cobounded ℂ) atTop :=
      tendsto_norm_cobounded_atTop.atTop_div_const two_pos
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop R] with z hz
    linarith [(h z hz).1]
  have hproper : IsProperMap (extension n) :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨continuous_extension n, hinf⟩
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨continuous_extension n, hproper.isClosedMap, extension_injective n, extension_surjective n⟩

/-- The extension is quasiconformal in the plane, and fixing `∞` it is quasiconformal on the
sphere. -/
theorem extension_isQuasiconformal (n : ℕ) :
    IsQuasiconformal dist (extension n) ∧
      IsQuasiconformal chordal (OnePoint.map (extension n)) := by
  have hpos : 0 ≤ distortionConstant n := le_max_of_le_left (by positivity)
  refine isQuasiconformal_of_bounds (isHomeomorph_extension n)
    (H := ⟨4 * distortionConstant n, by positivity⟩) (fun x => ?_) (extension_near_infty n)
  obtain ⟨ρ, h0, h1, h⟩ := exists_powerLike_extension n x
  exact h.locallyDistorted h0 h1 hpos

end

end BeckerSchwarzianConvergence
