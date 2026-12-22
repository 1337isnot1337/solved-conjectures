import Conjectures.Erdos1033TwoBlockScalar

/-!
# The sign of the quartic between 1 and 8

The discriminant is the discriminant of the remaining factor multiplied
by its squared value at the removed root.
-/

namespace Erdos1033

private def quartic (a b c e f x : ℝ) :=
  a*x^4 + b*x^3 + c*x^2 + e*x + f

private def cubic (a b c e x : ℝ) :=
  a*x^3 + b*x^2 + c*x + e

private def disc3 (a b c e : ℝ) :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*e - 27*a^2*e^2 + 18*a*b*c*e

private def disc4 (a b c e f : ℝ) :=
    256 * a ^ 3 * f ^ 3 - 192 * a ^ 2 * b * e * f ^ 2 - 128 * a ^ 2 * c ^ 2 * f ^ 2 +
      144 * a ^ 2 * c * e ^ 2 * f - 27 * a ^ 2 * e ^ 4 + 144 * a * b ^ 2 * c * f ^ 2 -
      6 * a * b ^ 2 * e ^ 2 * f - 80 * a * b * c ^ 2 * e * f + 18 * a * b * c * e ^ 3 +
      16 * a * c ^ 4 * f - 4 * a * c ^ 3 * e ^ 2 - 27 * b ^ 4 * f ^ 2 +
      18 * b ^ 3 * c * e * f - 4 * b ^ 3 * e ^ 3 - 4 * b ^ 2 * c ^ 3 * f +
      b ^ 2 * c ^ 2 * e ^ 2

private lemma peel_one (a b c e x : ℝ) :
    disc4 a (b - a*x) (c - b*x) (e - c*x) (-(e*x)) =
      disc3 a b c e * (cubic a b c e x) ^ 2 := by
  unfold disc4 disc3 cubic
  ring

private lemma peel_two (a b c x : ℝ) :
    disc3 a (b - a*x) (c - b*x) (-(c*x)) =
      (b^2 - 4*a*c) * (a*x^2 + b*x + c) ^ 2 := by
  unfold disc3
  ring

private lemma cubic_distinct {a b c e u v w : ℝ} (ha : a ≠ 0)
    (hu : cubic a b c e u = 0) (hv : cubic a b c e v = 0) (hw : cubic a b c e w = 0)
    (huv : u < v) (hvw : v < w) :
    disc3 a b c e ≠ 0 ∧ ∀ x : ℝ, x < u → cubic a b c e x ≠ 0 := by
  let B := b + a*u
  let C := c + B*u
  have he : e = -(C*u) := by
    unfold cubic at hu
    dsimp [C, B]
    linear_combination hu
  have hfac (x : ℝ) : cubic a b c e x = (x-u) * (a*x^2 + B*x + C) := by
    unfold cubic
    rw [he]
    dsimp only [C,B]
    ring
  rw [hfac] at hv hw
  have h1 := (mul_eq_zero.mp hv).resolve_left (sub_pos.mpr huv).ne'
  have h2 := (mul_eq_zero.mp hw).resolve_left (sub_pos.mpr (huv.trans hvw)).ne'
  have hb : B = -a*(v+w) := by
    apply mul_left_cancel₀ (sub_pos.mpr hvw).ne'
    linear_combination h2 - h1
  have hc : C = a*v*w := by rw [hb] at h1; linear_combination h1
  have quad (x : ℝ) : a*x^2 + B*x + C = a*(x-v)*(x-w) := by rw [hb, hc]; ring
  have hne (x : ℝ) (hx : x < v) : a*x^2 + B*x + C ≠ 0 := by
    rw [quad]
    exact mul_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hx.ne)) (sub_ne_zero.mpr (hx.trans hvw).ne)
  constructor
  · have hdisc : disc3 a b c e = (B^2-4*a*C) * (a*u^2+B*u+C)^2 := by
      rw [← peel_two, show B - a*u = b by dsimp [B]; ring, show C - B*u = c by dsimp [C]; ring, ← he]
    rw [hdisc, show B^2-4*a*C = a^2 * (v-w)^2 by rw [hb,hc]; ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ (sub_ne_zero.mpr hvw.ne)))
      (pow_ne_zero _ (hne _ huv))
  · intro x hx
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hx.ne) (hne x (hx.trans huv))

private lemma quartic_distinct {a b c e f u v w x : ℝ} (ha : a ≠ 0)
    (hu : quartic a b c e f u = 0) (hv : quartic a b c e f v = 0)
    (hw : quartic a b c e f w = 0) (hx : quartic a b c e f x = 0)
    (huv : u < v) (hvw : v < w) (hwx : w < x) :
    disc4 a b c e f ≠ 0 := by
  let B := b + a*u
  let C := c + B*u
  let E := e + C*u
  have hf : f = -(E*u) := by
    unfold quartic at hu
    dsimp [E,C,B]
    linear_combination hu
  have hfac (z : ℝ) : quartic a b c e f z = (z-u) * cubic a B C E z := by
    unfold quartic cubic
    rw [hf]
    dsimp only [E,C,B]
    ring
  rw [hfac] at hv hw hx
  have hv' := (mul_eq_zero.mp hv).resolve_left (sub_pos.mpr huv).ne'
  have hw' := (mul_eq_zero.mp hw).resolve_left (sub_pos.mpr (huv.trans hvw)).ne'
  have hx' := (mul_eq_zero.mp hx).resolve_left (sub_pos.mpr (huv.trans (hvw.trans hwx))).ne'
  obtain ⟨h3, hne⟩ := cubic_distinct ha hv' hw' hx' hvw hwx
  have hdisc : disc4 a b c e f = disc3 a B C E * (cubic a B C E u)^2 := by
    rw [← peel_one, show B - a*u = b by dsimp [B]; ring, show C - B*u = c by dsimp [C]; ring,
      show E - C*u = e by dsimp [E]; ring, ← hf]
  rw [hdisc]
  exact mul_ne_zero h3 (pow_ne_zero _ (hne _ huv))

theorem Fquartic_nonpos {r : ℝ} (hr : 1 ≤ r) (h8 : r ≤ 8) :
    Fquartic (delta2 yConst) r ≤ 0 := by
  let d := delta2 yConst
  have hpos : 0 < d := by dsimp [d]; linarith [delta2_yConst_bounds.1]
  have h100 : 0 < Fquartic d 100 := by
    unfold Fquartic
    dsimp only [d]
    nlinarith [delta2_yConst_bounds.1, delta2_yConst_bounds.2]
  have h0 : 0 < Fquartic d 0 := by rw [Fquartic_zero]; norm_num
  have h1 : Fquartic d 1 < 0 := Fquartic_one_neg
  have h8' : Fquartic d 8 < 0 := Fquartic_eight_neg
  have hc : Continuous (Fquartic d) := by unfold Fquartic; fun_prop
  by_contra! hh
  change 0 < Fquartic d r at hh
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo _ _ from ⟨h1,h0⟩)
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Ioo hr hc.continuousOn
    (show 0 ∈ Set.Ioo _ _ from ⟨h1,hh⟩)
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo' h8 hc.continuousOn
    (show 0 ∈ Set.Ioo _ _ from ⟨h8',hh⟩)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo (show (8 : ℝ) ≤ 100 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo _ _ from ⟨h8',h100⟩)
  have hroot (z : ℝ) (hz : Fquartic d z = 0) :
      quartic (q4 d) (q3 d) (q2 d) q1 q0 z = 0 :=
    (Fquartic_coeffs d z).symm.trans hz
  have hd : disc4 (q4 d) (q3 d) (q2 d) q1 q0 = 1024 * d^2 * P yConst :=
    Fquartic_discriminant yConst
  apply quartic_distinct (show q4 d ≠ 0 by unfold q4; positivity)
    (hroot u hu0) (hroot v hv0) (hroot w hw0) (hroot x hx0)
    (hu.2.trans hv.1) (hv.2.trans hw.1) (hw.2.trans hx.1)
  rw [hd, P_yConst, mul_zero]

/-- The analytic inequality for the two sharp coefficients. -/
theorem Qform_nonneg {r : ℝ} (hr : 1 ≤ r) (h8 : r ≤ 8) (z t : ℝ) :
    0 ≤ Qform (delta2 yConst) r z t := by
  have h := Qform_lower_bound (delta2 yConst) r z t hr h8
  have hb := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * r by linarith) (Fquartic_nonpos hr h8)
  exact nonneg_of_mul_nonneg_right ((neg_nonneg.mpr hb).trans h)
    (mul_pos (by norm_num) (detHQ_pos hr h8))

end Erdos1033
