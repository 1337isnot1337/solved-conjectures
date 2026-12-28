import Conjectures.DurenTauberianCoefficients.Milin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Growth estimates in the class `S`

The upper bound for the derivative follows from de Branges' theorem. The lower bound at `-1/2`
follows from Koebe's quarter theorem, applied to the composition with a conformal map of the disc
onto the disc without the segment from `-1` to `-1/2`.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter
open scoped Topology
noncomputable section

variable {f : ℂ → ℂ}

/-- A distortion bound with the correct order of growth. -/
theorem IsS.norm_deriv_le (h : IsS f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ 2 / (1 - ‖z‖) ^ 3 := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := ‖z‖)
    (by simpa using hz')).mul_left 2
  rw [show 2 / (1 - ‖z‖) ^ 3 = 2 * (1 / (1 - ‖z‖) ^ (2 + 1)) by ring]
  refine (ser_coef (deriv_differentiableOn h.hol) z hz).norm_le_of_bounded h1 fun n => ?_
  rw [norm_mul, norm_pow, coef_deriv, norm_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by simpa using Complex.norm_natCast (n + 1)
  have h3 : ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 2) * (n + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have h4 := h.norm_coef_le (n + 1)
  rw [h2, h3]
  push_cast at h4
  nlinarith [norm_nonneg (coef f (n + 1)), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **Koebe's quarter theorem.** -/
theorem IsS.quarter (h : IsS f) {w : ℂ} (hw : ∀ z ∈ ball (0 : ℂ) 1, f z ≠ w) : 1 / 4 ≤ ‖w‖ := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hw0 : w ≠ 0 := fun h0 => hw 0 h00 (h.zero.trans h0.symm)
  have hne : ∀ z ∈ ball (0 : ℂ) 1, w - f z ≠ 0 := fun z hz h0 => hw z hz (sub_eq_zero.1 h0).symm
  have hd : DifferentiableOn ℂ (fun z => w - f z) (ball 0 1) := (differentiableOn_const w).sub h.hol
  let G : ℂ → ℂ := fun z => w * f z / (w - f z)
  have hG : IsS G := by
    refine ⟨(h.hol.const_mul w).div hd hne, ?_, by simp [G, h.zero], ?_⟩
    · intro x hx y hy hxy
      have h1 := hne x hx
      have h2 := hne y hy
      simp only [G] at hxy
      rw [div_eq_div_iff h1 h2] at hxy
      refine h.inj hx hy (mul_left_cancel₀ (mul_ne_zero hw0 hw0) ?_)
      linear_combination hxy
    · have h1 := (h.hol.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      rw [h.one] at h1
      have h2 := (h1.const_mul w).div (h1.const_sub w) (hne 0 h00)
      have h3 : deriv G 0 = _ := h2.deriv
      rw [h3, h.zero]
      field_simp
      ring
  have hmul : EqOn (fun z => G z * (w - f z)) (fun z => w * f z) (ball 0 1) := fun z hz => by
    simp only [G]; field_simp [hne z hz]
  have h1 : coef (fun z => G z * (w - f z)) 2 = coef (fun z => w * f z) 2 :=
    congrFun (coef_congr (hG.hol.mul hd) hmul) 2
  have hsub : Ser (fun n => (if n = 0 then w else 0) + -1 * coef f n) (fun z => w - f z) := by
    have hc : Ser (fun n => if n = 0 then w else 0) (fun _ => w) := fun z _ => by
      have h5 := hasSum_single (f := fun n => (if n = 0 then w else 0) * z ^ n) 0
        (fun n hn => by simp [hn])
      rwa [ite_eq_left rfl, pow_zero, mul_one] at h5
    have := hc.add ((ser_coef h.hol).const_mul (-1))
    intro z hz
    simpa [sub_eq_add_neg] using this z hz
  rw [coef_mul hG.hol hd, ← hsub.eq_coef, ← ((ser_coef h.hol).const_mul w).eq_coef] at h1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coef_zero, hG.zero,
    coef_one, hG.one] at h1
  norm_num [coef_one, coef_zero, h.one, h.zero] at h1
  have h2 : 1 / w = coef G 2 - coef f 2 := by
    field_simp
    linear_combination -h1
  have h3 : ‖1 / w‖ ≤ 4 := by
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    have a := hG.norm_coef_le 2
    have b := h.norm_coef_le 2
    norm_num at a b
    linarith
  rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 hw0)] at h3
  linarith

/-! ### A slit map -/

/-- `(1+z)/(1-z)`, which maps the disc onto the right half-plane. -/
private def cay (z : ℂ) : ℂ := (1 + z) / (1 - z)

private theorem cay_re {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (cay z).re := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  have h1 : 1 - z ≠ 0 := fun h => by rw [← sub_eq_zero.1 h] at hz'; simp at hz'
  have h2 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 h1
  have h3 : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hz' two_ne_zero
  rw [cay, Complex.div_re, ← add_div]
  refine div_pos ?_ h2
  rw [Complex.normSq_apply] at h3
  simp
  nlinarith

private def rad (z : ℂ) : ℂ := 1 / 9 + 8 / 9 * cay z ^ 2

private theorem rad_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : rad z ∈ Complex.slitPlane := by
  have h := cay_re hz
  rw [Complex.mem_slitPlane_iff]
  have hre : (rad z).re = 1 / 9 + 8 / 9 * ((cay z).re ^ 2 - (cay z).im ^ 2) := by
    simp [rad, pow_two]
  have him : (rad z).im = 16 / 9 * ((cay z).re * (cay z).im) := by
    simp [rad, pow_two]; ring
  by_cases h0 : (cay z).im = 0
  · left; rw [hre, h0]; nlinarith [pow_pos h 2]
  · right; rw [him]; exact mul_ne_zero (by norm_num) (mul_ne_zero h.ne' h0)

private def rt (z : ℂ) : ℂ := Complex.exp (Complex.log (rad z) / 2)

private theorem rt_sq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : rt z ^ 2 = rad z := by
  rw [rt, ← Complex.exp_nat_mul]
  rw [show ((2 : ℕ) : ℂ) * (Complex.log (rad z) / 2) = Complex.log (rad z) by push_cast; ring]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (rad_mem hz))

private theorem rt_re {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < (rt z).re := by
  have h1 := Complex.neg_pi_lt_arg (rad z)
  have h2 := Complex.mem_slitPlane_iff_arg.1 (rad_mem hz)
  have h3 : Complex.arg (rad z) < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) h2.1
  rw [rt, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have : (Complex.log (rad z) / 2).im = Complex.arg (rad z) / 2 := by
    simp [Complex.log_im]
  rw [this]
  constructor <;> linarith

private def slit (z : ℂ) : ℂ := (rt z - 1) / (rt z + 1)

private theorem rt_add_ne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : rt z + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith [rt_re hz]

private theorem slit_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : slit z ∈ ball (0 : ℂ) 1 := by
  have h1 := rt_add_ne hz
  have h2 := rt_re hz
  rw [mem_ball_zero_iff, slit, norm_div, div_lt_one (norm_pos_iff.2 h1)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

private theorem cay_eq {x y : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1)
    (h : cay x = cay y) : x = y := by
  have h1 : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → 1 - z ≠ 0 := fun {z} hz h => by
    rw [← sub_eq_zero.1 h] at hz; simp at hz
  rw [cay, cay, div_eq_div_iff (h1 hx) (h1 hy)] at h
  linear_combination h / 2

private theorem eq_of_pow {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (h : a ^ 2 = b ^ 2) :
    a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h
  · rw [h] at ha; simp at ha; linarith

private theorem slit_inj : InjOn slit (ball 0 1) := by
  intro x hx y hy h
  have h1 : rt x = rt y := by
    rw [slit, slit, div_eq_div_iff (rt_add_ne hx) (rt_add_ne hy)] at h
    linear_combination h / 2
  have h2 : rad x = rad y := by rw [← rt_sq hx, ← rt_sq hy, h1]
  refine cay_eq hx hy (eq_of_pow (cay_re hx) (cay_re hy) ?_)
  rw [rad, rad] at h2
  linear_combination 9 / 8 * h2

private theorem slit_ne {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : slit z ≠ -1 / 2 := by
  intro h
  rw [slit, div_eq_iff (rt_add_ne hz)] at h
  have h1 : rt z = 1 / 3 := by linear_combination 2 / 3 * h
  have h2 := rt_sq hz
  rw [h1, rad] at h2
  have h3 : cay z ^ 2 = 0 := by linear_combination -9 / 8 * h2
  have h4 := cay_re hz
  rw [pow_eq_zero_iff two_ne_zero] at h3
  rw [h3] at h4; simp at h4

private theorem slit_deriv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt slit (2 / (rt z + 1) ^ 2 * (rt z * (8 / 9 * (2 * cay z * (2 / (1 - z) ^ 2)) /
      rad z / 2))) z := by
  have h1 : 1 - z ≠ 0 := fun h => by rw [← sub_eq_zero.1 h] at hz; simp at hz
  have hc : HasDerivAt cay (2 / (1 - z) ^ 2) z := by
    have := ((hasDerivAt_id' z).const_add 1).div ((hasDerivAt_id' z).const_sub 1) h1
    refine HasDerivAt.congr_deriv (f := cay) this ?_
    field_simp; ring
  have hr : HasDerivAt rad (8 / 9 * (2 * cay z * (2 / (1 - z) ^ 2))) z := by
    have := ((hc.pow 2).const_mul (8 / 9 : ℂ)).const_add (1 / 9 : ℂ)
    refine HasDerivAt.congr_deriv (f := rad) this ?_
    simp
  have hs : HasDerivAt rt (rt z * (8 / 9 * (2 * cay z * (2 / (1 - z) ^ 2)) / rad z / 2)) z :=
    ((hr.clog (rad_mem hz)).div_const 2).cexp
  have := (hs.sub_const 1).div (hs.add_const 1) (rt_add_ne hz)
  refine HasDerivAt.congr_deriv (f := slit) this ?_
  have := rt_add_ne hz
  field_simp
  ring

/-- The lower bound of the growth theorem at the point `-1/2`. -/
theorem IsS.norm_neg_half (h : IsS f) : 2 / 9 ≤ ‖f (-1 / 2)‖ := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsd : DifferentiableOn ℂ slit (ball 0 1) := fun z hz =>
    (slit_deriv hz).differentiableAt.differentiableWithinAt
  have hr0 : rad 0 = 1 := by norm_num [rad, cay]
  have hs0 : rt 0 = 1 := by simp [rt, hr0]
  have hsl0 : slit 0 = 0 := by simp [slit, hs0]
  have hS : IsS (fun z => 9 / 8 * f (slit z)) := by
    refine ⟨(h.hol.comp hsd fun z hz => slit_mem hz).const_mul _, ?_, by simp [hsl0, h.zero], ?_⟩
    · intro x hx y hy hxy
      exact slit_inj hx hy (h.inj (slit_mem hx) (slit_mem hy)
        (mul_left_cancel₀ (by norm_num) hxy))
    · have h1 := (h.hol.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      rw [h.one, ← hsl0] at h1
      have h2 := (h1.comp 0 (slit_deriv h00)).const_mul (9 / 8 : ℂ)
      have h3 := h2.deriv
      simp only [Function.comp_def] at h3
      rw [h3, hr0, hs0]
      norm_num [cay]
  have hm : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
  have := hS.quarter (w := 9 / 8 * f (-1 / 2)) fun z hz he =>
    slit_ne hz (h.inj (slit_mem hz) hm (mul_left_cancel₀ (by norm_num) he))
  rw [norm_mul] at this
  norm_num at this ⊢
  linarith

end
end DurenTauberianCoefficients
