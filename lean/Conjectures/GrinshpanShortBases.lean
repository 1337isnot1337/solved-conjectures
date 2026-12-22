import Conjectures.GrinshpanSmallIndices
import Conjectures.GrinshpanQuadratic

/-!
# Quadratic and cubic base coefficients

Reciprocal transport gives the real-part estimate after any rotation,
including at a limit of direct chains. The first two terms in the area
inequality control the squared modulus of B₂. Together they bound
|a₂³+B₂| by 8, enough for both small-index calculations.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin Filter
noncomputable section

variable {f : Series} {G : ℕ → ℝ → Series} {d : ℕ → ℝ → ℂ} {r : ℂ}

def RealBounds (f : Series) (r : ℂ) :=
  4*(r*coeff 2 f).re - (r^2*first f).re ≤ 7 ∧
  (r^3*secondTerm f).re + 2*(r^2*first f).re + (r*coeff 2 f).re ≤ 4

private theorem low_recip (h : coeff 1 f = 1) :
    recip f 1 = coeff 2 f ∧ recip f 2 = coeff 3 f - coeff 2 f ^ 2 ∧
      recip f 1 * recip f 2 - recip f 3 =
        3*coeff 2 f * coeff 3 f - 2*coeff 2 f ^ 3 - coeff 4 f := by
  have h₁ : recip f 1 = coeff 2 f := by
    rw [recip.eq_1 f 1]
    simp [Radial.zero h]
  have h₂ : recip f 2 = coeff 3 f - coeff 2 f ^ 2 := by
    rw [recip.eq_1 f 2]
    norm_num [Fin.sum_univ_succ,Radial.zero h,h₁,sq]
  refine ⟨h₁,h₂,?_⟩
  rw [recip.eq_1 f 3]
  norm_num [Fin.sum_univ_succ,Radial.zero h,h₁,h₂]
  ring

private theorem direct_real {F : ℝ → Series} {l : ℝ → ℂ} (h : Direct F l) (hr : ‖r‖ = 1) :
    RealBounds (reflect (F 1)) r := by
  have h₀ := h.const 1 ⟨zero_le_one,le_rfl⟩
  have h₁ := h.linear 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨hu,hv,hw⟩ := low_recip (rev_linear h₀ h₁)
  have ha : recip (rev (F 1)) 1 = coeff 2 (reflect (F 1)) := by
    rw [hu,rev_quadratic h₀ h₁,coeff_reflect]
    simp
  have hb : recip (rev (F 1)) 2 = first (reflect (F 1)) := by
    rw [hv,rev_three h₀ h₁,rev_quadratic h₀ h₁]
    norm_num [first,coeff_reflect]
  have hc : r * recip (rev (F 1)) 1 * (r^2 * recip (rev (F 1)) 2) -
      r^3 * recip (rev (F 1)) 3 = r^3 * secondTerm (reflect (F 1)) := by
    rw [show ∀ a b c : ℂ, r*a*(r^2*b)-r^3*c = r^3*(a*b-c) by intros; ring,
      hw,rev_quadratic h₀ h₁,rev_three h₀ h₁,rev_four h₀ h₁]
    congr 1
    norm_num [secondTerm,first,coeff_reflect]
    ring
  have he := comparison h.inverse hr
  unfold Comparison q at he
  rw [hc,ha,hb] at he
  exact he

theorem real_bounds (h : Approximates G d f) (hr : ‖r‖ = 1) : RealBounds f r := by
  have ha := h.terminal 2
  have hb := (ha.pow 2).sub (h.terminal 3)
  have hc := ((ha.pow 3).sub ((ha.const_mul 2).mul hb)).sub (h.terminal 4)
  have hu := Complex.continuous_re.continuousAt.tendsto.comp (ha.const_mul r)
  have hv := Complex.continuous_re.continuousAt.tendsto.comp (hb.const_mul (r^2))
  have hw := Complex.continuous_re.continuousAt.tendsto.comp (hc.const_mul (r^3))
  exact ⟨le_of_tendsto' ((hu.const_mul 4).sub hv) fun i => (direct_real (h.direct i) hr).1,
    le_of_tendsto' ((hw.add (hv.const_mul 2)).add hu) fun i =>
      (direct_real (h.direct i) hr).2⟩

theorem normalize (a : ℂ) : ∃ r : ℂ, ‖r‖ = 1 ∧ r*a = (‖a‖:ℂ) := by
  by_cases h : a = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  refine ⟨(‖a‖:ℂ)/a,?_,div_mul_cancel₀ _ h⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

private theorem second_equation (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    secondTerm f = 2 * (coeff 1 (Milin.tail f) - coeff 2 f / 2 * coeff 0 (Milin.tail f)) := by
  have he : reciprocal f ^ 2 = 1 - J f := by
    calc
      _ = (1-J f)*(reciprocal f * root f) := by rw [reciprocal]; ring
      _ = _ := by rw [reciprocal_mul h₀ h₁,mul_one]
  have h := congrArg (coeff 3) he
  have hi : coeff 1 (reciprocal f) = -coeff 2 f / 2 := reciprocal_one h₀ h₁
  norm_num [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,reciprocal_zero h₀ h₁,hi,coeff_J] at h
  obtain ⟨hx,hy,hz⟩ := low_recip h₁
  rw [hx,hy] at hz
  norm_num [Milin.tail,inverseCoeff,secondTerm,first]
  linear_combination -h - hz

theorem second_norm (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1)
    (ha : Root.Area (coeff 2 f / 2) (Milin.tail f)) :
    ‖secondTerm f‖ ^ 2 ≤ 4 * (2 - ‖coeff 2 f‖) := by
  have he := ha 2
  norm_num [sum_range_succ,norm_div] at he
  rw [← coeff_zero_eq_constantCoeff_apply] at he
  have hx := norm_nonneg (coeff 0 (Milin.tail f))
  have hy := norm_nonneg (coeff 1 (Milin.tail f))
  have hm : ‖coeff 2 f / 2‖ ≤ 1 := by
    norm_num [norm_div]
    nlinarith [sq_nonneg ‖coeff 0 (Milin.tail f)‖,sq_nonneg ‖coeff 1 (Milin.tail f)‖]
  rw [second_equation h₀ h₁,norm_mul,Complex.norm_ofNat]
  have hb := norm_sub_le (coeff 1 (Milin.tail f)) (coeff 2 f / 2 * coeff 0 (Milin.tail f))
  rw [norm_mul] at hb
  have hc := hb.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hm hx).trans_eq (one_mul _)))
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hc (by norm_num)) 2).trans ?_
  nlinarith only [he,sq_nonneg (2-‖coeff 2 f‖),
    sq_nonneg (‖coeff 0 (Milin.tail f)‖ - ‖coeff 1 (Milin.tail f)‖),sq_nonneg ‖coeff 0 (Milin.tail f)‖,
    sq_nonneg ‖coeff 1 (Milin.tail f)‖]

private theorem scalar {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 2) :
    x^6 + (18*x^3+4)*(2-x) ≤ 64 := by
  have h : 0 ≤ 28 + 16*x + 8*x^2 - 14*x^3 + 2*x^4 + x^5 := by
    rcases le_total x 1 with h|h
    · nlinarith only [pow_le_pow_left₀ hx h 3,hx,sq_nonneg x,
        show 0 ≤ x^4 by positivity,show 0 ≤ x^5 by positivity]
    nlinarith only [pow_le_pow_left₀ hx hy 3,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy 2) hx,
      mul_le_mul_of_nonneg_left hy (sq_nonneg x),
      mul_le_mul_of_nonneg_left h (show 0 ≤ x^3 by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h 2) (show 0 ≤ x^3 by positivity),
      show 0 ≤ x^3 by positivity]
  linarith only [mul_nonneg (sub_nonneg.mpr hy) h]

private theorem norm_cube {a b : ℂ} (hr : ‖r‖ = 1) (he : r*a = (‖a‖:ℂ))
    (ha : ‖a‖ ≤ 2) (hu : (r^3*b).re ≤ 9*(2-‖a‖)) (hb : ‖b‖^2 ≤ 4*(2-‖a‖)) :
    ‖a^3+b‖ ≤ 8 := by
  have hn : ‖r^3*b‖^2 = ‖b‖^2 := by rw [norm_mul,norm_pow,hr,one_pow,one_mul]
  have hs : ‖a^3+b‖^2 = ‖a‖^6 + 2*‖a‖^3*(r^3*b).re + ‖b‖^2 := by
    rw [← hn,← one_mul ‖a^3+b‖,← show ‖r^3‖ = 1 by rw [norm_pow,hr,one_pow],
      ← norm_mul,mul_add,← mul_pow,he]
    generalize r^3*b = c
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      ← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have h := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*‖a‖^3 by positivity)
  nlinarith only [scalar (norm_nonneg _) ha,hs,h,hb,norm_nonneg (a^3+b)]

theorem cube (h : Approximates G d f) (hf : Major f koebe)
    (ha : Root.Area (coeff 2 f / 2) (Milin.tail f)) :
    ‖coeff 2 f ^ 3 + secondTerm f‖ ≤ 8 := by
  obtain ⟨r,hr,he⟩ := normalize (coeff 2 f)
  obtain ⟨hl,hu⟩ := real_bounds h hr
  rw [he,Complex.ofReal_re] at hl hu
  exact norm_cube hr he (by simpa using direct_bound hf 2) (by linarith only [hl,hu])
    (second_norm h.normalized.1 h.normalized.2 ha)

theorem direct_major {F : ℝ → Series} (h : DirectFlow F) : Major (F 0) koebe := by
  have hz := major_X.mul (h.logFlow.major le_rfl)
  rw [X_quotient (h.normalized le_rfl).1] at hz
  exact hz

theorem small_bases {F : ℝ → Series} (h : DirectFlow F) :
    (Bound (F 0) 2 3 ∧ Bound (F 0) 3 4) ∧ (Bound (F 0) 2 4 ∧ Bound (F 0) 3 5) := by
  obtain ⟨_,_,ha⟩ := h.approx 0 le_rfl
  have hf := direct_major h
  exact ⟨early ha hf,next_indices ha hf (cube ha hf (h.estimates le_rfl).area)⟩

end
end Grinshpan.Linear
