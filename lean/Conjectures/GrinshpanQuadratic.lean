import Conjectures.GrinshpanRadial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A simultaneous estimate for the two exterior coefficients

For a rotated inverse radial chain write a = Q₁, b = Q₂ and c = Q₃.
At the endpoint a is the second direct coefficient, b = B₁ and
ab − c = B₂ in the expansion of 1/f. The two real comparisons below
give 1 − Re B₁ ≤ 4δ and Re B₂ ≤ δ + 2(1 − Re B₁).
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial MeasureTheory Filter
noncomputable section

def Comparison (a b c : ℂ) :=
  4*a.re - b.re ≤ 7 ∧ (a*b-c).re + 2*b.re + a.re ≤ 4

private theorem phase {u : ℂ} (hu : ‖u‖ = 1) :
    1 - (u^2).re ≤ 4*(1-u.re) ∧
    1 - (u^3).re ≤ (1-u.re) + 2*(1-(u^2).re) := by
  have hs : u.re*u.re + u.im*u.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,hu,one_pow]
  have hr := Complex.re_le_norm u
  rw [hu] at hr
  rw [pow_succ u 2,sq,Complex.mul_re,Complex.mul_re,Complex.mul_re,Complex.mul_im]
  constructor
  · nlinarith only [hs,sq_nonneg (1-u.re)]
  · nlinarith only [hs,congrArg (u.re * ·) hs,
      mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg u.im)]

private theorem first_rate {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ = 1) :
    (4*(2*u) - 2*((1-t:ℝ):ℂ)*u^2).re ≤ 6+2*t := by
  have hh := (phase hu).1
  have hr : 0 ≤ 1-u.re := sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq hu)
  have hs := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht.2)
  have hp := mul_nonneg ht.1.le hr
  generalize (u^2) = v at hs ⊢
  norm_num [Complex.mul_re]
  linarith only [hs,hp]

private theorem second_rate {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1)
    {u a : ℂ} (hu : ‖u‖ = 1) (ha : ‖a‖ ≤ 2*t) :
    (2*((1-t:ℝ):ℂ)*(a*u^2) - 2*((1-t:ℝ):ℂ)^2*u^3 +
      4*((1-t:ℝ):ℂ)*u^2 + 2*u).re ≤ 4+4*t-6*t^2 := by
  have hs := mul_le_mul_of_nonneg_left (phase hu).2 (sq_nonneg (1-t))
  have hr : 0 ≤ 1-u.re := sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq hu)
  have hv : 0 ≤ 1-(u^2).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (by rw [norm_pow,hu,one_pow]))
  have hw : (a*u^2).re ≤ 2*t := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_pow,hu,one_pow,mul_one]
    exact ha
  have h₁ := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht.2)
  have h₂ := mul_nonneg (show 0 ≤ 1-(1-t)^2 by nlinarith [ht.1,ht.2]) hr
  have h₃ := mul_nonneg (show 0 ≤ 1-t-(1-t)^2 by nlinarith [ht.1,ht.2]) hv
  generalize a*u^2 = w at h₁ ⊢
  generalize u^2 = v at hs h₃ ⊢
  generalize u^3 = z at hs ⊢
  rw [sq ((1-t:ℝ):ℂ)]
  norm_num [Complex.mul_re,Complex.mul_im]
  linarith only [h₁,h₂,h₃,hs]

private theorem endpoint {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (h₀ : f 0 = 0)
    (hg : ContDiff ℝ 1 g) (h₁ : g 0 = 0)
    (hd : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0:ℝ) 1 →
      ∃ v y, HasDerivAt f v t ∧ HasDerivAt g y t ∧ v.re ≤ y) :
    (f 1).re ≤ g 1 := by
  let F := g - (Complex.reCLM ∘ f)
  have hh : AbsolutelyContinuousOnInterval F 0 1 :=
    (hg.contDiffOn (s := Set.uIcc 0 1)).absolutelyContinuousOnInterval.sub
      (Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf)
  have he : 0 ≤ F 1 - F 0 := by
    rw [← hh.integral_deriv_eq_sub]
    apply intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    have hn : ∀ᵐ t ∂volume, t ≠ (0:ℝ) := by simp [ae_iff,measure_singleton]
    filter_upwards [hd,hn] with t ht hn h
    obtain ⟨v,y,hv,hy,he⟩ := ht ⟨lt_of_le_of_ne h.1 (Ne.symm hn),h.2⟩
    rw [show deriv F t = _ from
      (hy.sub (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hv)).deriv]
    exact sub_nonneg.mpr he
  simpa [F,h₀,h₁] using he

variable {H : ℝ → PowerSeries ℂ} {d : ℝ → ℂ} {r : ℂ}

private def rotated (H : ℝ → PowerSeries ℂ) (r : ℂ) (j : ℕ) (t : ℝ) :=
  r^j * q H j t

private theorem rotated_zero (h : Chain H d) {j : ℕ} (hj : 0 < j) :
    rotated H r j 0 = 0 := by
  rw [rotated,h.integral _ hj 0 ⟨le_rfl,zero_le_one⟩,intervalIntegral.integral_same,mul_zero]

private theorem constant_ac (z : ℂ) :
    AbsolutelyContinuousOnInterval (fun _ => z) 0 1 :=
  (LipschitzWith.const z).lipschitzOnWith.absolutelyContinuousOnInterval

private theorem rotated_ac (h : Chain H d) (j : ℕ) :
    AbsolutelyContinuousOnInterval (rotated H r j) 0 1 :=
  (constant_ac _).smul (absolutelyContinuous h.ac j)

private theorem rotated_bound (h : Chain H d) (hr : ‖r‖ = 1)
    {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) : ‖rotated H r 1 t‖ ≤ 2*t := by
  rw [rotated,pow_one,norm_mul,hr,one_mul,h.integral 1 zero_lt_one t ⟨ht.1.le,ht.2⟩]
  have hb : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0:ℝ) t → ‖reciprocalRate (q H) d 1 x‖ ≤ 2 := by
    filter_upwards [h.unit] with x hx hxt
    rw [Set.uIoc_of_le ht.1.le] at hxt
    norm_num [reciprocalRate,norm_mul,hx ⟨hxt.1,hxt.2.trans ht.2⟩]
  simpa [abs_of_nonneg ht.1.le] using intervalIntegral.norm_integral_le_of_norm_le_const_ae hb

private theorem rotated_rates (h : Chain H d) (r : ℂ) :
    ∀ᵐ t ∂volume, t ∈ Set.Ioc (0:ℝ) 1 →
      HasDerivAt (rotated H r 1) (2*(r*d t)) t ∧
      HasDerivAt (rotated H r 2) (2*((1-t:ℝ):ℂ)*(r*d t)^2) t ∧
      HasDerivAt (rotated H r 3)
        (2*((1-t:ℝ):ℂ)^2*(r*d t)^3 + 2*(r*d t)*rotated H r 2 t) t := by
  filter_upwards [h.derivative] with t ht hx
  refine ⟨?_,?_,?_⟩
  · convert (ht hx 1 (by decide)).const_mul (r^1) using 1
    · rfl
    norm_num [reciprocalRate]
    ring
  · convert (ht hx 2 (by decide)).const_mul (r^2) using 1
    · rfl
    norm_num [reciprocalRate]
    ring
  · convert (ht hx 3 (by decide)).const_mul (r^3) using 1
    · rfl
    norm_num [reciprocalRate,rotated,show Ico 2 3 = {(2:ℕ)} from Nat.Ico_succ_singleton 2]
    ring

theorem comparison (h : Chain H d) (hr : ‖r‖ = 1) :
    Comparison (r * q H 1 1) (r^2 * q H 2 1) (r^3 * q H 3 1) := by
  let a := rotated H r 1
  let b := rotated H r 2
  let c := rotated H r 3
  have ha : AbsolutelyContinuousOnInterval a 0 1 := rotated_ac h _
  have hb : AbsolutelyContinuousOnInterval b 0 1 := rotated_ac h _
  have hc : AbsolutelyContinuousOnInterval c 0 1 := rotated_ac h _
  have ha₀ : a 0 = 0 := rotated_zero h (by decide)
  have hb₀ : b 0 = 0 := rotated_zero h (by decide)
  have hc₀ : c 0 = 0 := rotated_zero h (by decide)
  have he : a 1 = r * q H 1 1 := by simp [a,rotated]
  rw [← he]
  change Comparison (a 1) (b 1) (c 1)
  constructor
  · have hf : (4*a 1-b 1).re ≤ 6*(1:ℝ)+1^2 := by
      apply endpoint (f := fun x => 4*a x-b x) (g := fun x => 6*x+x^2)
        (((constant_ac _).smul ha).sub hb) (by simp [ha₀,hb₀]) (by fun_prop) (by norm_num)
      filter_upwards [rotated_rates h r,h.unit] with t ht hu hx
      obtain ⟨h₁,h₂,_⟩ := ht hx
      refine ⟨_,6+2*t,((h₁.const_mul 4).sub h₂),?_,first_rate hx ?_⟩
      · convert (((hasDerivAt_id' t).const_mul 6).add ((hasDerivAt_id' t).pow 2)) using 1
        ring
      · rw [norm_mul,hr,hu hx,one_mul]
    norm_num [Complex.mul_re] at hf
    exact sub_le_iff_le_add.mpr hf
  have hf : (a 1*b 1-c 1+2*b 1+a 1).re ≤ 4*(1:ℝ)+2*1^2-2*1^3 := by
    apply endpoint (f := fun x => a x*b x-c x+2*b x+a x) (g := fun x => 4*x+2*x^2-2*x^3)
      ((((ha.smul hb).sub hc).add ((constant_ac _).smul hb)).add ha)
      (by simp [ha₀,hb₀,hc₀]) (by fun_prop) (by norm_num)
    filter_upwards [rotated_rates h r,h.unit] with t ht hu hx
    obtain ⟨h₁,h₂,h₃⟩ := ht hx
    refine ⟨_,4+4*t-6*t^2,(((h₁.mul h₂).sub h₃).add (h₂.const_mul 2)).add h₁,?_,?_⟩
    · have hi := hasDerivAt_id' t
      convert (((hi.const_mul 4).add ((hi.pow 2).const_mul 2)).sub
        ((hi.pow 3).const_mul 2)) using 1
      ring
    have hru : ‖r*d t‖ = 1 := by rw [norm_mul,hr,hu hx,one_mul]
    convert second_rate hx hru (rotated_bound h hr hx) using 2
    ring
  norm_num [Complex.mul_re] at hf
  simpa only [Complex.sub_re,Complex.mul_re] using hf

end
end Grinshpan.Linear
