import Conjectures.GrinshpanRadialTail
import Conjectures.GrinshpanClassical
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic time on an inverse radial chain

For t ≤ 0 put ρ = exp t, x = 1−ρ and A = −1/ρ. The series
Y(t,z) = H(x,Az) satisfies the homogeneous transport equation
(1+dz) ∂ₜ Y + (1−dz) z ∂_z Y = 0 with d evaluated at x.
The velocity of H in the chain equation is its derivative in x.
-/

namespace Grinshpan.Flow.Radial.Clock
open PowerSeries Filter MeasureTheory Generating
noncomputable section

variable {t b : ℝ} {H : ℝ → Series} {d : ℝ → ℂ}

def time (t : ℝ) := 1 - Real.exp t
def scale (t : ℝ) : ℂ := -(Real.exp (-t) : ℂ)
def transport (H : ℝ → Series) (t : ℝ) := rescale (scale t) (H (time t))

theorem scale_eq (t : ℝ) : scale t = -(Real.exp t : ℂ)⁻¹ := by
  rw [scale,Real.exp_neg,Complex.ofReal_inv]

theorem transport_const (h : ∀ x, constantCoeff (H x) = 0) (t : ℝ) :
    constantCoeff (transport H t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,transport,coeff_rescale,
    coeff_zero_eq_constantCoeff_apply,h,mul_zero]

private theorem time_anti : Antitone time :=
  fun _ _ h => sub_le_sub_left (Real.exp_le_exp.mpr h) _

private theorem time_nonneg (ht : t ≤ 0) : 0 ≤ time t :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr ht)

private theorem time_mem (ht : t < 0) : time t ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr ht),sub_le_self _ (Real.exp_pos t).le⟩

private theorem time_ae {P : ℝ → Prop} (hp : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0:ℝ) 1 → P x) :
    ∀ᵐ t ∂volume, t ≤ (0:ℝ) → P (time t) := by
  have hu (n : ℕ) : ∀ᵐ t ∂volume, t ∈ Set.uIcc (-(n:ℝ)) 0 →
      time t ∈ Set.Ioc (0:ℝ) 1 → P (time t) := by
    have hn : -(n:ℝ) ≤ 0 := by simp
    refine Clock.ae hp (f := fun x => Real.log (1-x)) (c:=0) (d:=time (-(n:ℝ))) ?_ ?_ ?_
    · apply ContDiffOn.log (by fun_prop : ContDiffOn ℝ 1 (fun x : ℝ => 1-x) _)
      rw [Set.uIcc_of_le (time_nonneg hn)]
      intro x hx
      exact (sub_pos.mpr (hx.2.trans_lt (sub_lt_self 1 (Real.exp_pos _)))).ne'
    · rw [Set.uIcc_of_le hn,Set.uIcc_of_le (time_nonneg hn)]
      exact fun _ h => ⟨time_nonneg h.2,time_anti h.1⟩
    intro x _
    simp [time]
  have h₀ : ∀ᵐ t ∂volume, t ≠ (0:ℝ) := by simp [ae_iff,measure_singleton]
  filter_upwards [ae_all_iff.mpr hu,h₀] with t ht hn hle
  obtain ⟨n,h⟩ := exists_nat_gt (-t)
  exact ht n (by rw [Set.uIcc_of_le (by simp : -(n:ℝ) ≤ 0)]; exact ⟨by linarith,hle⟩)
    (time_mem (lt_of_le_of_ne hle hn))

theorem transport_ac (h : Chain H d) : LocallyAC (transport H) := by
  intro n b hb
  have hv : Set.MapsTo time (Set.uIcc b 0) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le hb,Set.uIcc_of_le zero_le_one]
    exact fun x hx => ⟨time_nonneg hx.2,sub_le_self _ (Real.exp_pos x).le⟩
  have ht := Clock.ac (h.ac n) (ContDiffOn.absolutelyContinuousOnInterval
    (by unfold time; fun_prop)) (.inr time_anti) hv
  have hs : AbsolutelyContinuousOnInterval (fun t => (scale t)^n) b 0 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    change ContDiffOn ℝ 1 (fun t => (-Complex.ofRealCLM (Real.exp (-t))) ^ n) _
    fun_prop
  simp only [transport,coeff_rescale]
  exact hs.smul ht

private theorem time_deriv (t : ℝ) : HasDerivAt time (-(Real.exp t)) t :=
  (Real.hasDerivAt_exp t).const_sub 1

private theorem scale_deriv (t : ℝ) : HasDerivAt scale (-(scale t)) t := by
  have hh := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).ofReal_comp.neg
  simpa only [scale,Function.comp_apply,mul_neg_one,Complex.ofReal_neg,neg_neg] using! hh

private theorem power_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => scale x ^ n) (-(n:ℂ) * scale t ^ n) t := by
  have hh := (scale_deriv t).pow n
  convert hh using 1
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

private theorem transport_speed (hd : ∀ j,
    HasDerivAt (fun x => coeff j (H x)) (coeff j (velocity H (time t))) (time t)) :
    velocity (transport H) t = -euler (transport H t) -
      C (Real.exp t:ℂ) * rescale (scale t) (velocity H (time t)) := by
  ext n
  have hu := (hd n).scomp t (time_deriv t)
  rw [Complex.real_smul,Complex.ofReal_neg] at hu
  have hv := ((power_deriv n t).mul hu).deriv
  simp only [velocity,coeff_mk,map_sub,map_neg,euler,transport,coeff_C_mul,coeff_rescale]
  simp only [Function.comp_apply,velocity,coeff_mk] at hv
  convert hv using 1
  · rfl
  ring

private theorem transport_eq {l : ℂ}
    (hd : ∀ j, HasDerivAt (fun x => coeff j (H x)) (coeff j (velocity H (time t))) (time t))
    (hp : (1-C (l*((1-time t:ℝ):ℂ))*X)*velocity H (time t) =
      X * C (2*l) * euler (H (time t))) :
    evolve l t (transport H) = 0 := by
  have hu : C (Real.exp t:ℂ) * C (scale t) = -1 := by
    rw [← map_mul,scale_eq,mul_neg,mul_inv_cancel₀ (by exact_mod_cast (Real.exp_pos t).ne'),
      map_neg,map_one]
  have hv : rescale (scale t) (euler (H (time t))) = euler (transport H t) := by
    ext n
    simp only [coeff_rescale,euler,transport,coeff_mk]
    ring
  have hw := congrArg (rescale (scale t)) hp
  simp only [map_mul,map_sub,map_one,rescale_constant,rescale_X,hv,
    show 1-time t = Real.exp t by simp [time],map_ofNat] at hw
  rw [evolve,transport_speed hd]
  linear_combination -C (Real.exp t:ℂ) * hw +
    (-2 * C l * X * euler (transport H t) -
      C (Real.exp t:ℂ) * C l * X * rescale (scale t) (velocity H (time t))) * hu

theorem transport_pde (h : Chain H d) :
    ∀ᵐ t ∂volume, t ≤ (0:ℝ) → ∃ l : ℂ, ‖l‖ = 1 ∧ evolve l t (transport H) = 0 := by
  filter_upwards [time_ae h.pde,time_ae h.unit,time_ae (ae_deriv h.ac)] with t hp hu hd ht
  exact ⟨_,hu ht,transport_eq (hd ht) (hp ht)⟩

end
end Grinshpan.Flow.Radial.Clock
