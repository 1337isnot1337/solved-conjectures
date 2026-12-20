import Conjectures.GrinshpanSquareRoot
import Conjectures.GrinshpanAreaEnergy

/-!
# Two recurrences from the direct radial equation

At a fixed logarithmic time put f = z c² and ch = 1. With
L = (1+λz)∂ₜ + (1−λz) z∂_z one has Lc = λzc and Lh = −λzh.
Writing E = z c' h and Z = (∂ₜc) h, mixed derivatives give
∂ₜE = z Z'. This supplies the normalized logarithmic velocity.
-/

namespace Grinshpan.Flow.Milin
open Finset PowerSeries Filter Generating Radial
open scoped Topology
noncomputable section

variable {c h f : ℝ → Series} {l : ℂ} {t : ℝ}

private theorem cancel {u v a b : Series} (hu : v*u = 1) (he : u*a = u*b) : a = b := by
  have ht := congrArg (v * ·) he
  simpa only [← mul_assoc,hu,one_mul] using ht

private theorem evolve_congr {u v : ℝ → Series} (he : u =ᶠ[𝓝 t] v) :
    evolve l t u = evolve l t v := by
  ext n
  apply evolve_low
  exact fun j _ => he.mono fun _ h => congrArg (coeff j) h

private theorem evolve_root (hc : Regular c t) (hh : Regular h t)
    (hc₂ : ∀ᶠ x in 𝓝 t, X*(c x*c x) = f x) (hch : ∀ᶠ x in 𝓝 t, h x*c x = 1)
    (hd : evolve l t f = (1+C l*X)*f t) :
    evolve l t c = C l*X*c t ∧ evolve l t h = -(C l*X*h t) := by
  have hu := hch.self_of_nhds
  have hv : evolve l t (fun x => X*(c x*c x)) = evolve l t f := evolve_congr hc₂
  rw [evolve_mul (Regular.const _) (hc.mul hc),evolve_X,evolve_mul hc hc,hd,
    ← hc₂.self_of_nhds] at hv
  have htwo : C ((2:ℂ)⁻¹) * 2 = (1:Series) := by
    rw [← map_ofNat C 2,← map_mul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),map_one]
  have h₁ : evolve l t c = C l*X*c t := by
    apply cancel hu
    apply cancel htwo
    apply X_mul_cancel
    linear_combination hv
  have hw : evolve l t (fun x => h x*c x) = evolve l t (fun _ => 1) := evolve_congr hch
  have ha : evolve l t (fun _ => 1) = 0 := by simpa using evolve_C (l := l) (t := t) 1
  rw [evolve_mul hh hc,h₁,ha] at hw
  refine ⟨h₁,cancel hu ?_⟩
  linear_combination hw

private theorem velocity_mul (hc : Regular c t) (hh : Regular h t) :
    velocity (fun x => c x*h x) t = velocity c t*h t+c t*velocity h t := by
  ext n
  rw [velocity,coeff_mk]
  apply HasDerivAt.deriv
  simp only [map_add,coeff_mul,← sum_add_distrib]
  exact HasDerivAt.fun_sum (fun ij _ => (hc.has ij.1).mul (hh.has ij.2))

private theorem mixed (hc : Regular c t) (hh : Regular h t)
    (hch : ∀ᶠ x in 𝓝 t, h x*c x = 1) :
    velocity (fun x => euler (c x) * h x) t = euler (velocity c t * h t) := by
  have he (n : ℕ) : HasDerivAt (fun x => coeff n (euler (c x)))
      (coeff n (euler (velocity c t))) t := by
    simp only [euler,coeff_mk]
    exact (hc.has n).const_mul _
  have h₁ : velocity (fun x => euler (c x)) t = euler (velocity c t) := by
    ext n
    rw [velocity,coeff_mk]
    exact (he n).deriv
  have hv : velocity h t * c t + h t * velocity c t = 0 := by
    rw [← velocity_mul hh hc]
    ext n
    have hf : (fun x => coeff n (h x*c x)) =ᶠ[𝓝 t] (fun _ => coeff n (1:Series)) :=
      hch.mono fun _ he => congrArg (coeff n) he
    rw [velocity,coeff_mk,hf.deriv_eq,deriv_const,map_zero]
  have hu := hch.self_of_nhds
  have hx : euler (h t) * c t + h t * euler (c t) = 0 := by
    rw [← euler_product,hu]
    ext n
    cases n <;> simp [euler]
  rw [velocity_mul (c := fun x => euler (c x)) (fun n => (he n).differentiableAt) hh,
    h₁,euler_product]
  apply cancel hu
  linear_combination euler (c t)*hv - velocity c t*hx

private theorem log_recurrence {E Z : Series} (h₀ : coeff 0 E = 0)
    (hl : ‖l‖ = 1) (he : (1+C l*X)*Z+(1-C l*X)*E = C l*X) :
    Recurrence (fun j => coeff (j+1) E) (fun j => coeff (j+1) Z) l := by
  have eq : Z+E = C l*(X*(1+E-Z)) := by linear_combination he
  have hz : coeff 0 Z = 0 := by
    have hh := congrArg (coeff 0) eq
    simpa only [map_add,h₀,add_zero,coeff_C_mul,coeff_zero_X_mul,mul_zero] using hh
  refine ⟨hl,?_,fun j => ?_⟩
  · have hh := congrArg (coeff (0+1)) eq
    rw [map_add,coeff_C_mul,coeff_succ_X_mul,map_sub,map_add,h₀,hz,coeff_one,
      ite_eq_left rfl,add_zero,sub_zero,mul_one,add_comm] at hh
    exact hh
  · have hh := congrArg (coeff (j+1+1)) eq
    rw [map_add,coeff_C_mul,coeff_succ_X_mul,map_sub,map_add,coeff_one,
      ite_eq_right (by omega : j+1 ≠ 0),zero_add,add_comm] at hh
    exact hh

private theorem inv_recurrence {H V : Series} (h₀ : coeff 0 H = 1)
    (hl : ‖l‖ = 1) (he : (1+C l*X)*V+(1-C l*X)*euler H = -(C l*X*H)) :
    Reciprocal (fun j => coeff (j+1) H) (fun j => coeff (j+1) V) l := by
  have eq : V+euler H = C l*(X*(euler H-V-H)) := by linear_combination he
  have hz : coeff 0 V = 0 := by
    have hh := congrArg (coeff 0) eq
    simpa [euler] using hh
  refine ⟨hl,?_,fun j => ?_⟩
  · have hh := congrArg (coeff (0+1)) eq
    rw [map_add,coeff_C_mul,coeff_succ_X_mul,map_sub,map_sub,euler,coeff_mk,
      coeff_mk,h₀,hz] at hh
    simp only [incoming]
    linear_combination hh
  · have hh := congrArg (coeff (j+1+1)) eq
    rw [map_add,coeff_C_mul,coeff_succ_X_mul,map_sub,map_sub,euler,coeff_mk,coeff_mk] at hh
    simp only [incoming,outgoing]
    push_cast at hh ⊢
    linear_combination hh

/-- The two coefficient systems at a logarithmic time t. -/
theorem root_equations
    (hc : Regular (fun x => root (f x)) t)
    (hh : Regular (fun x => reciprocal (f x)) t)
    (hE : Regular (fun x => logarithm (f x)) t)
    (hn : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1)
    (hl : ‖l‖ = 1) (hd : evolve l t f = (1+C l*X)*f t) :
    (∃ z, Recurrence (logCoeff (f t)) z l ∧ ∀ j,
      HasDerivAt (fun x => logCoeff (f x) j) (((j:ℝ)+1) • z j) t) ∧
    (∃ z, Reciprocal (inverseCoeff (f t)) z l ∧ ∀ j,
      HasDerivAt (fun x => inverseCoeff (f x) j) (z j) t) := by
  have hch : ∀ᶠ x in 𝓝 t, reciprocal (f x)*root (f x) = 1 :=
    hn.mono fun _ h => reciprocal_mul h.1 h.2
  have hsq : ∀ᶠ x in 𝓝 t, X*(root (f x)*root (f x)) = f x := by
    filter_upwards [hn] with x hx
    rw [← sq,root_sq hx.2,X_quotient hx.1]
  obtain ⟨hc',hh'⟩ := evolve_root hc hh hsq hch hd
  let Z := velocity (fun x => root (f x)) t * reciprocal (f t)
  have he : (1+C l*X)*Z+(1-C l*X)*logarithm (f t) = C l*X := by
    rw [evolve] at hc'
    unfold Z logarithm
    linear_combination reciprocal (f t)*hc' + C l*X*hch.self_of_nhds
  obtain ⟨h₀,h₁⟩ := hn.self_of_nhds
  refine ⟨⟨_,log_recurrence (logarithm_zero _) hl he,fun j => ?_⟩,
    ⟨_,inv_recurrence (reciprocal_zero h₀ h₁) hl hh',fun j => hh.has (j+1)⟩⟩
  have hm : velocity (fun x => logarithm (f x)) t = euler Z := mixed hc hh hch
  have hj := hE.has (j+1)
  rw [hm,euler,coeff_mk,Nat.cast_succ] at hj
  rw [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  exact hj

end
end Grinshpan.Flow.Milin
