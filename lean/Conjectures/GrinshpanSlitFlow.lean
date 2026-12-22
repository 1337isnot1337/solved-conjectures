import Conjectures.GrinshpanLogClock

/-!
# Constructing the logarithmic flow from a radial curve

Write G₁ for the terminal direct map and Hₓ for the compositional
inverse at radial time x. The normalized flow is

  F(t,z) = −ρ G₁(H_{1−ρ}(−z/ρ)),   ρ = exp t.

The cut construction gives exact radial representations at each t ≤ 0.
The transport operator acts as a derivation and kills H_{1−ρ}(−z/ρ).
This proves the direct equation with derivative in t.
-/

namespace Grinshpan.Flow.Radial
open Finset PowerSeries Filter Generating Milin MeasureTheory
open scoped Topology
noncomputable section

variable {G Y : ℝ → Series} {d : ℝ → ℂ} {t : ℝ} {l : ℂ}

private theorem power_ac_log (h : LocallyAC Y) (k : ℕ) :
    LocallyAC (fun t => Y t ^ k) := by
  induction k with
  | zero =>
    intro n x _
    simp only [pow_zero]
    exact interval_const _
  | succ k ih =>
    intro n x hx
    simp only [pow_succ,coeff_mul]
    exact interval_sum _ (fun ij : ℕ × ℕ => fun y =>
      coeff ij.1 (Y y ^ k) * coeff ij.2 (Y y)) fun ij _ =>
        (ih ij.1 x hx).smul (h ij.2 x hx)

private theorem subst_ac (h : LocallyAC Y) (h₀ : ∀ t, constantCoeff (Y t) = 0)
    (U : Series) : LocallyAC (fun t => U.subst (Y t)) := by
  intro n x hx
  simp only [subst_coeff (h₀ _)]
  exact interval_sum _ (fun i y => coeff i U * coeff n (Y y ^ i))
    fun i _ => (interval_const _).smul (power_ac_log h i n x hx)

private theorem stationary_pow (hr : Regular Y t) (he : evolve l t Y = 0) (k : ℕ) :
    evolve l t (fun s => Y s ^ k) = 0 := by
  induction k with
  | zero =>
    simpa only [pow_zero,map_one] using evolve_C (t:=t) (l:=l) 1
  | succ k ih =>
    simp only [pow_succ,evolve_mul (hr.pow k) hr,ih,he,zero_mul,mul_zero,add_zero]

private theorem stationary_initial (hr : Regular Y t) (he : evolve l t Y = 0)
    (U : Series) (k : ℕ) :
    Regular (fun s => initial (Y s) U k) t ∧ evolve l t (fun s => initial (Y s) U k) = 0 := by
  induction k with
  | zero =>
    have h₀ (s : ℝ) : initial (Y s) U 0 = C (coeff 0 U) := by simp [initial]
    simp only [h₀]
    exact ⟨Regular.const _,evolve_C _⟩
  | succ k ih =>
    simp only [initial_next]
    have hd := (Regular.const (t:=t) (C (coeff (k+1) U))).mul (hr.pow (k+1))
    refine ⟨ih.1.add hd,?_⟩
    rw [evolve_add ih.1 hd,evolve_mul (Regular.const _) (hr.pow _),evolve_C,
      stationary_pow hr he,ih.2,zero_mul,mul_zero,add_zero,add_zero]

private theorem stationary_subst (hr : Regular Y t) (he : evolve l t Y = 0)
    (h₀ : ∀ x, constantCoeff (Y x) = 0) (U : Series) :
    evolve l t (fun x => U.subst (Y x)) = 0 := by
  ext n
  have hh : ∀ j ≤ n, ∀ᶠ x in 𝓝 t, coeff j (U.subst (Y x)) = coeff j (initial (Y x) U n) := by
    intro j hj
    filter_upwards with x
    rw [initial_low (h₀ x) hj,initial_subst (h₀ x)]
  rw [evolve_low (g:=fun x => initial (Y x) U n) hh,(stationary_initial hr he U n).2]

private def minusExp (t : ℝ) : Series := C (-(Real.exp t:ℂ))

private theorem minusExp_has (t : ℝ) (n : ℕ) :
    HasDerivAt (fun x => coeff n (minusExp x)) (coeff n (minusExp t)) t := by
  by_cases h : n = 0
  · simpa only [minusExp,coeff_C,ite_eq_left h] using! (Real.hasDerivAt_exp t).ofReal_comp.neg
  simp only [minusExp,coeff_C,ite_eq_right h]
  exact hasDerivAt_const _ _

private theorem minusExp_evolve (l : ℂ) (t : ℝ) :
    evolve l t minusExp = (1+C l*X) * minusExp t := by
  have hv : velocity minusExp t = minusExp t := by
    ext n
    rw [velocity,coeff_mk,(minusExp_has _ _).deriv]
  have hu : euler (minusExp t) = 0 := by
    ext n
    rw [euler,coeff_mk,minusExp,coeff_C,map_zero]
    split <;> simp_all
  rw [evolve,hv,hu,mul_zero,add_zero]

private theorem rescale_subst (U V : Series) (h₀ : constantCoeff V = 0) (a : ℂ) :
    rescale a (U.subst V) = U.subst (rescale a V) := by
  have hv : constantCoeff (rescale a V) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,coeff_zero_eq_constantCoeff_apply,
      h₀,mul_zero]
  ext n
  rw [coeff_rescale,subst_coeff h₀,subst_coeff hv,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_pow,coeff_rescale,mul_left_comm]

def slitFlow (G : ℝ → Series) (t : ℝ) : Series :=
  minusExp t * (G 1).subst (Clock.transport (fun x => rev (G x)) t)

theorem slitFlow_cut (G : ℝ → Series) (t : ℝ) :
    slitFlow G t = reflect (cut G (Real.exp t) 1) := by
  rw [reflect,cut,Clock.shift_one,map_mul,rescale_constant,rescale_rescale,
    rescale_subst _ _ (rev_const _),slitFlow,minusExp,map_neg,neg_mul,Clock.transport,
    Clock.scale_eq,Clock.time,mul_neg_one]

theorem slitFlow_zero (h : Direct G d) : slitFlow G 0 = reflect (G 1) := by
  rw [slitFlow_cut,cut,Clock.shift_one,Real.exp_zero,sub_self,h.inverse.initial,
    X_subst,Complex.ofReal_one,inv_one,map_one,one_mul]
  simp

theorem Direct.flow (h : Direct G d) : DirectFlow (slitFlow G) := by
  let Y := Clock.transport (fun x => rev (G x))
  have h₀ : ∀ t, constantCoeff (Y t) = 0 := Clock.transport_const (fun _ => rev_const _)
  have hy : LocallyAC Y := Clock.transport_ac h.inverse
  have hu := subst_ac hy h₀ (G 1)
  refine ⟨?_,?_,?_⟩
  · intro n x hx
    have hh : AbsolutelyContinuousOnInterval (fun s => -(Real.exp s:ℂ)) x 0 := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      change ContDiffOn ℝ 1 (fun t => -Complex.ofRealCLM (Real.exp t)) _
      fun_prop
    simp only [slitFlow,minusExp,coeff_C_mul]
    exact hh.smul (hu n x hx)
  · intro t ht
    rw [slitFlow_cut]
    exact ⟨fun _ => Radial.cut G (Real.exp t),fun _ x => d (Clock.shift (Real.exp t) x),
      fun _ => h.cut (Real.exp_pos _) (Real.exp_le_one_iff.mpr ht),
      fun _ => tendsto_const_nhds⟩
  filter_upwards [Clock.transport_pde h.inverse,hy.regular,hu.regular] with t hp hr hs ht
  obtain ⟨l,hl,he⟩ := hp ht
  have hb : Regular minusExp t := fun n => (minusExp_has t n).differentiableAt
  refine ⟨l,hl,?_⟩
  change evolve l t (fun x => minusExp x * (G 1).subst (Y x)) =
    (1+C l*X)*(minusExp t * (G 1).subst (Y t))
  rw [evolve_mul hb (hs ht),minusExp_evolve,stationary_subst (hr ht) he h₀,
    mul_zero,add_zero,mul_assoc]

end
end Grinshpan.Flow.Radial
