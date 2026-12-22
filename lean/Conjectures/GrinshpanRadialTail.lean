import Conjectures.GrinshpanRadialShift
import Conjectures.GrinshpanReversion

/-!
# Cutting a normalized radial curve at an intermediate time

For 0 < ρ ≤ 1 the new clock runs from 1−ρ to 1. Precompose each
map with the compositional inverse at the cut, rescale the input by
1/ρ, and multiply by ρ. The resulting curve again satisfies the
direct radial equation. Its derivative here is with respect to the
new radial parameter x in [0,1].
-/

namespace Grinshpan.Flow.Radial
open Finset PowerSeries Filter MeasureTheory Clock
noncomputable section

private abbrev PS := PowerSeries ℂ
variable {G : ℝ → PS} {d : ℝ → ℂ} {ρ x : ℝ} {H : PS}

def cut (G : ℝ → PS) (ρ x : ℝ) : PS :=
  C (ρ:ℂ) * rescale (ρ:ℂ)⁻¹ ((G (Clock.shift ρ x)).subst (rev (G (1-ρ))))

theorem subst_coeff (h₀ : constantCoeff H = 0) (U : PS) (n : ℕ) :
    coeff n (U.subst H) = ∑ i ∈ range (n+1), coeff i U * coeff n (H^i) := by
  rw [← initial_subst h₀,initial_coeff]

theorem cut_coeff (G : ℝ → PS) (ρ x : ℝ) (n : ℕ) :
    coeff n (cut G ρ x) = (ρ:ℂ) * (((ρ:ℂ)⁻¹)^n *
      ∑ i ∈ range (n+1), coeff i (G (Clock.shift ρ x)) * coeff n (rev (G (1-ρ))^i)) := by
  rw [cut,coeff_C_mul,coeff_rescale,subst_coeff (rev_const _)]

private theorem start (h : Direct G d) (hρ : 0 < ρ) (hl : ρ ≤ 1) :
    cut G ρ 0 = X := by
  have hu : 1-ρ ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hl,sub_le_self _ hρ.le⟩
  rw [cut,shift_zero,rev_right (h.const _ hu) (h.linear _ hu),rescale_X,← mul_assoc,
    ← map_mul,mul_inv_cancel₀ (by exact_mod_cast hρ.ne' : (ρ:ℂ) ≠ 0),map_one,one_mul]

private theorem cut_normalized (h : Direct G d) (hρ : 0 < ρ) (hl : ρ ≤ 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    constantCoeff (cut G ρ x) = 0 ∧ coeff 1 (cut G ρ x) = 1 := by
  have hu : 1-ρ ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hl,sub_le_self _ hρ.le⟩
  have hv := shift_mem hρ hl hx
  have hr : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [← coeff_zero_eq_constantCoeff_apply,cut_coeff,cut_coeff]
  simp [sum_range_succ,rev_linear (h.const _ hu) (h.linear _ hu),h.const _ hv,h.linear _ hv,hr]

theorem interval_const {a b : ℝ} (c : ℂ) : AbsolutelyContinuousOnInterval (fun _ => c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

theorem interval_sum {a b : ℝ} {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun x => ∑ i ∈ s, f i x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using interval_const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem cut_ac (h : Direct G d) (hρ : 0 < ρ) (hl : ρ ≤ 1) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun x => coeff n (cut G ρ x)) 0 1 := by
  simp only [cut_coeff]
  exact (interval_const _).smul ((interval_const _).smul (interval_sum _ (fun i x =>
    coeff i (G (Clock.shift ρ x)) * coeff n (rev (G (1-ρ))^i))
    fun i _ => (shift_ac (h.ac i) hρ hl).smul (interval_const _)))

theorem ae_deriv (h : ∀ j, AbsolutelyContinuousOnInterval (fun y => coeff j (G y)) 0 1) :
    ∀ᵐ y ∂volume, y ∈ Set.Ioc (0:ℝ) 1 → ∀ j,
      HasDerivAt (fun t => coeff j (G t)) (coeff j (velocity G y)) y := by
  have he : ∀ᵐ y ∂volume, ∀ j, y ∈ Set.uIcc (0:ℝ) 1 →
      DifferentiableAt ℝ (fun t => coeff j (G t)) y :=
    ae_all_iff.mpr fun j => (h j).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [he] with y hy hx j
  rw [velocity,coeff_mk]
  exact (hy j (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hx.1.le,hx.2⟩)).hasDerivAt

private theorem speed (hd : ∀ j,
    HasDerivAt (fun t => coeff j (G t)) (coeff j (velocity G (Clock.shift ρ x))) (Clock.shift ρ x)) :
    velocity (cut G ρ) x = C (ρ:ℂ)^2 *
      rescale (ρ:ℂ)⁻¹ ((velocity G (Clock.shift ρ x)).subst (rev (G (1-ρ)))) := by
  ext n
  have h₁ : ∀ i : ℕ, HasDerivAt (fun t => coeff i (G (Clock.shift ρ t)) *
      coeff n (rev (G (1-ρ))^i)) ((ρ:ℂ) * coeff i (velocity G (Clock.shift ρ x)) *
        coeff n (rev (G (1-ρ))^i)) x := by
    intro i
    have hu := (hd i).scomp x (shift_deriv ρ x)
    rw [Complex.real_smul] at hu
    exact hu.mul_const _
  have hh := ((HasDerivAt.fun_sum (u := range (n+1)) fun i _ => h₁ i).const_mul
      (((ρ:ℂ)⁻¹)^n)).const_mul (ρ:ℂ)
  rw [velocity,coeff_mk,← map_pow,coeff_C_mul,coeff_rescale,subst_coeff (rev_const _)]
  simp only [cut_coeff]
  rw [hh.deriv]
  simp only [mul_assoc,← mul_sum]
  ring

theorem rescale_constant (a b : ℂ) : rescale a (C b) = C b := by
  ext n
  rw [coeff_rescale,coeff_C]
  split <;> simp_all

private theorem cut_pde {u : ℂ} (hs : velocity (cut G ρ) x = C (ρ:ℂ)^2 *
      rescale (ρ:ℂ)⁻¹ ((velocity G (Clock.shift ρ x)).subst (rev (G (1-ρ)))))
    (hp : (1-C (u*((1-Clock.shift ρ x:ℝ):ℂ))*G (Clock.shift ρ x)) * velocity G (Clock.shift ρ x) =
      -(C (2*u)*G (Clock.shift ρ x)^2)) :
    (1-C (u*((1-x:ℝ):ℂ))*cut G ρ x) * velocity (cut G ρ) x =
      -(C (2*u)*cut G ρ x^2) := by
  let S : PS →ₐ[ℂ] PS := substAlgHom (HasSubst.of_constantCoeff_zero' (rev_const (G (1-ρ))))
  have sc (a : ℂ) : S (C a) = C a := by
    unfold S
    rw [coe_substAlgHom,subst_C]
    rfl
  have sr (U : PS) : S U = U.subst (rev (G (1-ρ))) := by
    unfold S
    rw [coe_substAlgHom]
  have hu := congrArg (fun V => rescale (ρ:ℂ)⁻¹ (S V)) hp
  have he : u*((1-Clock.shift ρ x:ℝ):ℂ) = (u*((1-x:ℝ):ℂ)) * ρ := by
    unfold Clock.shift
    push_cast
    ring
  simp only [map_mul,map_pow,map_one,map_neg,map_sub,sc,rescale_constant,he] at hu
  rw [cut,hs,← sr,← sr,map_mul,map_mul]
  linear_combination C (ρ:ℂ)^2 * hu

theorem Direct.cut (h : Direct G d) (hρ : 0 < ρ) (hl : ρ ≤ 1) :
    Direct (Radial.cut G ρ) (fun x => d (Clock.shift ρ x)) := by
  refine ⟨start h hρ hl,fun _ hx => (cut_normalized h hρ hl hx).1,
    fun _ hx => (cut_normalized h hρ hl hx).2,cut_ac h hρ hl,shift_ae h.unit hρ hl,?_⟩
  filter_upwards [shift_ae h.pde hρ hl,shift_ae (ae_deriv h.ac) hρ hl] with x hp hd hx
  exact cut_pde (speed (hd hx)) (hp hx)

end
end Grinshpan.Flow.Radial
