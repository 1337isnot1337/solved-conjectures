import Conjectures.SphereFiveQuat
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Null sets of the sphere seen along two steps

A null set of quaternions that is invariant under complex factors on the right meets the
two-step surface through any point in a null set of parameters.
-/

open MeasureTheory Set Topology Module
open scoped Quaternion ComplexConjugate

namespace SphereFive

/-- The two complex coordinates of a quaternion, with a rotation applied on the left. -/
noncomputable def join (g : ℍ[ℝ]) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => g*(⟨z.1.re, z.1.im, z.2.re, z.2.im⟩ : ℍ[ℝ])
      map_add' := fun z w => by rw [← mul_add]; rfl
      map_smul' := fun r z => by
        rw [RingHom.id_apply, ← mul_smul_comm]; congr 1; ext <;> simp }

theorem join_apply (g : ℍ[ℝ]) (z : ℂ × ℂ) :
    join g z = g*(⟨z.1.re, z.1.im, z.2.re, z.2.im⟩ : ℍ[ℝ]) := rfl

theorem join_injective {g : ℍ[ℝ]} (hg : g ≠ 0) : Function.Injective (join g) := by
  intro z w h
  have h2 := mul_left_cancel₀ hg (h : g*_ = g*_)
  have a := congrArg QuaternionAlgebra.re h2
  have b := congrArg QuaternionAlgebra.imI h2
  have c := congrArg QuaternionAlgebra.imJ h2
  have d := congrArg QuaternionAlgebra.imK h2
  exact Prod.ext (Complex.ext a b) (Complex.ext c d)

/-- Coordinates of `K t * B * K s * B * w`. -/
noncomputable def stepMap (m : ℝ) (x : (ℝ × ℝ) × ℂ) : ℂ × ℂ :=
  ((1+x.1.1*Complex.I)*x.2*((1-m^2)+(1+m^2)*x.1.2*Complex.I),
    2*m*((1+x.1.1*Complex.I)*conj x.2))

theorem join_stepMap (g : ℍ[ℝ]) (m : ℝ) (x : (ℝ × ℝ) × ℂ) :
    join g (stepMap m x) = g*W m x.1.1 x.1.2*x.2 := by
  rw [join_apply, mul_assoc]
  congr 1
  ext <;> simp [stepMap, W, B, K, sq] <;> ring

/-- The derivative of the two-step map. -/
noncomputable def stepDeriv (m : ℝ) (x : (ℝ × ℝ) × ℂ) : (ℝ × ℝ) × ℂ →L[ℝ] ℂ × ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d =>
        ((d.1.1*Complex.I*x.2+(1+x.1.1*Complex.I)*d.2)*((1-m^2)+(1+m^2)*x.1.2*Complex.I)
          +(1+x.1.1*Complex.I)*x.2*((1+m^2)*d.1.2*Complex.I),
        2*m*(d.1.1*Complex.I*conj x.2+(1+x.1.1*Complex.I)*conj d.2))
      map_add' := fun d e => by ext1 <;> simp <;> ring
      map_smul' := fun r d => by ext1 <;> simp <;> ring }

theorem stepMap_hasStrictFDerivAt (m : ℝ) (x : (ℝ × ℝ) × ℂ) :
    HasStrictFDerivAt (stepMap m) (stepDeriv m x) x := by
  have ht : HasStrictFDerivAt (fun x : (ℝ × ℝ) × ℂ => ((x.1.1 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ))) x :=
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ))).hasStrictFDerivAt
  have hs : HasStrictFDerivAt (fun x : (ℝ × ℝ) × ℂ => ((x.1.2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ))) x :=
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℂ))).hasStrictFDerivAt
  have hw : HasStrictFDerivAt (fun x : (ℝ × ℝ) × ℂ => x.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ) x :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ).hasStrictFDerivAt
  have hc : HasStrictFDerivAt (fun x : (ℝ × ℝ) × ℂ => conj x.2)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ)) x :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℂ)).hasStrictFDerivAt
  have hk := (ht.mul_const Complex.I).const_add (1:ℂ)
  have h1 := (hk.mul hw).mul (((hs.const_mul ((1:ℂ)+m^2)).mul_const Complex.I).const_add
    ((1:ℂ)-m^2))
  have h2 := (hk.mul hc).const_mul ((2:ℂ)*m)
  refine (h1.prodMk h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun d => Prod.ext ?_ ?_
  · simp [stepDeriv]; ring
  · simp only [stepDeriv, ContinuousLinearMap.prod_apply, smul_apply,
      add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply]
    ring

theorem real_parts {p q : ℝ} (h : (p:ℂ)+q*Complex.I = 0) : p = 0 ∧ q = 0 :=
  ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

theorem stepDeriv_injective {m : ℝ} (hm : m ≠ 0) {x : (ℝ × ℝ) × ℂ} (hs : x.1.2 ≠ 0)
    (hw : x.2 ≠ 0) : Function.Injective (stepDeriv m x) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a, b⟩, d⟩ h
  obtain ⟨⟨t, s⟩, w⟩ := x
  simp only at hs hw
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [stepDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  have m0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm
  have h3 : (a:ℂ)*Complex.I*conj w+(1+t*Complex.I)*conj d = 0 :=
    (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero m0)
  have h4 : -((a:ℂ)*Complex.I*w)+(1-t*Complex.I)*d = 0 := by
    have := congrArg conj h3
    simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I, map_one,
      map_zero] at this
    linear_combination this
  have h5 : (w*Complex.I)*((2*a*(1-m^2)+(1+m^2)*(1+t^2)*b : ℝ)
      +(2*a*((1+m^2)*s) : ℝ)*Complex.I) = 0 := by
    push_cast
    linear_combination (1-t*Complex.I)*h1-(1+t*Complex.I)*((1-m^2)+(1+m^2)*s*Complex.I)*h4
      +(1+m^2)*w*Complex.I*t^2*b*Complex.I_sq
  have h6 := (mul_eq_zero.mp h5).resolve_left (mul_ne_zero hw Complex.I_ne_zero)
  obtain ⟨hr, hi⟩ := real_parts h6
  have p : (1:ℝ)+m^2 ≠ 0 := by positivity
  have a0 : a = 0 := by simpa [p, hs] using hi
  subst a0
  have b0 : b = 0 := by
    have q : (1:ℝ)+t^2 ≠ 0 := by positivity
    simpa [p, q] using hr
  subst b0
  have d0 : d = 0 := by
    have q : (1:ℂ)-t*Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this
    simpa [q] using h4
  subst d0
  rfl

theorem continuous_stepMap (m : ℝ) : Continuous (stepMap m) :=
  continuous_iff_continuousAt.mpr fun x => (stepMap_hasStrictFDerivAt m x).continuousAt

/-- Right invariance under nonzero complex factors. -/
def Inv (A : Set ℍ[ℝ]) : Prop := ∀ g ∈ A, ∀ z : ℂ, z ≠ 0 → g*z ∈ A

instance : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

instance : (volume : Measure ((ℝ × ℝ) × ℂ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

theorem null_step {m : ℝ} (hm : m ≠ 0) {g : ℍ[ℝ]} (hg : g ≠ 0) {N : Set ℍ[ℝ]}
    (hN : volume N = 0) : volume (stepMap m ⁻¹' (join g ⁻¹' N)) = 0 := by
  have d1 : finrank ℝ (ℂ × ℂ) = finrank ℝ ℍ[ℝ] := by
    rw [finrank_prod, Complex.finrank_real_complex, Quaternion.finrank_eq_four]
  have d2 : finrank ℝ ((ℝ × ℝ) × ℂ) = finrank ℝ (ℂ × ℂ) := by
    rw [finrank_prod, finrank_prod, finrank_prod, Complex.finrank_real_complex, finrank_self]
  have h1 : volume (join g ⁻¹' N) = 0 :=
    null_preimage volume volume d1 (f' := fun _ => join g) isOpen_univ (by simp)
      (join g).continuous.measurable (fun x _ => (join g).hasStrictFDerivAt)
      (fun _ _ => join_injective hg) hN
  let U : Set ((ℝ × ℝ) × ℂ) := {x | x.1.2 ≠ 0 ∧ x.2 ≠ 0}
  have hU : IsOpen U := (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)
  have hU0 : volume Uᶜ = 0 := by
    have : Uᶜ ⊆ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) ×ˢ (univ : Set ℂ) ∪
        (univ : Set (ℝ × ℝ)) ×ˢ ({0} : Set ℂ) := by
      intro x hx
      by_cases h : x.1.2 = 0
      · exact Or.inl ⟨⟨mem_univ _, h⟩, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, by_contra fun h2 => hx ⟨h, h2⟩⟩
    refine measure_mono_null this (measure_union_null ?_ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
      simp
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  exact null_preimage volume volume d2 (f := stepMap m) (f' := stepDeriv m) hU hU0
    (continuous_stepMap m).measurable (fun x _ => stepMap_hasStrictFDerivAt m x)
    (fun x hx => stepDeriv_injective hm hx.1 hx.2) h1

theorem null_W {m : ℝ} (hm : m ≠ 0) {g : ℍ[ℝ]} (hg : g ≠ 0) {N : Set ℍ[ℝ]} (hN : volume N = 0)
    (hi : Inv N) : volume {x : ℝ × ℝ | g*W m x.1 x.2 ∈ N} = 0 := by
  have h2 := null_step hm hg hN
  have h3 : {x : ℝ × ℝ | g*W m x.1 x.2 ∈ N} ×ˢ ({0}ᶜ : Set ℂ) ⊆ stepMap m ⁻¹' (join g ⁻¹' N) := by
    rintro x ⟨hx, hx2⟩
    rw [mem_preimage, mem_preimage, join_stepMap]
    exact hi _ hx _ hx2
  have h4 := measure_mono_null h3 h2
  rw [Measure.volume_eq_prod, Measure.prod_prod, mul_eq_zero] at h4
  refine h4.resolve_right ?_
  have : (volume ({0}ᶜ : Set ℂ)) = volume (univ : Set ℂ) := by
    rw [← measure_add_measure_compl (measurableSet_singleton (0:ℂ))]; simp
  rw [this]
  exact (NeZero.ne _)

end SphereFive
