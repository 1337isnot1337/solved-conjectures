import Conjectures.SphereFiveNoFour
import Conjectures.SphereFiveColouring
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# From quaternions to the round sphere
-/

open MeasureTheory Set Topology Module Metric
open scoped Quaternion

namespace SphereFive

/-- The vector `g i g*` of imaginary quaternions, in coordinates. -/
noncomputable def hopf (g : ℍ[ℝ]) : E3 :=
  !₂[g.re^2+g.imI^2-g.imJ^2-g.imK^2, 2*(g.imI*g.imJ+g.re*g.imK), 2*(g.imI*g.imK-g.re*g.imJ)]

theorem dot3 (x y : E3) : inner ℝ x y = x 0*y 0+x 1*y 1+x 2*y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

theorem hopf_dot (g h : ℍ[ℝ]) : inner ℝ (hopf g) (hopf h) = N₁ (star g*h)-N₂ (star g*h) := by
  rw [dot3]; simp [hopf, N₁, N₂]; ring

theorem norm_hopf (g : ℍ[ℝ]) : ‖hopf g‖ = ‖g‖^2 := by
  have h : ‖hopf g‖^2 = (‖g‖^2)^2 := by
    rw [← real_inner_self_eq_norm_sq, hopf_dot, star_mul_self]
    simp only [N₁, N₂, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

theorem hopf_mul (g : ℍ[ℝ]) (z : ℂ) : hopf (g*z) = Complex.normSq z • hopf g := by
  ext i
  fin_cases i <;> simp [hopf, Complex.normSq_apply] <;> ring

theorem continuous_hopf : Continuous hopf := by
  have a := Quaternion.continuous_re
  have b := Quaternion.continuous_imI
  have c := Quaternion.continuous_imJ
  have d := Quaternion.continuous_imK
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (((a.pow 2).add (b.pow 2)).sub (c.pow 2)).sub (d.pow 2)
  · exact continuous_const.mul ((b.mul c).add (a.mul d))
  · exact continuous_const.mul ((b.mul d).sub (a.mul c))

/-- The point of the unit sphere given by a quaternion. -/
noncomputable def pt (g : ℍ[ℝ]) : E3 := (‖g‖^2)⁻¹ • hopf g

theorem norm_pt {g : ℍ[ℝ]} (hg : g ≠ 0) : ‖pt g‖ = 1 := by
  have : ‖g‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [pt, norm_smul, norm_hopf, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ this]

theorem measurable_pt : Measurable pt :=
  ((continuous_norm.pow 2).measurable.inv).smul continuous_hopf.measurable

theorem pt_mul (g : ℍ[ℝ]) {z : ℂ} (hz : z ≠ 0) : pt (g*z) = pt g := by
  have h : ‖g*(z : ℍ[ℝ])‖^2 = Complex.normSq z*‖g‖^2 := by
    rw [← N_add, N₁_mul, N₂_mul, ← mul_add, N_add]
  have h0 : Complex.normSq z ≠ 0 := Complex.normSq_eq_zero.not.mpr hz
  rw [pt, h, hopf_mul, smul_smul, pt]
  congr 1
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ h0, one_mul]

theorem pt_dot {g h : ℍ[ℝ]} (hg : g ≠ 0) (hh : h ≠ 0) {m : ℝ} (H : Forb m g h) :
    inner ℝ (pt g) (pt h) = (1-m^2)/(1+m^2) := by
  have a : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have b : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have e : N₁ (star g*h)+N₂ (star g*h) = ‖g‖^2*‖h‖^2 := by
    rw [N_add, norm_mul, norm_star, mul_pow]
  unfold Forb at H
  have p : (1:ℝ)+m^2 ≠ 0 := by positivity
  rw [pt, pt, real_inner_smul_left, real_inner_smul_right, hopf_dot]
  rw [H] at e ⊢
  field_simp
  linear_combination (1-m^2)*e

/-- The derivative of the Hopf vector with the real part as fourth coordinate. -/
noncomputable def hopfDeriv (g : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] E3 × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d =>
        (!₂[2*(g.re*d.re+g.imI*d.imI-g.imJ*d.imJ-g.imK*d.imK),
          2*(d.imI*g.imJ+g.imI*d.imJ+d.re*g.imK+g.re*d.imK),
          2*(d.imI*g.imK+g.imI*d.imK-d.re*g.imJ-g.re*d.imJ)], d.re)
      map_add' := fun d e => by
        ext i
        · fin_cases i <;> simp <;> ring
        · simp
      map_smul' := fun r d => by
        ext i
        · fin_cases i <;> simp <;> ring
        · simp }

/-- The coordinates as continuous linear maps. -/
noncomputable def co (i : Fin 4) : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => match i with | 0 => g.re | 1 => g.imI | 2 => g.imJ | 3 => g.imK
      map_add' := fun d e => by fin_cases i <;> simp
      map_smul' := fun r d => by fin_cases i <;> simp }

theorem hopf_hasStrictFDerivAt (g : ℍ[ℝ]) :
    HasStrictFDerivAt (fun g : ℍ[ℝ] => (hopf g, g.re)) (hopfDeriv g) g := by
  have a : HasStrictFDerivAt (fun g : ℍ[ℝ] => g.re) (co 0) g := (co 0).hasStrictFDerivAt
  have b : HasStrictFDerivAt (fun g : ℍ[ℝ] => g.imI) (co 1) g := (co 1).hasStrictFDerivAt
  have c : HasStrictFDerivAt (fun g : ℍ[ℝ] => g.imJ) (co 2) g := (co 2).hasStrictFDerivAt
  have d : HasStrictFDerivAt (fun g : ℍ[ℝ] => g.imK) (co 3) g := (co 3).hasStrictFDerivAt
  have h1 : HasStrictFDerivAt hopf ((ContinuousLinearMap.fst ℝ E3 ℝ).comp (hopfDeriv g)) g := by
    rw [hasStrictFDerivAt_euclidean]
    intro i
    fin_cases i
    · refine ((((a.pow 2).add (b.pow 2)).sub (c.pow 2)).sub (d.pow 2)).congr_fderiv ?_
      ext x; simp [hopfDeriv, co]; ring
    · refine (((b.mul c).add (a.mul d)).const_mul 2).congr_fderiv ?_
      ext x; simp [hopfDeriv, co]; ring
    · refine (((b.mul d).sub (a.mul c)).const_mul 2).congr_fderiv ?_
      ext x; simp [hopfDeriv, co]; ring
  refine (h1.prodMk a).congr_fderiv ?_
  ext x <;> rfl

theorem hopfDeriv_injective {g : ℍ[ℝ]} (hg : g.imI ≠ 0) : Function.Injective (hopfDeriv g) := by
  rw [injective_iff_map_eq_zero]
  intro d h
  have h0 := congrArg Prod.snd h
  have h1 := congrArg (fun x : E3 × ℝ => x.1 0) h
  have h2 := congrArg (fun x : E3 × ℝ => x.1 1) h
  have h3 := congrArg (fun x : E3 × ℝ => x.1 2) h
  simp [hopfDeriv] at h0 h1 h2 h3
  rw [h0] at h1 h2 h3
  have p : 0 < g.re^2+g.imI^2+g.imJ^2+g.imK^2 := by positivity
  have e1 : (g.imI*(g.re^2+g.imI^2+g.imJ^2+g.imK^2))*d.imI = 0 := by
    linear_combination (g.imI^2+g.re^2)*h1+(g.imJ*g.imI+g.imK*g.re)*h2+(g.imK*g.imI-g.imJ*g.re)*h3
  have i0 : d.imI = 0 := (mul_eq_zero.mp e1).resolve_left (mul_ne_zero hg p.ne')
  rw [i0] at h1 h2 h3
  have q : 0 < g.re^2+g.imI^2 := by positivity
  have e2 : (g.re^2+g.imI^2)*d.imJ = 0 := by linear_combination g.imI*h2-g.re*h3
  have e3 : (g.re^2+g.imI^2)*d.imK = 0 := by linear_combination g.re*h2+g.imI*h3
  ext
  · exact h0
  · exact i0
  · exact (mul_eq_zero.mp e2).resolve_left q.ne'
  · exact (mul_eq_zero.mp e3).resolve_left q.ne'

/-- The cone over a null set of the sphere is null. -/
theorem cone_null {N : Set (sphere (0:E3) 1)} (hN : (volume : Measure E3).toSphere N = 0) :
    volume {v : E3 | ∃ x ∈ N, ∃ t > (0:ℝ), v = t • (x:E3)} = 0 := by
  have h1 := (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3))
  have h2 : ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow (finrank ℝ E3-1)))
      (N ×ˢ univ) = 0 := by rw [Measure.prod_prod, hN, zero_mul]
  have h3 := h1.quasiMeasurePreserving.preimage_null h2
  rw [comap_subtype_coe_apply (measurableSet_singleton (0:E3)).compl] at h3
  refine measure_mono_null ?_ h3
  rintro v ⟨x, hx, t, ht, rfl⟩
  have x1 : ‖(x:E3)‖ = 1 := by simp
  have v0 : t • (x:E3) ≠ 0 :=
    smul_ne_zero ht.ne' (norm_ne_zero_iff.mp (by rw [x1]; exact one_ne_zero))
  refine ⟨⟨t • (x:E3), v0⟩, ⟨?_, mem_univ _⟩, rfl⟩
  have : (homeomorphUnitSphereProd E3 ⟨t • (x:E3), v0⟩).1 = x := by
    apply Subtype.ext
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    simp only
    rw [norm_smul, x1, mul_one, Real.norm_of_nonneg ht.le, inv_smul_smul₀ ht.ne']
  rw [this]; exact hx

/-- Null sets of the sphere lift to null sets of quaternions. -/
theorem lift_null {N : Set (sphere (0:E3) 1)} (hN : (volume : Measure E3).toSphere N = 0) :
    volume {g : ℍ[ℝ] | ∃ x ∈ N, pt g = x} = 0 := by
  have hC := cone_null hN
  set C := {v : E3 | ∃ x ∈ N, ∃ t > (0:ℝ), v = t • (x:E3)}
  have h1 : (volume : Measure (E3 × ℝ)) (C ×ˢ univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hC, zero_mul]
  have hd : finrank ℝ ℍ[ℝ] = finrank ℝ (E3 × ℝ) := by
    rw [Quaternion.finrank_eq_four, finrank_prod, finrank_euclideanSpace_fin, finrank_self]
  have hU : IsOpen {g : ℍ[ℝ] | g.imI ≠ 0} :=
    isOpen_ne_fun Quaternion.continuous_imI continuous_const
  have hU0 : volume {g : ℍ[ℝ] | g.imI ≠ 0}ᶜ = 0 := by
    let K : Submodule ℝ ℍ[ℝ] := LinearMap.ker (co 1 : ℍ[ℝ] →ₗ[ℝ] ℝ)
    have hK : K ≠ ⊤ := by
      intro h
      have h2 : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ∈ K := h ▸ Submodule.mem_top
      have h3 : co 1 (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) = 0 := h2
      simp [co] at h3
    refine measure_mono_null (fun g hg => ?_) (Measure.addHaar_submodule volume K hK)
    exact not_not.mp hg
  have hv : (volume : Measure (E3 × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have h2 := null_preimage volume (volume : Measure (E3 × ℝ)) hd (f := fun g => (hopf g, g.re))
    (f' := hopfDeriv) hU hU0 (continuous_hopf.prodMk Quaternion.continuous_re).measurable
    (fun g _ => hopf_hasStrictFDerivAt g) (fun g hg => hopfDeriv_injective hg) h1
  have h3 : volume ({0} : Set ℍ[ℝ]) = 0 := measure_singleton 0
  refine measure_mono_null ?_ (measure_union_null h2 h3)
  rintro g ⟨x, hx, e⟩
  by_cases h0 : g = 0
  · exact Or.inr h0
  · refine Or.inl ⟨⟨x, hx, ‖g‖^2, pow_pos (norm_pos_iff.mpr h0) 2, ?_⟩, mem_univ _⟩
    rw [← e, pt, smul_inv_smul₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))]

end SphereFive
