import Mathlib.Analysis.InnerProductSpace.Spectrum
import Conjectures.BukhZeroSumSphere.Gauss
import Conjectures.BukhZeroSumSphere.Spectral

/-!
# Harmonics of degree two

An element of degree two is a trace-free quadratic form, which is diagonal in an orthonormal basis.
Its exponential moment on the scale of its norm is bounded by an absolute constant.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A diagonal quadratic form. -/
def quad {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ) : C(E, ℝ) :=
  ⟨fun x => ∑ i, c i * ⟪b i, x⟫ ^ 2, by fun_prop⟩

/-- A polynomial function of degree at most two. -/
def poly : (E →L[ℝ] E) × E × ℝ →ₗ[ℝ] C(E, ℝ) where
  toFun p := ⟨fun x => ⟪p.1 x, x⟫ + ⟪p.2.1, x⟫ + p.2.2, by fun_prop⟩
  map_add' p q := by ext x; simp [inner_add_left]; ring
  map_smul' r p := by ext x; simp [inner_smul_left]; ring

theorem exists_diag (T : E →L[ℝ] E) : ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (c : Fin (finrank ℝ E) → ℝ), ∀ x, ⟪T x, x⟫ = ∑ i, c i * ⟪b i, x⟫ ^ 2 := by
  let S : E →ₗ[ℝ] E := (1 / 2 : ℝ) • (T + ContinuousLinearMap.adjoint T : E →L[ℝ] E).toLinearMap
  have hSx (x y : E) : ⟪S x, y⟫ = 1 / 2 * (⟪T x, y⟫ + ⟪x, T y⟫) := by
    change ⟪(1 / 2 : ℝ) • (T x + ContinuousLinearMap.adjoint T x), y⟫ = _
    rw [inner_smul_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
    simp
  have hS : S.IsSymmetric := fun x y => by
    rw [hSx, real_inner_comm (S y) x, hSx, real_inner_comm x (T y), real_inner_comm (T x) y]
    ring
  refine ⟨hS.eigenvectorBasis rfl, hS.eigenvalues rfl, fun x => ?_⟩
  have h1 : ⟪T x, x⟫ = ⟪S x, x⟫ := by rw [hSx, real_inner_comm (T x) x]; ring
  rw [h1, ← (hS.eigenvectorBasis rfl).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS, hS.apply_eigenvectorBasis, inner_smul_right, real_inner_comm]
  simp; ring

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem V_three_le : V E 3 ≤ LinearMap.range ((cL E).comp poly) := by
  refine V_le (Submodule.closed_of_finiteDimensional _) fun i hi a => ?_
  interval_cases i
  · exact ⟨(0, 0, 1), congrArg (cL E) (by ext x; simp [poly])⟩
  · exact ⟨(0, a, 0), congrArg (cL E) (by ext x; simp [poly])⟩
  · refine ⟨((innerSL ℝ a).smulRight a, 0, 0), congrArg (cL E) ?_⟩
    ext x; simp [poly, inner_smul_left]; ring

theorem integral_quad (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (c : Fin (finrank ℝ E) → ℝ) : ∫ x, quad b c x ∂sph E = (∑ i, c i) / finrank ℝ E := by
  simp only [quad, ContinuousMap.coe_mk]
  rw [integral_finsetSum _ fun i _ => integrable_of_continuous (by fun_prop), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_inner_pow, b.orthonormal.1]
  simp [mom, div_eq_mul_inv]

/-- An element of degree two is a trace-free diagonal quadratic form. -/
theorem exists_quad {Q : L2 E} (h1 : Q ∈ V E 3) (h2 : ∀ u ∈ V E 2, ⟪u, Q⟫ = 0) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (c : Fin (finrank ℝ E) → ℝ),
      ∑ i, c i = 0 ∧ Q = cL E (quad b c) := by
  obtain ⟨⟨T, a, r⟩, hT⟩ := V_three_le h1
  obtain ⟨b, c, hb⟩ := exists_diag T
  have hN : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have hT' : Q = cL E (poly (T, a, r)) := hT.symm
  -- the linear part vanishes
  have ha : a = 0 := by
    have h3 := h2 _ (pow_mem_V (show 1 < 2 by norm_num) a)
    rw [hT', inner_cL] at h3
    have h4 : ∀ x : E, (lin a ^ 1 : C(E, ℝ)) x * poly (T, a, r) x =
        (⟪a, x⟫ * ⟪T x, x⟫ + r * ⟪a, x⟫) + ⟪a, x⟫ ^ 2 := fun x => by
      simp [poly]; ring
    simp only [h4] at h3
    have h5 : ∫ x : E, ⟪a, x⟫ * ⟪T x, x⟫ + r * ⟪a, x⟫ ∂sph E = 0 := by
      have := integral_act (ofIso (LinearIsometryEquiv.neg ℝ)) fun x : E =>
        ⟪a, x⟫ * ⟪T x, x⟫ + r * ⟪a, x⟫
      have h6 : ∀ x : E, ⟪a, act (ofIso (LinearIsometryEquiv.neg ℝ)) x⟫ *
          ⟪T (act (ofIso (LinearIsometryEquiv.neg ℝ)) x), act (ofIso (LinearIsometryEquiv.neg ℝ)) x⟫ +
          r * ⟪a, act (ofIso (LinearIsometryEquiv.neg ℝ)) x⟫ =
          -(⟪a, x⟫ * ⟪T x, x⟫ + r * ⟪a, x⟫) := fun x => by
        simp; ring
      simp only [h6] at this
      rw [integral_neg] at this
      linarith
    rw [integral_add (integrable_of_continuous (by fun_prop))
      (integrable_of_continuous (by fun_prop)), h5, zero_add, integral_inner_pow] at h3
    simp only [mom] at h3
    have h7 : ‖a‖ ^ 2 = 0 := by
      have : ((0 : ℕ) + 1 : ℝ) / (finrank ℝ E + (0 : ℕ)) * 1 ≠ 0 := by
        simp only [Nat.cast_zero, add_zero, zero_add, mul_one]; positivity
      exact (mul_eq_zero.mp h3).resolve_left this
    simpa using h7
  -- on the sphere the constant can be absorbed
  have hQ : Q = cL E (quad b fun i => c i + r) := by
    rw [hT']
    refine Lp.ext ((coe_cL _).trans (EventuallyEq.trans ?_ (coe_cL _).symm))
    filter_upwards [ae_norm] with x hx
    have h8 := b.sum_sq_norm_inner_right x
    simp only [Real.norm_eq_abs, sq_abs, hx] at h8
    simp only [poly, quad, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, ha, hb, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, h8]
    simp
  refine ⟨b, fun i => c i + r, ?_, hQ⟩
  have h9 := h2 _ (pow_mem_V (show 0 < 2 by norm_num) 0)
  rw [hQ, inner_cL] at h9
  simp only [pow_zero, ContinuousMap.one_apply, one_mul] at h9
  rw [integral_quad] at h9
  exact (div_eq_zero_iff.mp h9).resolve_right hN.ne'

theorem norm_quad_sq (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    {c : Fin (finrank ℝ E) → ℝ} (hc : ∑ i, c i = 0) :
    finrank ℝ E * (finrank ℝ E + 2) * ‖cL E (quad b c)‖ ^ 2 = 2 * ∑ i, c i ^ 2 := by
  have hN : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have h4 : ∫ x, ⟪pole E, x⟫ ^ 4 ∂sph E = 3 / (finrank ℝ E * (finrank ℝ E + 2)) := by
    rw [integral_inner_pow, norm_pole]
    simp only [mom]; push_cast; field_simp; ring
  have hij (i j) : ∫ x, ⟪b i, x⟫ ^ 2 * ⟪b j, x⟫ ^ 2 ∂sph E =
      (1 + if i = j then 2 else 0) / (finrank ℝ E * (finrank ℝ E + 2)) := by
    split_ifs with h
    · subst h
      simp only [← pow_add]
      rw [integral_inner_pow_unit (b' := pole E) (by rw [b.orthonormal.1, norm_pole]), h4]
      norm_num
    · have h5 := integral_mixed (b.orthonormal.1 i) (b.orthonormal.1 j) (b.orthonormal.2 h) 1
      norm_num [h4] at h5
      rw [add_zero, ← mul_right_inj' (show (3 : ℝ) ≠ 0 by norm_num), h5]
      field_simp
  rw [← real_inner_self_eq_norm_sq, inner_cL]
  simp only [quad, ContinuousMap.coe_mk, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_of_continuous (by fun_prop)]
  have h6 (i) : ∫ x, ∑ j, c i * ⟪b i, x⟫ ^ 2 * (c j * ⟪b j, x⟫ ^ 2) ∂sph E =
      2 * c i ^ 2 / (finrank ℝ E * (finrank ℝ E + 2)) := by
    rw [integral_finsetSum _ fun j _ => integrable_of_continuous (by fun_prop)]
    have h7 (j) : ∫ x, c i * ⟪b i, x⟫ ^ 2 * (c j * ⟪b j, x⟫ ^ 2) ∂sph E =
        (c i * c j + if i = j then 2 * c i * c j else 0) / (finrank ℝ E * (finrank ℝ E + 2)) := by
      rw [show (fun x : E => c i * ⟪b i, x⟫ ^ 2 * (c j * ⟪b j, x⟫ ^ 2)) =
        fun x => c i * c j * (⟪b i, x⟫ ^ 2 * ⟪b j, x⟫ ^ 2) by funext x; ring, integral_const_mul, hij]
      split_ifs <;> ring
    simp only [h7]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hc]
    simp; ring
  simp only [h6]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  field_simp

/-- The exponential moment of an element of degree two. -/
theorem integral_exp_degree_two {Q : L2 E} (h1 : Q ∈ V E 3) (h2 : ∀ u ∈ V E 2, ⟪u, Q⟫ = 0) :
    Integrable (fun x => Real.exp (|Q x| / (5 * ‖Q‖))) (sph E) ∧
      ∫ x, Real.exp (|Q x| / (5 * ‖Q‖)) ∂sph E ≤ 3 := by
  obtain ⟨b, c, hc, hQ⟩ := exists_quad h1 h2
  have hN : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have hae : (fun x => Real.exp (|quad b c x| / (5 * ‖Q‖))) =ᵐ[sph E]
      fun x => Real.exp (|Q x| / (5 * ‖Q‖)) := by
    have := coe_cL (E := E) (quad b c)
    rw [← hQ] at this
    filter_upwards [this] with x hx
    rw [hx]
  have hint : Integrable (fun x => Real.exp (|quad b c x| / (5 * ‖Q‖))) (sph E) :=
    integrable_of_continuous (by fun_prop)
  refine ⟨hint.congr hae, ?_⟩
  rw [← integral_congr_ae hae]
  by_cases h0 : ‖Q‖ = 0
  · simp [h0]
  have hQ0 : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hn := norm_quad_sq b hc
  rw [← hQ] at hn
  set Λ := √(∑ i, c i ^ 2) with hΛ
  have hΛ2 : Λ ^ 2 = ∑ i, c i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hΛ0 : 0 < Λ := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 < finrank ℝ E * (finrank ℝ E + 2) * ‖Q‖ ^ 2 := by positivity
    linarith
  have hci (i) : |c i| ≤ Λ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => c i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  have key : ∀ s : ℝ, |s| = 1 / (4 * Λ) → ∫ x, Real.exp (finrank ℝ E * (s * quad b c x)) ∂sph E ≤
      Real.exp (1 / 4) := fun s hs => by
    have h3 := integral_exp_sphere_le b (c := fun i => s * c i) (fun i => by
      rw [abs_mul, hs, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hci i]) (by rw [← Finset.mul_sum, hc, mul_zero])
    have h4 : 4 * ∑ i, (s * c i) ^ 2 = 1 / 4 := by
      simp only [mul_pow]
      rw [← Finset.mul_sum, ← hΛ2, ← sq_abs s, hs]; field_simp
    rw [h4] at h3
    refine le_trans (le_of_eq ?_) h3
    simp only [quad, ContinuousMap.coe_mk, Finset.mul_sum, mul_assoc]
  have hle : 1 / (5 * ‖Q‖) ≤ finrank ℝ E * (1 / (4 * Λ)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    have e1 : 2 * Λ ^ 2 = finrank ℝ E * (finrank ℝ E + 2) * ‖Q‖ ^ 2 := by rw [hΛ2, ← hn]
    have e2 : (finrank ℝ E + 2 : ℝ) ≤ 3 * finrank ℝ E := by linarith
    have e3 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ finrank ℝ E * ‖Q‖ ^ 2 by positivity)
    nlinarith [show (0 : ℝ) ≤ finrank ℝ E * ‖Q‖ ^ 2 * finrank ℝ E by positivity]
  have hpt (x : E) : Real.exp (|quad b c x| / (5 * ‖Q‖)) ≤
      Real.exp (finrank ℝ E * (1 / (4 * Λ) * quad b c x)) +
        Real.exp (finrank ℝ E * (-(1 / (4 * Λ)) * quad b c x)) := by
    have h5 : |quad b c x| / (5 * ‖Q‖) ≤ finrank ℝ E * (1 / (4 * Λ)) * |quad b c x| := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    rcases abs_cases (quad b c x) with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h6] at h5 ⊢
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (h5.trans (by linarith)))
        (Real.exp_pos _).le
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (h5.trans (by linarith)))
  have hs : |1 / (4 * Λ)| = 1 / (4 * Λ) := abs_of_pos (by positivity)
  calc _ ≤ ∫ x, (Real.exp (finrank ℝ E * (1 / (4 * Λ) * quad b c x)) +
        Real.exp (finrank ℝ E * (-(1 / (4 * Λ)) * quad b c x))) ∂sph E :=
        integral_mono hint (integrable_of_continuous (by fun_prop)) hpt
    _ ≤ Real.exp (1 / 4) + Real.exp (1 / 4) := by
        rw [integral_add (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop))]
        exact add_le_add (key _ hs) (key _ (by rw [abs_neg, hs]))
    _ ≤ 3 := by
        have h7 : Real.exp (1 / 4) ≤ 4 / 3 := by
          have := Real.add_one_le_exp (-(1 / 4 : ℝ))
          rw [Real.exp_neg] at this
          have h8 := inv_anti₀ (by norm_num) this
          rw [inv_inv] at h8
          norm_num at h8 ⊢; exact h8
        linarith

/-- Every moment of an element of degree two is controlled by its norm. -/
theorem integral_pow_degree_two {Q : L2 E} (h1 : Q ∈ V E 3) (h2 : ∀ u ∈ V E 2, ⟪u, Q⟫ = 0)
    {p : ℝ} (hp : 1 ≤ p) : (∫ x, |Q x| ^ p ∂sph E) ^ (1 / p) ≤ 15 * p * ‖Q‖ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨h3, h4⟩ := integral_exp_degree_two h1 h2
  by_cases h0 : ‖Q‖ = 0
  · have h5 : Q = 0 := norm_eq_zero.mp h0
    have h6 : ∫ x, |Q x| ^ p ∂sph E = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (sph E)] with x hx
      rw [h5, hx]; simp [hp0.ne']
    rw [h6, h0, Real.zero_rpow (by positivity), mul_zero]
  have hQ0 : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have h5 (t : ℝ) (ht : 0 ≤ t) : t ^ p ≤ p ^ p * Real.exp t := by
    have h6 : t / p ≤ Real.exp (t / p) := by linarith [Real.add_one_le_exp (t / p)]
    have h7 := Real.rpow_le_rpow (by positivity) h6 hp0.le
    rw [← Real.exp_mul, div_mul_cancel₀ _ hp0.ne', Real.div_rpow ht hp0.le,
      div_le_iff₀ (by positivity)] at h7
    linarith
  have h8 : ∫ x, |Q x| ^ p ∂sph E ≤ (5 * ‖Q‖) ^ p * (p ^ p * 3) := by
    calc _ ≤ ∫ x, (5 * ‖Q‖) ^ p * (p ^ p * Real.exp (|Q x| / (5 * ‖Q‖))) ∂sph E := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
            ((h3.const_mul _).const_mul _) (ae_of_all _ fun x => ?_)
          have h9 := h5 (|Q x| / (5 * ‖Q‖)) (by positivity)
          rw [Real.div_rpow (abs_nonneg _) (by positivity), div_le_iff₀ (by positivity)] at h9
          linarith
      _ ≤ _ := by
          rw [integral_const_mul, integral_const_mul]
          gcongr
  have h10 : (3 : ℝ) ≤ 3 ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 3 by norm_num) hp
  have h11 : ∫ x, |Q x| ^ p ∂sph E ≤ (15 * p * ‖Q‖) ^ p := by
    refine h8.trans ?_
    rw [show 15 * p * ‖Q‖ = 5 * ‖Q‖ * (p * 3) by ring,
      Real.mul_rpow (x := 5 * ‖Q‖) (y := p * 3) (by positivity) (by positivity),
      Real.mul_rpow hp0.le (by norm_num)]
    gcongr
  calc _ ≤ ((15 * p * ‖Q‖) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun x => by positivity) h11 (by positivity)
    _ = _ := by rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

end BukhZeroSumSphere
