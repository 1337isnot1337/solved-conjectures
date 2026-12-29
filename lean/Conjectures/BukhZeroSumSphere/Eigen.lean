import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Conjectures.BukhZeroSumSphere.Operator

/-!
# Powers of linear functionals

`V j` is the closed span in `L²` of the powers `⟪a, x⟫ ^ i` with `i < j`. The averaging operator
multiplies `⟪a, x⟫ ^ j` by the number `qev (d - 1) t j` up to an element of `V j`. The union of the
spaces `V j` is dense.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

/-- The eigenvalue in degree `j` of the average at inner product `t`, where the coordinate is taken
on the unit sphere of an `n`-dimensional space. The odd moments vanish. -/
def qev (n : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), j.choose i * t ^ (j - i) * (-(1 - t ^ 2)) ^ (i / 2) * mom n i

theorem mom_odd (n : ℕ) {i : ℕ} (hi : Odd i) : mom n i = 0 := by
  obtain ⟨l, rfl⟩ := hi
  induction l with
  | zero => rfl
  | succ l ih => rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, mom, ih, mul_zero]

/-- Polynomial functions of degree less than `j`. -/
def Low (j : ℕ) : Submodule ℝ C(ℝ, ℝ) :=
  Submodule.span ℝ ((fun i : ℕ => (ContinuousMap.id ℝ) ^ i) '' Set.Iio j)

theorem pow_mem_low {i j : ℕ} (h : i < j) : (ContinuousMap.id ℝ) ^ i ∈ Low j :=
  Submodule.subset_span ⟨i, h, rfl⟩

theorem low_mono {i j : ℕ} (h : i ≤ j) : Low i ≤ Low j :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem leading_mem (A : ℝ) (l e : ℕ) :
    (ContinuousMap.id ℝ) ^ e * (ContinuousMap.const ℝ A - (ContinuousMap.id ℝ) ^ 2) ^ l -
      ((-1 : ℝ) ^ l) • (ContinuousMap.id ℝ) ^ (e + 2 * l) ∈ Low (e + 2 * l) := by
  induction l generalizing e with
  | zero => simp
  | succ l ih =>
    have h1 := low_mono (show e + 2 * l ≤ e + 2 * (l + 1) by lia) (ih e)
    have h2 := low_mono (show e + 2 + 2 * l ≤ e + 2 * (l + 1) by lia) (ih (e + 2))
    have h3 : (ContinuousMap.id ℝ) ^ (e + 2 * l) ∈ Low (e + 2 * (l + 1)) :=
      pow_mem_low (by lia)
    have h4 := (Low (e + 2 * (l + 1))).sub_mem ((Low (e + 2 * (l + 1))).smul_mem A
      ((Low (e + 2 * (l + 1))).add_mem h1 ((Low (e + 2 * (l + 1))).smul_mem ((-1 : ℝ) ^ l) h3))) h2
    convert h4 using 1
    ext u
    simp
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- A continuous function as an element of `L²`. -/
def cL : C(E, ℝ) →ₗ[ℝ] L2 E where
  toFun f := (Bdd.of_continuous f.continuous).toL
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_cL (f : C(E, ℝ)) : cL E f =ᵐ[sph E] f :=
  (Bdd.of_continuous f.continuous).coe_toL

theorem inner_cL (f g : C(E, ℝ)) : ⟪cL E f, cL E g⟫ = ∫ x, f x * g x ∂sph E :=
  (Bdd.of_continuous f.continuous).inner (Bdd.of_continuous g.continuous)

theorem norm_cL_le {f : C(E, ℝ)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖x‖ = 1 → |f x| ≤ C) :
    ‖cL E f‖ ≤ C := by
  have h1 : ‖cL E f‖ ^ 2 ≤ C ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cL]
    calc _ ≤ ∫ _, C ^ 2 ∂sph E := by
          refine integral_mono_ae (integrable_of_continuous (by fun_prop)) (integrable_const _)
            (ae_norm.mono fun x hx => ?_)
          simp only
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h x hx) 2
      _ = C ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp h1

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- The linear functional defined by `a`. -/
def lin (a : E) : C(E, ℝ) := ⟨fun x => ⟪a, x⟫, by fun_prop⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem lin_apply (a x : E) : lin a x = ⟪a, x⟫ := rfl

variable (E) in
/-- The closed span of the powers of linear functionals with exponent less than `j`. -/
def V (j : ℕ) : Submodule ℝ (L2 E) :=
  (Submodule.span ℝ {f | ∃ i < j, ∃ a : E, f = cL E (lin a ^ i)}).topologicalClosure

theorem isClosed_V (j : ℕ) : IsClosed (V E j : Set (L2 E)) := Submodule.isClosed_topologicalClosure _

theorem pow_mem_V {i j : ℕ} (h : i < j) (a : E) : cL E (lin a ^ i) ∈ V E j :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, h, a, rfl⟩)

theorem V_le {j : ℕ} {W : Submodule ℝ (L2 E)} (hW : IsClosed (W : Set (L2 E)))
    (h : ∀ i < j, ∀ a : E, cL E (lin a ^ i) ∈ W) : V E j ≤ W := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hW
  rintro _ ⟨i, hi, a, rfl⟩
  exact h i hi a

theorem V_mono : Monotone (V E) := fun _ _ h =>
  V_le (isClosed_V _) fun _ hi a => pow_mem_V (hi.trans_le h) a

theorem low_comp_mem {j : ℕ} {w : C(ℝ, ℝ)} (hw : w ∈ Low j) (a : E) :
    cL E (w.comp (lin a)) ∈ V E j := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, hi, rfl⟩ := h
    exact pow_mem_V hi a
  | zero => exact (map_zero (cL E)).symm ▸ (V E j).zero_mem
  | add f g _ _ hf hg => exact (V E j).add_mem hf hg
  | smul c f _ hf => exact (V E j).smul_mem c hf

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_component_sq {x : E} (hx : ‖x‖ = 1) (a : E) :
    ‖a - ⟪x, a⟫ • x‖ ^ 2 = ‖a‖ ^ 2 - ⟪a, x⟫ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, inner_smul_right, hx, real_inner_comm a x, Real.norm_eq_abs,
    mul_one, sq_abs]
  ring

theorem avg_pow (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) (a : E) (j : ℕ) {x : E}
    (hx : ‖x‖ = 1) : avg t (lin a ^ j : C(E, ℝ)) x =
      ∑ i ∈ Finset.range (j + 1), (j.choose i * t ^ (j - i) * (1 - t ^ 2) ^ (i / 2) *
        mom (finrank ℝ E - 1) i) * (⟪a, x⟫ ^ (j - i) * (‖a‖ ^ 2 - ⟪a, x⟫ ^ 2) ^ (i / 2)) := by
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp ht]
  have h2 : ∀ z, (lin a ^ j : C(E, ℝ)) (tilt t x z) = ∑ i ∈ Finset.range (j + 1),
      (j.choose i * (t * ⟪a, x⟫) ^ (j - i) * √(1 - t ^ 2) ^ i) * ⟪a, perp x z⟫ ^ i := fun z => by
    rw [ContinuousMap.pow_apply, lin_apply, tilt, inner_add_right, inner_smul_right,
      inner_smul_right, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow (√(1 - t ^ 2))]; ring
  have hint (i : ℕ) : Integrable (fun z => ⟪a, perp x z⟫ ^ i) (sph E) := by
    refine Integrable.of_bound (C := ‖a‖ ^ i) ?_ ((ae_perp hd hx).mono fun z hz => ?_)
    · have : Measurable (perp x) := measurable_perp.comp (measurable_const.prodMk measurable_id)
      exact ((((innerSL ℝ a).continuous.measurable.comp this)).pow_const i).aestronglyMeasurable
    · rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_) i
      rw [hz, mul_one]
  rw [avg]
  simp only [h2]
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_inner_perp hd hx]
  rcases Nat.even_or_odd i with hi | hi
  · obtain ⟨l, rfl⟩ := hi.two_dvd
    rw [Nat.mul_div_cancel_left l two_pos, pow_mul √_, Real.sq_sqrt h1, pow_mul ‖_‖,
      norm_component_sq hx, mul_pow]
    ring
  · rw [mom_odd _ hi]; ring

theorem sop_pow (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) (a : E) (j : ℕ) :
    sop t (cL E (lin a ^ j)) - qev (finrank ℝ E - 1) t j • cL E (lin a ^ j) ∈ V E j := by
  let c : ℕ → ℝ := fun i => j.choose i * t ^ (j - i) * (1 - t ^ 2) ^ (i / 2) *
        mom (finrank ℝ E - 1) i
  let w : C(ℝ, ℝ) := ∑ i ∈ Finset.range (j + 1), c i • ((ContinuousMap.id ℝ) ^ (j - i) *
      (ContinuousMap.const ℝ (‖a‖ ^ 2) - (ContinuousMap.id ℝ) ^ 2) ^ (i / 2) -
      ((-1 : ℝ) ^ (i / 2)) • (ContinuousMap.id ℝ) ^ j)
  have hw : w ∈ Low j := by
    refine Submodule.sum_mem _ fun i hi => ?_
    rcases Nat.even_or_odd i with hi' | hi'
    · obtain ⟨l, rfl⟩ := hi'.two_dvd
      rw [Nat.mul_div_cancel_left l two_pos]
      have h := leading_mem (‖a‖ ^ 2) l (j - 2 * l)
      rw [Nat.sub_add_cancel (by simpa [Nat.lt_succ_iff] using hi)] at h
      exact Submodule.smul_mem _ _ h
    · have : c i = 0 := by simp [c, mom_odd _ hi']
      rw [this, zero_smul]; exact Submodule.zero_mem _
  convert low_comp_mem hw a using 1
  have h1 : sop t (cL E (lin a ^ j)) =
      ((Bdd.of_continuous (lin a ^ j : C(E, ℝ)).continuous).avg hd ht).toL :=
    Bdd.sop hd ht (Bdd.of_continuous (lin a ^ j : C(E, ℝ)).continuous)
  rw [h1]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub ((Bdd.of_continuous (lin a ^ j : C(E, ℝ)).continuous).avg hd ht).toL
    (qev (finrank ℝ E - 1) t j • cL E (lin a ^ j)), Lp.coeFn_smul (qev (finrank ℝ E - 1) t j)
    (cL E (lin a ^ j)), coe_cL (E := E) (lin a ^ j), coe_cL (E := E) (w.comp (lin a)),
    ((Bdd.of_continuous (lin a ^ j : C(E, ℝ)).continuous).avg hd ht).coe_toL, ae_norm]
    with x h2 h3 h4 h5 h6 hx
  rw [h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6, avg_pow hd ht a j hx, qev, smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [w, c, ContinuousMap.comp_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ContinuousMap.id_apply, ContinuousMap.const_apply, lin_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_pow (1 - t ^ 2)]
  ring

theorem sop_mem_V (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) {j : ℕ} {f : L2 E}
    (hf : f ∈ V E j) : sop t f ∈ V E j := by
  refine V_le (W := (V E j).comap (sop t).toLinearMap)
    ((isClosed_V j).preimage (sop t).continuous) (fun i hi a => ?_) hf
  have h := V_mono hi.le (sop_pow hd ht a i)
  have h2 := (V E j).add_mem h ((V E j).smul_mem (qev (finrank ℝ E - 1) t i) (pow_mem_V hi a))
  rw [sub_add_cancel] at h2
  exact h2

/-- On `V (j + 1)` the averaging operator is multiplication by the eigenvalue up to `V j`. -/
theorem sop_sub_mem_V (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) {j : ℕ} {f : L2 E}
    (hf : f ∈ V E (j + 1)) : sop t f - qev (finrank ℝ E - 1) t j • f ∈ V E j := by
  let S : L2 E →L[ℝ] L2 E := sop t - qev (finrank ℝ E - 1) t j • ContinuousLinearMap.id ℝ _
  refine V_le (W := (V E j).comap S.toLinearMap)
    ((isClosed_V j).preimage S.continuous) (fun i hi a => ?_) hf
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
  · exact (V E j).sub_mem (sop_mem_V hd ht (pow_mem_V h a)) ((V E j).smul_mem _ (pow_mem_V h a))
  · exact sop_pow hd ht a i

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
/-- The exponential of a linear functional. -/
def ex (a : E) : C(E, ℝ) := ⟨fun x => Real.exp ⟪a, x⟫, by fun_prop⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem ex_apply (a x : E) : ex a x = Real.exp ⟪a, x⟫ := rfl

theorem ex_mem (a : E) : cL E (ex a) ∈ (⨆ j, V E j).topologicalClosure := by
  let s : ℕ → C(E, ℝ) := fun N => ∑ i ∈ Finset.range N, ((i.factorial : ℝ)⁻¹) • lin a ^ i
  have hs (N : ℕ) : cL E (s N) ∈ ⨆ j, V E j := by
    refine Submodule.mem_iSup_of_mem N ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (pow_mem_V (Finset.mem_range.mp hi) a)
  refine mem_closure_of_tendsto (f := fun N => cL E (s N)) (b := atTop) ?_
    (Eventually.of_forall hs)
  have h1 := tendstoUniformlyOn_tsum_nat (f := fun n (u : ℝ) => u ^ n / n.factorial)
    (Real.summable_pow_div_factorial ‖a‖) (s := {u | |u| ≤ ‖a‖}) (fun n u hu => by
      rw [norm_div, norm_pow, RCLike.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu n) (by positivity))
  rw [Metric.tendstoUniformlyOn_iff] at h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1 (ε / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  refine lt_of_le_of_lt (norm_cL_le (C := ε / 2) (by positivity) fun x hx => ?_) (by linarith)
  have h2 := hN n hn ⟪a, x⟫ (by
    have := abs_real_inner_le_norm a x
    rwa [hx, mul_one] at this)
  rw [(NormedSpace.expSeries_div_hasSum_exp ⟪a, x⟫).tsum_eq, dist_comm, Real.dist_eq,
    ← Real.exp_eq_exp_ℝ] at h2
  simp only [s, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, ContinuousMap.pow_apply, lin_apply, ex_apply, smul_eq_mul]
  simp only [div_eq_inv_mul] at h2 ⊢
  exact h2.le

theorem dense_V : ⊤ ≤ (⨆ j, V E j).topologicalClosure := by
  set W := (⨆ j, V E j).topologicalClosure with hW
  have hWc : IsClosed (W : Set (L2 E)) := Submodule.isClosed_topologicalClosure _
  let P : Submodule ℝ C(E, ℝ) := Submodule.span ℝ (Set.range ex)
  have hP : ∀ f ∈ P, cL E f ∈ W := fun f hf => by
    have : P ≤ W.comap (cL E) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      exact ex_mem a
    exact this hf
  let A : Subalgebra ℝ C(E, ℝ) := P.toSubalgebra
    (Submodule.subset_span ⟨0, by ext x; simp⟩) fun f g hf hg => by
      have h1 := Submodule.mul_mem_mul hf hg
      rw [Submodule.span_mul_span] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨a + b, by ext x; simp [inner_add_left, Real.exp_add]⟩
  have hA : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨_, ⟨ex (x - y), Submodule.subset_span ⟨_, rfl⟩, rfl⟩, fun h => hxy ?_⟩
    have h1 := Real.exp_injective h
    rw [← sub_eq_zero, ← inner_sub_right, inner_self_eq_zero, sub_eq_zero] at h1
    exact h1
  have hc : ∀ F : C(E, ℝ), cL E F ∈ W := fun F => by
    rw [← SetLike.mem_coe, ← hWc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg, h⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA F
        (isCompact_sphere (0 : E) 1) (half_pos hε)
    refine ⟨cL E g, hP g hg, ?_⟩
    rw [dist_comm, dist_eq_norm, ← map_sub]
    refine lt_of_le_of_lt (norm_cL_le (C := ε / 2) (by positivity) fun x hx => ?_) (by linarith)
    exact (h x (by simpa using hx)).le
  intro f _
  rw [← SetLike.mem_coe, ← hWc.closure_eq]
  have h1 := Lp.boundedContinuousFunction_dense ℝ (sph E) (p := 2) (by norm_num) f
  refine closure_mono ?_ h1
  rintro g ⟨F, hF⟩
  have : g = cL E F.toContinuousMap := by
    refine Lp.ext ?_
    refine EventuallyEq.trans ?_ (coe_cL _).symm
    have h2 := F.toContinuousMap.coeFn_toAEEqFun (sph E)
    have h3 : F.toContinuousMap.toAEEqFun (sph E) = (g : E →ₘ[sph E] ℝ) := hF
    rw [h3] at h2
    exact h2
  rw [this]; exact hc _

end BukhZeroSumSphere
