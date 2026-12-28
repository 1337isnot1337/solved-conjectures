import Conjectures.HadamardGapDeficiency.Poisson
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Independent Cauchy variables

The facts on the standard Cauchy distribution used in Section 1 of the written proof: the law of a
linear combination, a tail bound, the reflection of one coordinate, the resampling of one
coordinate, and the integral whose value is the constant `δ`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal

namespace InterleavingConvexCurves

open HadamardGapDeficiency (P dens dens_pos continuous_dens P_eq integrable_dens integral_exp_P)

/-- The constant of the Lemma in the written proof. -/
noncomputable def delta : ℝ :=
  1 / π * (arctan (π / 6) - 3 / π * log (1 + π ^ 2 / 36))

variable {ι : Type*} [Fintype ι]

/-- The joint law of independent standard Cauchy variables. -/
noncomputable def mu (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => P

instance : IsProbabilityMeasure (mu ι) := by unfold mu; infer_instance

lemma law (a : ι → ℝ) :
    Measure.map (fun c => ∑ i, a i * c i) (mu ι) = Measure.map (fun x => (∑ i, |a i|) * x) P := by
  apply Measure.ext_of_charFun
  ext t
  have hm1 : Measurable fun c : ι → ℝ => ∑ i, a i * c i := by fun_prop
  have hm2 : Measurable fun x => (∑ i, |a i|) * x := by fun_prop
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hm1.aemeasurable (by fun_prop), integral_map hm2.aemeasurable (by fun_prop)]
  have h1 : ∀ c : ι → ℝ, Complex.exp (t * ((∑ i, a i * c i : ℝ) : ℂ) * Complex.I)
      = ∏ i, Complex.exp (((t * a i : ℝ) : ℂ) * (c i : ℂ) * Complex.I) := by
    intro c
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∀ x : ℝ, Complex.exp (t * (((∑ i, |a i|) * x : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((t * ∑ i, |a i| : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    intro x; congr 1; push_cast; ring
  simp_rw [h1, h2]
  unfold mu
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (f := fun i (x : ℝ) => Complex.exp (((t * a i : ℝ) : ℂ) * (x : ℂ) * Complex.I)),
    integral_exp_P]
  simp_rw [integral_exp_P]
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (a i)), Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [abs_mul]

lemma measurePreserving_neg_P : MeasurePreserving (fun x : ℝ => -x) P P := by
  refine ⟨measurable_neg, ?_⟩
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    integral_exp_P]
  have h2 : ∀ x : ℝ, Complex.exp (t * ((-x : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    intro x; congr 1; push_cast; ring
  simp_rw [h2]
  rw [integral_exp_P, abs_neg]

lemma P_real_Ici {b : ℝ} (hb : 0 < b) : P.real (Ici b) ≤ 1 / (π * b) := by
  have h2 : IntegrableOn (fun x : ℝ => π⁻¹ * x ^ (-2 : ℝ)) (Ioi b) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hb).const_mul _
  have h1 : P.real (Ici b) = ∫ x in Ioi b, dens x := by
    rw [measureReal_def, P_eq, withDensity_apply _ measurableSet_Ici,
      ← ofReal_integral_eq_lintegral_ofReal integrable_dens.integrableOn
        (Eventually.of_forall fun x => (dens_pos x).le),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici fun x _ => (dens_pos x).le),
      integral_Ici_eq_integral_Ioi]
  rw [h1]
  calc ∫ x in Ioi b, dens x ≤ ∫ x in Ioi b, π⁻¹ * x ^ (-2 : ℝ) := by
        refine setIntegral_mono_on integrable_dens.integrableOn h2 measurableSet_Ioi fun x hx => ?_
        have hx : 0 < x := hb.trans hx
        unfold dens
        rw [Real.rpow_neg hx.le, Real.rpow_two]
        gcongr
        linarith
    _ = 1 / (π * b) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hb]
        norm_num
        rw [Real.rpow_neg_one]
        ring

lemma tail_one {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 < t) :
    P.real {x | t ≤ |σ * x|} ≤ 2 * σ / (π * t) := by
  rcases hσ.eq_or_lt with rfl | hσ
  · simp [show ¬ t ≤ 0 from not_le.2 ht]
  have hsub : {x | t ≤ |σ * x|} ⊆ Ici (t / σ) ∪ (fun x : ℝ => -x) ⁻¹' Ici (t / σ) := by
    intro x hx
    simp only [mem_ofPred_eq, abs_mul, abs_of_pos hσ] at hx
    have hx' : t / σ ≤ |x| := by rw [div_le_iff₀ hσ]; linarith
    rcases le_abs.1 hx' with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hb : 0 < t / σ := by positivity
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ = P.real (Ici (t / σ)) + P.real (Ici (t / σ)) := by
        rw [measurePreserving_neg_P.measureReal_preimage measurableSet_Ici.nullMeasurableSet]
    _ ≤ 1 / (π * (t / σ)) + 1 / (π * (t / σ)) := add_le_add (P_real_Ici hb) (P_real_Ici hb)
    _ = _ := by field_simp; ring

/-- The tail of a linear combination with coefficients of absolute sum `σ`. -/
lemma tail (a : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    (mu ι).real {c | t ≤ |∑ i, a i * c i|} ≤ 2 * (∑ i, |a i|) / (π * t) := by
  have hm : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have h : (Measure.map (fun c => ∑ i, a i * c i) (mu ι)).real {x | t ≤ |x|}
      = (Measure.map (fun x => (∑ i, |a i|) * x) P).real {x | t ≤ |x|} := by rw [law a]
  rw [map_measureReal_apply (by fun_prop) hm, map_measureReal_apply (by fun_prop) hm] at h
  exact h.trans_le (tail_one (Finset.sum_nonneg fun i _ => abs_nonneg _) ht)

variable [DecidableEq ι]

/-- Change the sign of the coordinate `j`. -/
def flip (j : ι) (c : ι → ℝ) : ι → ℝ := Function.update c j (-c j)

omit [Fintype ι] in
@[simp] lemma flip_same (j : ι) (c : ι → ℝ) : flip j c j = -c j := by simp [flip]

omit [Fintype ι] in
lemma flip_ne {j l : ι} (h : l ≠ j) (c : ι → ℝ) : flip j c l = c l := by simp [flip, h]

lemma measurePreserving_flip (j : ι) : MeasurePreserving (flip j) (mu ι) (mu ι) := by
  have h := measurePreserving_pi (fun _ : ι => P) (fun _ : ι => P)
    (f := fun i x => if i = j then -x else x) (fun i => by
      by_cases h : i = j
      · simpa [h] using measurePreserving_neg_P
      · simp only [h, ite_false]; exact MeasurePreserving.id P)
  refine (congrArg (fun f => MeasurePreserving f (mu ι) (mu ι)) ?_).mp h
  ext c i
  by_cases hi : i = j
  · subst hi; simp
  · simp [flip_ne hi, hi]

/-- Resampling the coordinate `j` does not change the joint law. -/
lemma measurePreserving_resample (j : ι) :
    MeasurePreserving (fun q : ℝ × (ι → ℝ) => Function.update q.2 j q.1) (P.prod (mu ι)) (mu ι) := by
  have hm : Measurable (fun q : ℝ × (ι → ℝ) => Function.update q.2 j q.1) := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = j
    · subst hi; simpa using measurable_fst
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, ?_⟩
  unfold mu
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun q : ℝ × (ι → ℝ) => Function.update q.2 j q.1) ⁻¹' (univ.pi s)
      = s j ×ˢ univ.pi (Function.update s j univ) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h j, fun i => ?_⟩
      by_cases hi : i = j
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi; simpa using h1
      · simpa [hi] using h2 i
  rw [this, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => P (s i)) (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-! ### The integral -/

lemma integral_value : ∫ t in Ioi (6 / π), (1 - 6 / π / t) * dens t = delta := by
  have hpi := pi_pos
  have ha : 0 < 6 / π := by positivity
  set F : ℝ → ℝ := fun t => π⁻¹ * (arctan t + 3 / π * log (1 + (t ^ 2)⁻¹)) with hF
  have hd : ∀ t ∈ Ici (6 / π), HasDerivAt F ((1 - 6 / π / t) * dens t) t := by
    intro t ht
    have ht : 0 < t := ha.trans_le ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + (t ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).inv (by positivity)).const_add 1
      simpa using this
    have h2 := h1.log (by positivity)
    have h3 := ((hasDerivAt_arctan t).add (h2.const_mul (3 / π))).const_mul π⁻¹
    convert h3 using 1
    unfold dens
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 (π⁻¹ * (π / 2 + 3 / π * log (1 + 0)))) := by
    have h1 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun t : ℝ => log (1 + (t ^ 2)⁻¹)) atTop (𝓝 (log (1 + 0))) :=
      (h1.const_add 1).log (by norm_num)
    exact ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).add
      (h2.const_mul _)).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun t ht => ?_) hlim]
  · simp only [hF, delta]
    have h : arctan (π / 6) = π / 2 - arctan (6 / π) := by
      rw [← arctan_inv_of_pos ha, inv_div]
    rw [h]
    have : ((6 / π) ^ 2)⁻¹ = π ^ 2 / 36 := by field_simp; norm_num
    rw [this]
    simp
    ring
  · have ht' : 0 < t := ha.trans ht
    refine mul_nonneg ?_ (dens_pos t).le
    rw [sub_nonneg, div_le_one ht']
    exact (mem_Ioi.1 ht).le

lemma integrableOn_kernel {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    IntegrableOn (fun t => (1 - a / t) * dens (t / b)) (Ioi a) := by
  have h1 : IntegrableOn (fun t => dens (t / b)) (Ioi a) :=
    (integrable_dens.comp_div hb.ne').integrableOn
  refine Integrable.mono' h1 ?_ ?_
  · have : Measurable (fun t => (1 - a / t) * dens (t / b)) :=
      (measurable_const.sub (measurable_const.div measurable_id)).mul
        (continuous_dens.measurable.comp (measurable_id.div_const b))
    exact this.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht : a < t := ht
    have ht' : 0 < t := ha.trans ht
    have h2 : a / t ≤ 1 := (div_le_one ht').2 ht.le
    have h3 : 0 ≤ a / t := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dens_pos _), abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (dens_pos _).le (by linarith)

/-- The integral of Step 3 for a coordinate of absolute value `b`. -/
lemma integral_scaled {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    b * delta ≤ ∫ s in Ioi (6 / π / b), (1 - 6 / π / (b * s)) * dens s := by
  have hpi := pi_pos
  have ha : 0 < 6 / π := by positivity
  have h := integral_comp_mul_left_Ioi (fun t => (1 - 6 / π / t) * dens (t / b)) (6 / π / b) hb
  have e : b * (6 / π / b) = 6 / π := by field_simp
  rw [e] at h
  simp only [mul_div_cancel_left₀ _ hb.ne'] at h
  rw [h, ← integral_value, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  have i1 := (integrableOn_kernel (b := 1) one_pos ha)
  simp only [div_one] at i1
  refine setIntegral_mono_on (i1.const_mul b) ((integrableOn_kernel hb ha).const_mul b⁻¹)
    measurableSet_Ioi fun t ht => ?_
  have ht' : 0 < t := ha.trans ht
  have h2 : 0 ≤ 1 - 6 / π / t := by
    rw [sub_nonneg, div_le_one ht']; exact (mem_Ioi.1 ht).le
  have h3 : b * dens t ≤ b⁻¹ * dens (t / b) := by
    have : b⁻¹ * dens (t / b) = b * (π⁻¹ * (t ^ 2 + b ^ 2)⁻¹) := by
      unfold dens; field_simp
    rw [this]
    unfold dens
    gcongr
    nlinarith
  calc _ = (1 - 6 / π / t) * (b * dens t) := by ring
    _ ≤ (1 - 6 / π / t) * (b⁻¹ * dens (t / b)) := by gcongr
    _ = _ := by ring

/-! ### The numerical value -/

lemma arctan_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 ≤ arctan x := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => arctan x -
      (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11))
      (1 / (1 + x ^ 2) - (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10)) x := by
    intro x
    have h := (hasDerivAt_arctan x).sub (((((((hasDerivAt_id x).sub
      ((hasDerivAt_pow 3 x).div_const 3)).add ((hasDerivAt_pow 5 x).div_const 5)).sub
      ((hasDerivAt_pow 7 x).div_const 7)).add ((hasDerivAt_pow 9 x).div_const 9)).sub
      ((hasDerivAt_pow 11 x).div_const 11)))
    refine HasDerivAt.congr_deriv h ?_
    norm_num
  have hm : MonotoneOn (fun x => arctan x -
      (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hd x).deriv]
    have : 1 / (1 + x ^ 2) - (1 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10)
        = x ^ 12 / (1 + x ^ 2) := by field_simp; ring
    rw [this]; positivity
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp at this
  linarith

lemma log_upper {u : ℝ} (hu : 0 ≤ u) :
    log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x =>
      (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5) - log (1 + x))
      ((1 - x + x ^ 2 - x ^ 3 + x ^ 4) - 1 / (1 + x)) x := by
    intro x hx
    have hx : 0 ≤ x := hx
    have h := (((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 4)).add
      ((hasDerivAt_pow 5 x).div_const 5)).sub
      (((hasDerivAt_id x).const_add 1).log (by simp only [id]; positivity))
    refine HasDerivAt.congr_deriv h ?_
    simp only [id]
    norm_num
  have hm : MonotoneOn (fun x =>
      (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5) - log (1 + x)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx' : 0 ≤ x := interior_subset hx
    rw [(hd x hx').deriv]
    have : (1 - x + x ^ 2 - x ^ 3 + x ^ 4) - 1 / (1 + x) = x ^ 5 / (1 + x) := by
      field_simp; ring
    rw [this]; positivity
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu
  simp at this
  linarith

/-- `δ > 0.0798`. -/
theorem delta_gt : 0.0798 < delta := by
  have hpi := pi_pos
  set x := π / 6 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 0.5236 := by rw [hx]; linarith [pi_lt_d4]
  have e : delta = (arctan x - log (1 + x ^ 2) / (2 * x)) / (6 * x) := by
    unfold delta
    have h1 : π ^ 2 / 36 = x ^ 2 := by rw [hx]; ring
    have h2 : π = 6 * x := by rw [hx]; ring
    rw [h1, ← hx, h2]; field_simp; ring
  rw [e, lt_div_iff₀ (by positivity)]
  have h1 := arctan_lower hx0.le
  have h2 := log_upper (sq_nonneg x)
  have h3 : log (1 + x ^ 2) / (2 * x)
      ≤ (x ^ 2 - (x ^ 2) ^ 2 / 2 + (x ^ 2) ^ 3 / 3 - (x ^ 2) ^ 4 / 4 + (x ^ 2) ^ 5 / 5) / (2 * x) := by
    gcongr
  have h4 : (x ^ 2 - (x ^ 2) ^ 2 / 2 + (x ^ 2) ^ 3 / 3 - (x ^ 2) ^ 4 / 4 + (x ^ 2) ^ 5 / 5) / (2 * x)
      = x * (1 / 2 - x ^ 2 / 4 + (x ^ 2) ^ 2 / 6 - (x ^ 2) ^ 3 / 8 + (x ^ 2) ^ 4 / 10) := by
    field_simp; ring
  have hu : x ^ 2 < 0.27416 := by nlinarith
  have hu0 : 0 < x ^ 2 := by positivity
  set u := x ^ 2
  have key : 0.4788 < 1 / 2 - u / 12 + u ^ 2 / 30 - u ^ 3 / 56 + u ^ 4 / 90 - u ^ 5 / 11 := by
    have a1 : u ^ 3 < 0.27416 ^ 3 := by gcongr
    have a2 : u ^ 5 < 0.27416 ^ 5 := by gcongr
    have a3 : 0 ≤ u ^ 4 := by positivity
    have a4 : u / 12 - u ^ 2 / 30 ≤ 0.27416 / 12 - 0.27416 ^ 2 / 30 := by nlinarith
    norm_num at a1 a2 a4 ⊢
    linarith
  have h5 : x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11
      = x * (1 - u / 3 + u ^ 2 / 5 - u ^ 3 / 7 + u ^ 4 / 9 - u ^ 5 / 11) := by
    simp only [u]; ring
  rw [h4] at h3
  rw [h5] at h1
  nlinarith [mul_lt_mul_of_pos_left key hx0]

end InterleavingConvexCurves
