import Conjectures.RigidFunctions.Basic
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Cones that stay congruent under vertical stretching
-/

open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace

namespace RigidFunctions

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

lemma sp_norm_sq {E : Type*} [NormedAddCommGroup E] (p : Sp E) :
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + p.snd ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

variable [MeasurableSpace Z] [BorelSpace Z]

lemma integrable_gauss_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun q : Z × ℝ => Real.exp (-a * ‖q.1‖ ^ 2) * Real.exp (-b * q.2 ^ 2)) := by
  have h1 : Integrable (fun x : Z => Real.exp (-a * ‖x‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Z) (b := (a : ℂ))
      (by simpa using ha) 0 0).norm
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  exact h1.mul_prod (integrable_exp_neg_mul_sq hb)

/-- The Gaussian integral of `{(x, z) | (x, z) ∈ N}` with weight `s` in the vertical direction. -/
noncomputable def gaussInt (N : Set (Z × ℝ)) (s : ℝ) : ℝ :=
  ∫ q in N, Real.exp (-1 * ‖q.1‖ ^ 2) * Real.exp (-s * q.2 ^ 2)

lemma gaussInt_analytic (N : Set (Z × ℝ)) :
    AnalyticOnNhd ℝ (gaussInt N) (Ioi 0) := by
  let w : Z × ℝ → ℝ := fun q => Real.exp (-1 * ‖q.1‖ ^ 2)
  have hw : Measurable w := by fun_prop
  let μ : Measure (Z × ℝ) := (volume.restrict N).withDensity fun q => ENNReal.ofReal (w q)
  let X : Z × ℝ → ℝ := fun q => -q.2 ^ 2
  have h1 : ∀ s, ProbabilityTheory.mgf X μ s = gaussInt N s := fun s => by
    unfold ProbabilityTheory.mgf gaussInt
    rw [integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (by simp)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [smul_eq_mul, X, w]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 2; ring
  have h2 : Ioi (0 : ℝ) ⊆ interior (ProbabilityTheory.integrableExpSet X μ) := by
    refine interior_maximal (fun s hs => ?_) isOpen_Ioi
    change Integrable _ _
    rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (by simp)]
    refine ((integrable_gauss_prod (Z := Z) one_pos hs).integrableOn (s := N)).congr
      (Eventually.of_forall fun q => ?_)
    simp only [smul_eq_mul, X, w]
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 2; ring
  have h3 := (ProbabilityTheory.analyticOnNhd_mgf (X := X) (μ := μ)).mono h2
  rwa [funext h1] at h3

/-- The Gaussian measure of `S`. -/
noncomputable def gaussVol (S : Set (Sp Z)) : ℝ := ∫ p in S, Real.exp (-1 * ‖p‖ ^ 2)

/-- The vertical dilate `{(x, z) | (x, c z) ∈ S}`. -/
def dil (S : Set (Sp Z)) (c : ℝ) : Set (Sp Z) := {p | pt p.fst (c * p.snd) ∈ S}

omit [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
lemma isClosed_dil {S : Set (Sp Z)} (hS : IsClosed S) (c : ℝ) : IsClosed (dil S c) :=
  hS.preimage (f := fun p : Sp Z => pt p.fst (c * p.snd)) (by fun_prop)

lemma integrable_gauss : Integrable (fun p : Sp Z => Real.exp (-1 * ‖p‖ ^ 2)) := by
  have h := (WithLp.volume_preserving_ofLp Z ℝ).integrable_comp_of_integrable
    (integrable_gauss_prod (Z := Z) one_pos one_pos)
  refine h.congr (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply, ← Real.exp_add, sp_norm_sq]
  congr 1
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]; ring

lemma gaussVol_dil {S : Set (Sp Z)} (hS : IsClosed S) {c : ℝ} (hc : 0 < c) :
    gaussVol (dil S c) = c⁻¹ * gaussInt {q | WithLp.toLp 2 q ∈ S} (c⁻¹ ^ 2) := by
  set N : Set (Z × ℝ) := {q | WithLp.toLp 2 q ∈ S} with hN
  have hNm : MeasurableSet N :=
    (hS.preimage (f := fun q : Z × ℝ => WithLp.toLp 2 q) (by fun_prop)).measurableSet
  let G : Z × ℝ → ℝ := fun q => Real.exp (-1 * ‖q.1‖ ^ 2) * Real.exp (-(c⁻¹ ^ 2) * q.2 ^ 2)
  let F : Z × ℝ → ℝ := N.indicator G
  have hF : Integrable F :=
    (integrable_gauss_prod (Z := Z) one_pos (by positivity : 0 < c⁻¹ ^ 2)).indicator hNm
  have hN' : MeasurableSet {q : Z × ℝ | (q.1, c * q.2) ∈ N} :=
    hNm.preimage (f := fun q : Z × ℝ => (q.1, c * q.2)) (by fun_prop)
  have hFc : (fun q : Z × ℝ => F (q.1, c * q.2)) = {q : Z × ℝ | (q.1, c * q.2) ∈ N}.indicator
      fun q => Real.exp (-1 * ‖q.1‖ ^ 2) * Real.exp (-1 * q.2 ^ 2) := by
    ext q
    by_cases hq : (q.1, c * q.2) ∈ N
    · rw [indicator_of_mem (s := {q : Z × ℝ | (q.1, c * q.2) ∈ N}) hq]
      simp only [F, G, indicator_of_mem hq]
      congr 2
      field_simp
    · rw [indicator_of_notMem (s := {q : Z × ℝ | (q.1, c * q.2) ∈ N}) hq]
      simp only [F, indicator_of_notMem hq]
  have hF' : Integrable (fun q : Z × ℝ => F (q.1, c * q.2)) := by
    rw [hFc]; exact (integrable_gauss_prod one_pos one_pos).indicator hN'
  have h1 : gaussVol (dil S c) = ∫ q : Z × ℝ, F (q.1, c * q.2) := by
    unfold gaussVol
    rw [← integral_indicator (isClosed_dil hS c).measurableSet,
      ← (WithLp.volume_preserving_toLp Z ℝ).integral_comp
        (MeasurableEquiv.toLp 2 (Z × ℝ)).measurableEmbedding, hFc]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    beta_reduce
    by_cases hq : (q.1, c * q.2) ∈ N
    · rw [indicator_of_mem (s := {q : Z × ℝ | (q.1, c * q.2) ∈ N}) hq,
        indicator_of_mem (s := dil S c) hq, ← Real.exp_add, sp_norm_sq]
      congr 1
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]; ring
    · rw [indicator_of_notMem (s := {q : Z × ℝ | (q.1, c * q.2) ∈ N}) hq,
        indicator_of_notMem (s := dil S c) hq]
  rw [h1, Measure.volume_eq_prod, integral_prod _ hF', gaussInt, ← integral_indicator hNm,
    Measure.volume_eq_prod, integral_prod _ hF, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have := Measure.integral_comp_mul_left (fun z => F (x, z)) c
  simpa [abs_of_pos hc] using this

lemma gaussVol_isometry (S T : Set (Sp Z)) (A : Sp Z ≃ₗᵢ[ℝ] Sp Z)
    (h : ∀ p, p ∈ T ↔ A p ∈ S) : gaussVol T = gaussVol S := by
  have hT : T = A ⁻¹' S := Set.ext h
  unfold gaussVol
  have := A.measurePreserving.setIntegral_preimage_emb A.toHomeomorph.measurableEmbedding
    (fun p => Real.exp (-1 * ‖p‖ ^ 2)) S
  rw [hT, ← this]
  simp

omit [MeasurableSpace Z] [BorelSpace Z] in
/-- **Cones congruent under vertical stretching** (dual form of Proposition 3). Let `M` be a closed
convex cone in `{z ≥ 0}` with interior points, whose dilates `{(x, z) | (x, c z) ∈ M}` are images of
`M` under linear isometries for uncountably many `c > 0`. Then `M` contains the vertical unit vector,
and the projection of every point of `M` to `{z = 0}` lies in `M`. -/
theorem cone_vertical (M : ProperCone ℝ (Sp Z)) (hpos : ∀ p ∈ M, 0 ≤ p.snd)
    (hint : (interior (M : Set (Sp Z))).Nonempty) {C : Set ℝ} (hC : ¬ C.Countable)
    (hCpos : ∀ c ∈ C, 0 < c)
    (h : ∀ c ∈ C, ∃ A : Sp Z ≃ₗᵢ[ℝ] Sp Z, ∀ p, pt p.fst (c * p.snd) ∈ M ↔ A p ∈ M) :
    pt 0 1 ∈ M ∧ ∀ p ∈ M, pt p.fst 0 ∈ M := by
  let _ : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  set S : Set (Sp Z) := (M : Set (Sp Z)) with hS
  have hScl : IsClosed S := M.isClosed
  have hSconv : Convex ℝ S := by
    intro p hp q hq a b ha hb _
    exact M.add_mem (M.smul_mem hp ha) (M.smul_mem hq hb)
  set N : Set (Z × ℝ) := {q | WithLp.toLp 2 q ∈ S} with hN
  have hNm : MeasurableSet N :=
    (hScl.preimage (f := fun q : Z × ℝ => WithLp.toLp 2 q) (by fun_prop)).measurableSet
  -- the Gaussian volume of the dilates is constant
  have hconst1 : ∀ c ∈ C, gaussVol (dil S c) = gaussVol S := fun c hc => by
    obtain ⟨A, hA⟩ := h c hc
    exact gaussVol_isometry S _ A hA
  have hall : ∀ t, 0 < t → t * gaussInt N (t ^ 2) = gaussVol S := by
    have hC' : ¬ ((fun c : ℝ => c⁻¹) '' C).Countable := fun hc =>
      hC (Set.countable_of_injective_of_countable_image inv_injective.injOn hc)
    have han : AnalyticOnNhd ℝ (fun t => t * gaussInt N (t ^ 2) - gaussVol S) (Ioi 0) := by
      refine AnalyticOnNhd.sub (analyticOnNhd_id.mul ?_) analyticOnNhd_const
      exact (gaussInt_analytic N).comp (analyticOnNhd_id.pow 2)
        (fun t (ht : 0 < t) => (by positivity : 0 < t ^ 2))
    intro t ht
    refine sub_eq_zero.1 (eq_zero_of_uncountable han hC' ?_ ?_ t ht)
    · rintro _ ⟨c, hc, rfl⟩; exact inv_pos.2 (hCpos c hc)
    · rintro _ ⟨c, hc, rfl⟩
      simp only
      rw [← gaussVol_dil hScl (hCpos c hc), hconst1 c hc, sub_self]
  have hvol : ∀ c, 0 < c → gaussVol (dil S c) = gaussVol S := fun c hc => by
    rw [gaussVol_dil hScl hc]; exact hall _ (inv_pos.2 hc)
  have hvolpos : 0 < gaussVol S := by
    unfold gaussVol
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun p => (Real.exp_pos _).le) integrable_gauss.integrableOn]
    have : Function.support (fun p : Sp Z => Real.exp (-1 * ‖p‖ ^ 2)) = univ :=
      Function.support_eq_univ fun p => (Real.exp_pos _).ne'
    rw [this, univ_inter]
    exact (isOpen_interior.measure_pos volume hint).trans_le (measure_mono interior_subset)
  -- the vertical direction lies in the cone
  have he : pt 0 1 ∈ M := by
    by_contra hne
    have hopen : IsOpen {x : Z | pt x 1 ∉ S} :=
      (hScl.preimage (f := fun x : Z => pt x 1) (by fun_prop)).isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 hne
    have hR : ∀ q ∈ N, q.2 ^ 2 ≤ δ⁻¹ ^ 2 * ‖q.1‖ ^ 2 := by
      rintro ⟨x, z⟩ hq
      have hz : 0 ≤ z := hpos _ hq
      rcases hz.eq_or_lt with rfl | hz
      · change (0 : ℝ) ^ 2 ≤ δ⁻¹ ^ 2 * ‖x‖ ^ 2
        rw [zero_pow two_ne_zero]; positivity
      have h1 : pt (z⁻¹ • x) 1 ∈ S := by
        have := M.smul_mem hq (inv_pos.2 hz).le
        have heq : z⁻¹ • WithLp.toLp 2 (x, z) = pt (z⁻¹ • x) 1 :=
          sp_ext rfl (inv_mul_cancel₀ hz.ne')
        rwa [heq] at this
      have h2 : δ ≤ ‖z⁻¹ • x‖ := by
        by_contra! hlt
        exact hball (mem_ball_zero_iff.2 hlt) h1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hz.le] at h2
      have h3 : z ≤ δ⁻¹ * ‖x‖ := by
        rw [← div_eq_inv_mul, le_div_iff₀ hδ]
        have := mul_le_mul_of_nonneg_left h2 hz.le
        rwa [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul] at this
      calc z ^ 2 ≤ (δ⁻¹ * ‖x‖) ^ 2 := by gcongr
        _ = _ := by ring
    let G : Z × ℝ → ℝ := fun q => Real.exp (-(1 / 2) * ‖q.1‖ ^ 2) * Real.exp (-(δ ^ 2 / 2) * q.2 ^ 2)
    have hG : Integrable G := integrable_gauss_prod (by norm_num) (by positivity)
    have hle : ∀ t, 0 < t → gaussInt N (t ^ 2) ≤ ∫ q, G q := fun t ht => by
      calc gaussInt N (t ^ 2) ≤ ∫ q in N, G q := by
            refine setIntegral_mono_on
              (integrable_gauss_prod one_pos (by positivity)).integrableOn hG.integrableOn hNm ?_
            intro q hq
            simp only [G, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have h1 := hR q hq
            have h2 : δ ^ 2 * q.2 ^ 2 ≤ ‖q.1‖ ^ 2 := by
              calc _ ≤ δ ^ 2 * (δ⁻¹ ^ 2 * ‖q.1‖ ^ 2) := by gcongr
                _ = _ := by field_simp
            have h3 : 0 ≤ t ^ 2 * q.2 ^ 2 := by positivity
            linarith
        _ ≤ ∫ q, G q := setIntegral_le_integral hG
            (Eventually.of_forall fun q => by simp only [G, Pi.zero_apply]; positivity)
    have hI : 0 ≤ ∫ q, G q := integral_nonneg fun q => by simp only [G, Pi.zero_apply]; positivity
    set K := ∫ q, G q
    have ht : 0 < gaussVol S / (2 * (K + 1)) := by positivity
    have h1 := hall _ ht
    have h2 := mul_le_mul_of_nonneg_left (hle _ ht) ht.le
    have h3 : gaussVol S / (2 * (K + 1)) * K < gaussVol S := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨he, ?_⟩
  -- dilation by `c ≥ 1` does not change the cone
  have hsub : ∀ c, 1 ≤ c → dil S c ⊆ S := by
    intro c hc
    have hle : S ⊆ dil S c := fun p hp => by
      have h1 := M.add_mem hp (M.smul_mem he
        (mul_nonneg (by linarith : 0 ≤ c - 1) (hpos p hp)))
      have heq : pt p.fst (c * p.snd) = p + ((c - 1) * p.snd) • pt 0 1 := by
        refine sp_ext ?_ ?_
        · change p.fst = p.fst + (_ : ℝ) • (0 : Z)
          rw [smul_zero, add_zero]
        · change c * p.snd = p.snd + ((c - 1) * p.snd) * 1
          ring
      change pt p.fst (c * p.snd) ∈ M
      rwa [heq]
    by_contra hns
    obtain ⟨p, hp, hpS⟩ := not_subset.1 hns
    have hDcl := isClosed_dil hScl c
    have hDconv : Convex ℝ (dil S c) := by
      intro p hp q hq a b ha hb hab
      have := hSconv hp hq ha hb hab
      change pt _ _ ∈ S
      convert this using 1
      refine sp_ext rfl ?_
      change c * (a * p.snd + b * q.snd) = a * (c * p.snd) + b * (c * q.snd)
      ring
    have hp' : p ∈ closure (interior (dil S c)) := by
      rw [hDconv.closure_interior_eq_closure_of_nonempty_interior (hint.mono (interior_mono hle)),
        hDcl.closure_eq]
      exact hp
    obtain ⟨q, hqS, hqD⟩ := mem_closure_iff.1 hp' _ hScl.isOpen_compl hpS
    have hU : IsOpen (interior (dil S c) ∩ Sᶜ) := isOpen_interior.inter hScl.isOpen_compl
    have h1 : gaussVol (dil S c) = gaussVol S + gaussVol (dil S c \ S) := by
      unfold gaussVol
      rw [← setIntegral_union disjoint_sdiff_right (hDcl.measurableSet.diff hScl.measurableSet)
        integrable_gauss.integrableOn integrable_gauss.integrableOn, union_sdiff_cancel hle]
    have h2 : 0 < gaussVol (dil S c \ S) := by
      unfold gaussVol
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun p => (Real.exp_pos _).le) integrable_gauss.integrableOn]
      have : Function.support (fun p : Sp Z => Real.exp (-1 * ‖p‖ ^ 2)) = univ :=
        Function.support_eq_univ fun p => (Real.exp_pos _).ne'
      rw [this, univ_inter]
      exact (hU.measure_pos volume ⟨q, hqD, hqS⟩).trans_le
        (measure_mono fun r hr => ⟨interior_subset hr.1, hr.2⟩)
    linarith [hvol c (by linarith)]
  intro p hp
  have h1 : Tendsto (fun n : ℕ => pt p.fst (1 / ((n : ℝ) + 1) * p.snd)) atTop (𝓝 (pt p.fst 0)) := by
    have h2 : Continuous fun z : ℝ => pt p.fst (z * p.snd) := by fun_prop
    have h3 := (h2.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using h3
  refine hScl.mem_of_tendsto h1 (Eventually.of_forall fun n => ?_)
  refine hsub ((n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ?_
  change pt _ (((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * p.snd)) ∈ S
  have : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) * p.snd) = p.snd := by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [this]
  exact hp

end RigidFunctions
