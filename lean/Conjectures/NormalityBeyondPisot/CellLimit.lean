import Conjectures.NormalityBeyondPisot.SceneryJoint
import Conjectures.NormalityBeyondPisot.Frostman

/-!
# The joint limit of phase, conditional law and remainder

The limit of the averaged laws of `(t, λ_k, Y_k)` is a product of the uniform law with a law `ρ` of
pairs `(λ, Y)`. In `ρ` the variable `Y` has conditional law `λ`, the cylinders about `Y` have
exponentially small `λ`-mass, and `λ` is atomless.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory Real
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal BoundedContinuousFunction

namespace NormalityBeyondPisot

/-- The set of restriction in the normalized restriction of a scenery. -/
def resetSet : Set ((Scene × ℝ × ℝ) × ℝ) := {r | -r.1.2.1 ≤ r.2 ∧ r.2 < min r.1.2.2 1 - r.1.2.1}

lemma measurableSet_resetSet : MeasurableSet resetSet := by
  have h1 : Measurable fun r : (Scene × ℝ × ℝ) × ℝ => r.1.2.1 := by fun_prop
  have h2 : Measurable fun r : (Scene × ℝ × ℝ) × ℝ => r.1.2.2 := by fun_prop
  exact (measurableSet_le h1.neg measurable_snd).inter
    (measurableSet_lt measurable_snd ((h2.min measurable_const).sub h1))

lemma measurable_resetShift : Measurable fun r : (Scene × ℝ × ℝ) × ℝ => r.1.2.1 + r.2 := by fun_prop

lemma reset_eq (a : Scene × ℝ × ℝ) : reset a.1 a.2.1 a.2.2
    = cutLaw unitZero a.1 {v | (a, v) ∈ resetSet} fun v => (fun r : (Scene × ℝ × ℝ) × ℝ => r.1.2.1 + r.2) (a, v) := rfl

lemma measurable_reset : Measurable fun a : Scene × ℝ × ℝ => reset a.1 a.2.1 a.2.2 := by
  simp only [reset_eq]
  exact measurable_cutLaw unitZero measurable_fst measurableSet_resetSet measurable_resetShift

lemma continuousAt_reset {a : Scene × ℝ × ℝ} (h0 : onLine a.1 (Ico (-a.2.1) (min a.2.2 1 - a.2.1)) ≠ 0)
    (h1 : onLine a.1 {-a.2.1} = 0) (h2 : onLine a.1 {min a.2.2 1 - a.2.1} = 0) :
    ContinuousAt (fun a : Scene × ℝ × ℝ => reset a.1 a.2.1 a.2.2) a := by
  simp only [reset_eq]
  refine continuousAt_cutLaw unitZero continuousAt_fst measurableSet_resetSet measurable_resetShift (fun r hr => ?_) h0 ?_
  · have h3 := min_le_right r.1.2.2 1
    constructor <;> linarith [hr.1, hr.2]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2] with v hv1 hv2
    refine ⟨fun hf => ?_, by fun_prop⟩
    have hc1 : Continuous fun r : (Scene × ℝ × ℝ) × ℝ => -r.1.2.1 := by fun_prop
    have hc2 : Continuous fun r : (Scene × ℝ × ℝ) × ℝ => min r.1.2.2 1 - r.1.2.1 := by fun_prop
    rcases frontier_inter_subset _ _ hf with h3 | h3
    · exact hv1 (frontier_le_subset_eq hc1 continuous_snd h3.1).symm
    · exact hv2 (frontier_lt_subset_eq continuous_snd hc2 h3.2)

/-- For a fixed law the two end points avoid its atoms. -/
lemma jointLimit_avoid (b : ℝ) (L : Measure ℝ) [IsFiniteMeasure L] :
    ∀ᵐ r ∂(jointLimit b), L {-r.1} = 0 ∧ L {min r.2 1 - r.1} = 0 := by
  have hc : {t : ℝ | L {t} ≠ 0}.Countable := by
    refine (Measure.countable_meas_level_set_pos (μ := L) (g := id) measurable_id).mono fun t ht => ?_
    exact pos_iff_ne_zero.2 ht
  have hcm : MeasurableSet {r : ℝ × ℝ | L {-r.1} = 0 ∧ L {min r.2 1 - r.1} = 0} := by
    have e : {r : ℝ × ℝ | L {-r.1} = 0 ∧ L {min r.2 1 - r.1} = 0}
        = (fun r : ℝ × ℝ => -r.1) ⁻¹' {t : ℝ | L {t} ≠ 0}ᶜ ∩ (fun r => min r.2 1 - r.1) ⁻¹' {t : ℝ | L {t} ≠ 0}ᶜ := by
      ext r; simp
    rw [e]
    exact ((by fun_prop : Measurable fun r : ℝ × ℝ => -r.1) hc.measurableSet.compl).inter
      (((measurable_snd.min measurable_const).sub measurable_fst) hc.measurableSet.compl)
  rw [jointLimit, Measure.ae_sum_iff' hcm]
  intro l
  refine Measure.ae_smul_measure ?_ _
  have hm : Measurable fun v : ℝ => (v, (greedy b)^[l] 1) := measurable_id.prodMk measurable_const
  rw [piece, ae_map_iff hm.aemeasurable hcm]
  refine ae_restrict_of_ae ?_
  have h1 : ∀ c : ℝ, ∀ᵐ v ∂(volume : Measure ℝ), L {c - v} = 0 := fun c => by
    have h2 : {v : ℝ | L {c - v} ≠ 0}.Countable :=
      hc.preimage_of_injOn (f := fun v => c - v) fun v _ v' _ h => by simpa using h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h2.measure_zero volume)] with v hv
    simpa using hv
  filter_upwards [h1 0, h1 (min ((greedy b)^[l] 1) 1)] with v hv hv'
  exact ⟨by simpa using hv, hv'⟩

section limit

variable {Q : Measure Scene} [IsProbabilityMeasure Q] {b : ℝ}

/-- The law of the pair (conditional law, remainder) in the limit. -/
noncomputable def pairLimit (b : ℝ) (Q : Measure Scene) : Measure (Law × ℝ) :=
  (Q.prod (jointLimit b)).map fun a => (reset a.1 a.2.1 a.2.2, a.2.1)

/-- The good triples of scenery, remainder and image length. -/
lemma ae_good (hb : 1 < b) (hinv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q) :
    ∀ᵐ a ∂(Q.prod (jointLimit b)), (0 < a.2.1 ∧ a.2.1 < a.2.2 ∧ a.2.2 ≤ 1) ∧
      onLine a.1 (Ico (-a.2.1) (min a.2.2 1 - a.2.1)) ≠ 0 ∧
      onLine a.1 {-a.2.1} = 0 ∧ onLine a.1 {min a.2.2 1 - a.2.1} = 0 := by
  have hJ := isProbabilityMeasure_jointLimit hb
  have h1 : ∀ᵐ a ∂(Q.prod (jointLimit b)), 0 < a.2.1 ∧ a.2.1 < a.2.2 ∧ a.2.2 ≤ 1 :=
    Measure.quasiMeasurePreserving_snd.ae (jointLimit_ae)
  have h2 : ∀ᵐ a ∂(Q.prod (jointLimit b)), ∀ n : ℕ, onLine a.1 (ball 0 n) ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 fun n : ℕ => ae_ball_ne_zero (hinv (n : ℝ) (Nat.cast_nonneg n)))
  have h3 : ∀ᵐ a ∂(Q.prod (jointLimit b)), onLine a.1 {-a.2.1} = 0 ∧ onLine a.1 {min a.2.2 1 - a.2.1} = 0 := by
    have hm : ∀ F : ℝ × ℝ → ℝ, Measurable F → Measurable fun a : Scene × ℝ × ℝ => onLine a.1 {F a.2} := by
      intro F hF
      exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.comap (onLine : Kernel Scene ℝ)
        (Prod.fst : Scene × ℝ × ℝ → Scene) measurable_fst) (t := {q : (Scene × ℝ × ℝ) × ℝ | q.2 = F q.1.2})
        (measurableSet_eq_fun measurable_snd (hF.comp (by fun_prop)))
    have hset : MeasurableSet {a : Scene × ℝ × ℝ | onLine a.1 {-a.2.1} = 0 ∧ onLine a.1 {min a.2.2 1 - a.2.1} = 0} :=
      ((hm (fun r => -r.1) (by fun_prop)) (measurableSet_singleton 0)).inter
        ((hm (fun r => min r.2 1 - r.1) ((measurable_snd.min measurable_const).sub measurable_fst))
          (measurableSet_singleton 0))
    refine (Measure.measure_prod_null hset.compl).2 (Eventually.of_forall fun θ => ?_)
    exact jointLimit_avoid b (onLine θ)
  filter_upwards [h1, h2, h3] with a h1 h2 h3
  refine ⟨h1, fun h0 => ?_, h3⟩
  have hm : 0 < min a.2.1 (a.2.2 - a.2.1) := lt_min h1.1 (by linarith [h1.2.1])
  have hlim : Tendsto (fun n : ℕ => exp (-(n : ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hm)).exists
  refine h2 n (measure_mono_null (fun v hv => ?_) h0)
  rw [ball, zero_sub, zero_add] at hv
  rw [min_eq_left h1.2.2]
  constructor <;> linarith [hv.1, hv.2, min_le_left a.2.1 (a.2.2 - a.2.1), min_le_right a.2.1 (a.2.2 - a.2.1)]

lemma measurable_pairMap : Measurable fun a : Scene × ℝ × ℝ => (reset a.1 a.2.1 a.2.2, a.2.1) :=
  measurable_reset.prodMk (by fun_prop)

lemma isProbabilityMeasure_pairLimit (hb : 1 < b) : IsProbabilityMeasure (pairLimit b Q) := by
  have hJ := isProbabilityMeasure_jointLimit hb
  exact (Measure.isProbabilityMeasure_map_iff measurable_pairMap.aemeasurable).2 inferInstance

/-- **Decay of the limiting conditional laws at the limiting remainder.** -/
theorem exists_pair_decay (hb : 1 < b) (hinv : ∀ u, 0 ≤ u → MeasurePreserving (zoom u) Q Q)
    (herg : Ergodic (zoom (log b)) Q) (hQ : Q ≠ Measure.dirac pointScene) :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ q ∂(pairLimit b Q), q.2 ∈ Ico (0 : ℝ) 1 ∧
      ∀ᶠ m : ℕ in atTop, (ofLaw q.1).real (digCell b m q.2) ≤ exp (-(η * m)) := by
  have hJ := isProbabilityMeasure_jointLimit hb
  have hb0 : 0 < b := by linarith
  obtain ⟨η, hη, hdec⟩ := exists_centre_decay (log_pos hb) hinv herg hQ
  refine ⟨η / 2, by positivity, ?_⟩
  have hset : MeasurableSet (⋃ m₀, decaySet b (η / 2) m₀) := MeasurableSet.iUnion fun m => measurableSet_decaySet _ _ m
  have key : ∀ᵐ q ∂(pairLimit b Q), q ∈ ⋃ m₀, decaySet b (η / 2) m₀ := by
    refine (ae_map_iff measurable_pairMap.aemeasurable hset).2 ?_
    filter_upwards [ae_good hb hinv, Measure.quasiMeasurePreserving_fst.ae hdec] with a ha hd
    obtain ⟨h1, h0, -⟩ := ha
    set I := Ico (-a.2.1) (min a.2.2 1 - a.2.1) with hI
    have hc : 0 < (onLine a.1).real I := ENNReal.toReal_pos h0 (measure_ne_top _ _)
    have hlim : Tendsto (fun m : ℕ => ((onLine a.1).real I)⁻¹ * exp (-(η / 2 * m))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℕ => exp (-(η / 2 * m))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
      simpa using h2.const_mul ((onLine a.1).real I)⁻¹
    have hev : ∀ᶠ m : ℕ in atTop, (ofLaw (reset a.1 a.2.1 a.2.2)).real (digCell b m a.2.1) ≤ exp (-(η / 2 * m)) := by
      filter_upwards [hd, hlim.eventually (gt_mem_nhds one_pos)] with m hm hm1
      have hon : ofLaw (reset a.1 a.2.1 a.2.2) = (onLine a.1 I)⁻¹ • ((onLine a.1).restrict I).map fun v => a.2.1 + v := by
        refine onLine_cutLaw (by fun_prop) measurableSet_Ico (fun v hv => ?_) h0
        have := min_le_right a.2.2 1
        constructor <;> linarith [hv.1, hv.2]
      have hsub : digCell b m a.2.1 ⊆ Icc (a.2.1 - exp (-(m * log b))) (a.2.1 + exp (-(m * log b))) := by
        intro z hz
        have hz2 : digs b m z = digs b m a.2.1 := hz.2
        have h3 := iterate_sub hb hz.1.1 h1.1.le hz2
        have h4 := iterate_greedy_mem b ⟨hz.1.1, hz.1.2.le⟩ m
        have h5 := iterate_greedy_mem b ⟨h1.1.le, h1.2.1.le.trans h1.2.2⟩ m
        have e : exp (-(m * log b)) = (b ^ m)⁻¹ := by rw [exp_neg, exp_nat_mul, exp_log hb0]
        have hbm : 0 < b ^ m := by positivity
        have h6 : z - a.2.1 = (b ^ m)⁻¹ * ((greedy b)^[m] z - (greedy b)^[m] a.2.1) := by
          rw [h3, inv_mul_cancel_left₀ hbm.ne']
        have h7 : 0 < (b ^ m)⁻¹ := by positivity
        rw [e]
        constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2]
      have h2 : (ofLaw (reset a.1 a.2.1 a.2.2)).real (digCell b m a.2.1)
          ≤ ((onLine a.1).real I)⁻¹ * (onLine a.1).real (ball 0 (m * log b)) := by
        refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
        rw [hon, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
          Measure.map_apply (by fun_prop) measurableSet_Icc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.restrict_apply_le _ _).trans (measure_mono fun v hv => ?_))
        rw [ball, zero_sub, zero_add]
        constructor <;> linarith [hv.1, hv.2]
      refine h2.trans ?_
      have e2 : exp (-(η * m)) = exp (-(η / 2 * m)) * exp (-(η / 2 * m)) := by rw [← exp_add]; congr 1; ring
      calc _ ≤ ((onLine a.1).real I)⁻¹ * (exp (-(η / 2 * m)) * exp (-(η / 2 * m))) := by
            rw [← e2]; exact mul_le_mul_of_nonneg_left hm (by positivity)
        _ = (((onLine a.1).real I)⁻¹ * exp (-(η / 2 * m))) * exp (-(η / 2 * m)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (exp_nonneg _) hm1.le
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev
    exact mem_iUnion.2 ⟨m₀, ⟨h1.1.le, h1.2.1.trans_le h1.2.2⟩, hm₀⟩
  filter_upwards [key] with q hq
  obtain ⟨m₀, h1, h2⟩ := mem_iUnion.1 hq
  exact ⟨h1, eventually_atTop.2 ⟨m₀, h2⟩⟩

end limit

end NormalityBeyondPisot
