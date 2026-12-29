import Conjectures.NormalityBeyondPisot.HostSampling
import Conjectures.NormalityBeyondPisot.HostStep
import Conjectures.NormalityBeyondPisot.GreedyIdentify

/-!
# Equidistribution in an independent base

The joint limits of the observed process of a positive entropy source satisfy the resampling
criterion, their `X` marginal is the Parry measure, and the orbit in the second base
equidistributes.
-/

open MeasureTheory Filter Topology Set Real Asymptotics ProbabilityTheory
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

open Sampling

/-- The entropy of an observable depends only on its law. -/
lemma H_map {Ω F ι : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → F} (hV : Measurable V)
    {W : F → ι} (hW : Measurable W) : H (P.map V) ⊥ W = H P ⊥ fun ω => W (V ω) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hV.aemeasurable).2 inferInstance
  have h := H_comap (P := P.map V) (P' := P) (S := V) ⟨hV, rfl⟩ (m := ⊥) bot_le hW
  rw [MeasurableSpace.comap_bot] at h
  exact h.symm

/-- The information of a coordinate depends only on the joint law. -/
lemma info_map {Ω F A ι : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace A] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → F}
    (hV : Measurable V) {W : F → ι} (hW : Measurable W) {U : F → A} (hU : Measurable U) :
    info (P.map V) (MeasurableSpace.comap U inferInstance) ⊥ W
      = info P (MeasurableSpace.comap (fun ω => U (V ω)) inferInstance) ⊥ fun ω => W (V ω) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hV.aemeasurable).2 inferInstance
  have h := H_comap (P := P.map V) (P' := P) (S := V) ⟨hV, rfl⟩
    (m := ⊥ ⊔ MeasurableSpace.comap U inferInstance) (sup_le bot_le hU.comap_le) hW
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_bot, MeasurableSpace.comap_comp] at h
  rw [info, info, H_map hV hW, ← h]; rfl

namespace DigitSource

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {a b : ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P] {S : Ω → Ω} {y : Ω → ℝ} {E : ℕ → Ω → Fin (⌊a⌋₊ + 1)} {lam : Ω → Law}
  (h : DigitSource a P S y E lam) (hb : 1 < b)
include h

/-- Almost every point avoids a countable set along its whole orbit. -/
lemma avoid {A : Set ℝ} (hA : A.Countable) : ∀ᵐ ω ∂P, ∀ i, (greedy a)^[i] (y ω) ∉ A := by
  refine ae_all_iff.2 fun i => ?_
  have h1 : ∀ᵐ ω ∂P, y ω ∉ A := by
    have := h.atomless_y
    exact ae_of_ae_map h.measurable_y.aemeasurable (measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero (P.map y)))
  filter_upwards [(h.ergodic.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae h1] with ω hω
  rwa [← h.y_iterate]

include hb

variable [StandardBorelSpace Ω] [Nonempty Ω]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
/-- The conclusions of the domination for one joint limit. -/
lemma limit_facts {Q : Measure (ℝ × Law × ℝ × ℝ)} [IsProbabilityMeasure Q]
    (hdom : Q.map (fun q => (q.2.1, q.2.2.2)) ≤ ENNReal.ofReal (domConst a b) • P.map fun ω => (lam ω, y ω)) :
    (∀ p : Law × ℝ → Prop, MeasurableSet {q | p q} → (∀ᵐ ω ∂P, p (lam ω, y ω)) → ∀ᵐ q ∂Q, p (q.2.1, q.2.2.2)) ∧
    (fun n : ℕ => info Q (MeasurableSpace.comap (fun q => q.2.1) inferInstance) ⊥
      (fun q => cell n q.2.2.2)) =o[atTop] fun n : ℕ => (n : ℝ) := by
  have hC := h.domConst_pos hb
  have hpm : Measurable fun ω => (lam ω, y ω) := h.measurable_lam.prodMk h.measurable_y
  have hproj : Measurable fun q : ℝ × Law × ℝ × ℝ => (q.2.1, q.2.2.2) := by fun_prop
  have h1 := (Measure.isProbabilityMeasure_map_iff (μ := P) hpm.aemeasurable).2 inferInstance
  have h2 := (Measure.isProbabilityMeasure_map_iff (μ := Q) hproj.aemeasurable).2 inferInstance
  refine ⟨fun p hp hae => ?_, ?_⟩
  · refine (ae_map_iff hproj.aemeasurable hp).1 ?_
    have h3 : ∀ᵐ q ∂(P.map fun ω => (lam ω, y ω)), p q := (ae_map_iff hpm.aemeasurable hp).2 hae
    exact ((Measure.absolutelyContinuous_of_le hdom).trans Measure.smul_absolutelyContinuous).ae_le h3
  · have h3 : (fun n : ℕ => log (domConst a b) + domConst a b * (info (P.map fun ω => (lam ω, y ω))
        (MeasurableSpace.comap Prod.fst inferInstance) ⊥ (fun q => cell n q.2) + 1))
        =o[atTop] fun n : ℕ => (n : ℝ) := by
      have hc : ∀ c : ℝ, (fun _ : ℕ => c) =o[atTop] fun n : ℕ => (n : ℝ) := fun c =>
        isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop))
      exact (hc _).add ((h.info_isLittleO.add (hc 1)).const_mul_left _)
    refine (IsBigO.of_norm_le fun n => ?_).trans_isLittleO h3
    have hcm : Measurable fun q : Law × ℝ => cell n q.2 := (measurable_cell n).comp measurable_snd
    have h4 := info_le_of_le (P := P.map fun ω => (lam ω, y ω)) (lam := Prod.fst) measurable_fst hC hdom hcm
    rw [info_map hproj hcm measurable_fst] at h4
    have hl : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.1 := by fun_prop
    have hc' : Measurable fun q : ℝ × Law × ℝ × ℝ => cell n q.2.2.2 := (measurable_cell n).comp (by fun_prop)
    rw [Real.norm_of_nonneg (info_nonneg bot_le hl.comap_le hc')]
    exact h4

/-- **The marginal of every joint limit is the Parry measure.** -/
theorem limit_marginal (hirr : Irrational (logb b a)) {f : ℝ → ℝ} {u : ℝ} (hf' : deriv f u ≠ 0)
    {l : Filter ℕ} [l.NeBot] [l.IsCountablyGenerated] (hl : l ≤ atTop) {Q : Measure (ℝ × Law × ℝ × ℝ)}
    [IsProbabilityMeasure Q] (hbox : ∀ᵐ q ∂Q, q ∈ obsBox a b)
    (hQ : IsTimeLimit (given P y) u (h.obs b f) l Q)
    (hdom : Q.map (fun q => (q.2.1, q.2.2.2)) ≤ ENNReal.ofReal (domConst a b) • P.map fun ω => (lam ω, y ω))
    (hac : Q.map (shear b (deriv f u)) ≪ (Q.map fun q => (shear b (deriv f u) q).1) ⊗ₘ lawKernel)
    (hobs : ∀ k, Measurable (h.obs b f k)) : Q.map (fun q => q.2.2.1) = parry b := by
  have ha := h.one_lt
  have hb0 : 0 < b := by linarith
  have hl0 : 0 < logb b a := h.logb_pos hb
  have hC := h.domConst_pos hb
  obtain ⟨hF, hinfo⟩ := h.limit_facts hb hdom
  have hpm : Measurable fun ω => (lam ω, y ω) := h.measurable_lam.prodMk h.measurable_y
  have hρ := (Measure.isProbabilityMeasure_map_iff (μ := P) hpm.aemeasurable).2 inferInstance
  have hproj : Measurable fun q : ℝ × Law × ℝ × ℝ => (q.2.1, q.2.2.2) := by fun_prop
  have ht : Q.map (fun q => q.1) = unif (logb b a) := h.limit_phase hb hirr hl hQ
  -- the conditional laws have no atoms
  have hlam : ∀ᵐ q ∂Q, NullSingletonClass (ofLaw q.2.1) := by
    obtain ⟨η, hη, h1⟩ := h.exists_rate
    have hdom' : Q.map (fun q => q.2.1) ≪ P.map lam := by
      have h2 := ((Measure.absolutelyContinuous_of_le hdom).trans Measure.smul_absolutelyContinuous).map
        measurable_fst
      rwa [Measure.map_map measurable_fst hproj, Measure.map_map measurable_fst hpm] at h2
    exact ae_of_ae_map (f := fun q : ℝ × Law × ℝ × ℝ => q.2.1) (by fun_prop) (hdom'.ae_le h.atomless_lam)
  obtain ⟨hXat, hYat⟩ := Sampling.atomless_of_ac hb0 hf' hac hlam
  -- almost sure positions
  have hY : ∀ᵐ q ∂Q, q.2.2.2 ∈ Ico (0 : ℝ) 1 :=
    hF (fun p => p.2 ∈ Ico (0 : ℝ) 1) (measurable_snd measurableSet_Ico) (Eventually.of_forall h.mem)
  have havoidX : ∀ A : Set ℝ, A.Countable → ∀ᵐ q ∂Q, q.2.2.1 ∉ A := fun A hA =>
    ae_of_ae_map (f := fun q : ℝ × Law × ℝ × ℝ => q.2.2.1) (by fun_prop)
      (measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero _))
  have hX : ∀ᵐ q ∂Q, q.2.2.1 ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [hbox, havoidX {1} (countable_singleton 1)] with q hq h1
    exact ⟨hq.2.2.1.1, lt_of_le_of_ne hq.2.2.1.2 h1⟩
  have havoidt : ∀ A : Set ℝ, A.Countable → ∀ᵐ q ∂Q, q.1 ∉ A := fun A hA => by
    have h1 : ∀ᵐ s ∂(Q.map fun q => q.1), s ∉ A := by
      rw [ht]
      exact Measure.smul_absolutelyContinuous.ae_le (measure_eq_zero_iff_ae_notMem.1 (hA.measure_zero _))
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have htm : ∀ᵐ q ∂Q, q.1 ∈ Ico (0 : ℝ) (logb b a) := by
    filter_upwards [ae_mem_Icc_of_map measurable_fst ht, havoidt {logb b a} (countable_singleton _)] with q hq h1
    exact ⟨hq.1, lt_of_le_of_ne hq.2 h1⟩
  -- the reduced triple and its invariance
  set pr : ℝ × Law × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2.2.1, q.2.2.2) with hpr
  have hprc : Continuous pr := by fun_prop
  have hM := (Measure.isProbabilityMeasure_map_iff (μ := Q) hprc.measurable.aemeasurable).2 inferInstance
  have hQ3 : IsTimeLimit (given P y) u (fun k ω => pr (h.obs b f k ω)) l (Q.map pr) :=
    hQ.map hobs hl hprc.measurable (Eventually.of_forall fun q => hprc.continuousAt)
  have hcount : ∀ c : ℝ, c ≠ 0 → {x : ℝ | ∃ n : ℤ, c * x = n}.Countable := by
    intro c hc
    refine (countable_range fun n : ℤ => (n : ℝ) / c).mono ?_
    rintro x ⟨n, hn⟩
    exact ⟨n, by simp only; rw [← hn]; field_simp⟩
  have hcountt : {t : ℝ | ∃ n : ℕ, (t + 1) / logb b a = n}.Countable := by
    refine (countable_range fun n : ℕ => (n : ℝ) * logb b a - 1).mono ?_
    rintro x ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simp only; rw [← hn]; field_simp; ring
  have hYavoid : ∀ᵐ q ∂Q, ∀ i, (greedy a)^[i] q.2.2.2 ∉ {x : ℝ | ∃ n : ℤ, a * x = n} := by
    have hcs := hcount a (by linarith)
    refine hF (fun p => ∀ i, (greedy a)^[i] p.2 ∉ {x : ℝ | ∃ n : ℤ, a * x = n}) ?_ (h.avoid hcs)
    have e : {q : Law × ℝ | ∀ i, (greedy a)^[i] q.2 ∉ {x : ℝ | ∃ n : ℤ, a * x = n}}
        = ⋂ i, (fun q : Law × ℝ => (greedy a)^[i] q.2) ⁻¹' {x : ℝ | ∃ n : ℤ, a * x = n}ᶜ := by
      ext q; simp
    rw [e]
    exact MeasurableSet.iInter fun i =>
      ((measurable_greedy a).iterate i).comp measurable_snd hcs.measurableSet.compl
  have hinv : MeasurePreserving (jointStep a b (logb b a)) (Q.map pr) (Q.map pr) := by
    refine ⟨measurable_jointStep _ _ _, hQ3.invariant (fun k => hprc.measurable.comp (hobs k)) hl
      (measurable_jointStep _ _ _) ?_ fun k _ => Eventually.of_forall fun ω => ?_⟩
    · have hall : ∀ᵐ q ∂Q, (0 ≤ (pr q).1 ∧ (pr q).1 ∉ {t : ℝ | ∃ n : ℕ, (t + 1) / logb b a = n}) ∧
          (pr q).2.1 ∉ {x : ℝ | ∃ n : ℤ, b * x = n} ∧
          ∀ i, (greedy a)^[i] (pr q).2.2 ∉ {x : ℝ | ∃ n : ℤ, a * x = n} := by
        filter_upwards [htm, havoidt _ hcountt, havoidX _ (hcount b hb0.ne'), hYavoid] with q h1 h2 h3 h4
        exact ⟨⟨h1.1, h2⟩, h3, h4⟩
      have hset : MeasurableSet {q : ℝ × ℝ × ℝ | (0 ≤ q.1 ∧ q.1 ∉ {t : ℝ | ∃ n : ℕ, (t + 1) / logb b a = n}) ∧
          q.2.1 ∉ {x : ℝ | ∃ n : ℤ, b * x = n} ∧
          ∀ i, (greedy a)^[i] q.2.2 ∉ {x : ℝ | ∃ n : ℤ, a * x = n}} := by
        have e : {q : ℝ × ℝ × ℝ | ∀ i, (greedy a)^[i] q.2.2 ∉ {x : ℝ | ∃ n : ℤ, a * x = n}}
            = ⋂ i, (fun q : ℝ × ℝ × ℝ => (greedy a)^[i] q.2.2) ⁻¹' {x : ℝ | ∃ n : ℤ, a * x = n}ᶜ := by
          ext q; simp
        have h1 : MeasurableSet {q : ℝ × ℝ × ℝ | ∀ i, (greedy a)^[i] q.2.2 ∉ {x : ℝ | ∃ n : ℤ, a * x = n}} := by
          rw [e]
          exact MeasurableSet.iInter fun i => ((measurable_greedy a).iterate i).comp
            (measurable_snd.comp measurable_snd) (hcount a (by linarith)).measurableSet.compl
        exact ((measurable_fst measurableSet_Ici).inter (measurable_fst hcountt.measurableSet.compl)).inter
          (((measurable_fst.comp measurable_snd) (hcount b hb0.ne').measurableSet.compl).inter h1)
      filter_upwards [(ae_map_iff hprc.measurable.aemeasurable hset).2 hall] with q hq
      exact continuousAt_jointStep hl0 hq.1.1 (fun n hn => hq.1.2 ⟨n, hn⟩) (fun n hn => hq.2.1 ⟨n, hn⟩)
        fun i n hn => hq.2.2 i ⟨n, hn⟩
    · change pr (h.obs b f (k + 1) ω) = jointStep a b (logb b a) (pr (h.obs b f k ω))
      simp only [hpr, h.obs_eq, jointStep]
      have e0 : ∀ k : ℕ, rot (logb b a) k = 0 + (k : ℝ) - total (logb b a) 0 k * logb b a := fun k => by
        rw [rot, total, zero_add]
      have e1 : turns (logb b a) (rot (logb b a) k) + natDepth a b k = natDepth a b (k + 1) := by
        have := turns_total hl0 0 k
        rw [← e0] at this
        simpa [total, natDepth] using this
      rw [Function.iterate_succ_apply', ← Function.iterate_add_apply, e1]
      refine Prod.ext ?_ rfl
      simp only
      rw [rot, rot]
      have e2 : (⌊((k + 1 : ℕ) : ℝ) / logb b a⌋₊ : ℝ)
          = turns (logb b a) (rot (logb b a) k) + ⌊(k : ℝ) / logb b a⌋₊ := by
        exact_mod_cast e1.symm
      rw [e2, ← rot]
      push_cast; rw [rot]; ring
  -- the resampling hypotheses
  obtain ⟨η, hη, hrate⟩ := h.exists_rate
  have hR : Resampling Q (fun q => q.1) (fun q => q.2.2.1) (fun q => q.2.2.2) (fun q => q.2.1) ofLaw b
      (deriv f u) (logb b a) (η / (2 * log a)) :=
    { measurable_t := by fun_prop
      measurable_X := by fun_prop
      measurable_Y := by fun_prop
      measurable_lam := by fun_prop
      one_lt := hb
      slope := hf'
      length := hl0
      exponent := div_pos hη (mul_pos two_pos (log_pos ha))
      uniform := ht
      mem_X := hX.mono fun q hq => ⟨hq.1, hq.2.le⟩
      mem_Y := hY.mono fun q hq => ⟨hq.1, hq.2.le⟩
      ac := hac
      regular := by
        intro ε hε
        obtain ⟨m₀, hm₀⟩ := exists_decaySet hrate (div_pos hε hC)
        refine ⟨decaySet a η m₀, measurableSet_decaySet a η m₀, ?_, ?_⟩
        · have h1 := Measure.le_iff'.1 hdom (decaySet a η m₀)ᶜ
          rw [Measure.map_apply hproj (measurableSet_decaySet a η m₀).compl, Measure.smul_apply, smul_eq_mul] at h1
          have h2 := ENNReal.toReal_mono (by finiteness) h1
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at h2
          refine le_trans h2 ?_
          have h3 := mul_le_mul_of_nonneg_left hm₀ hC.le
          rwa [mul_div_cancel₀ _ hC.ne'] at h3
        · obtain ⟨C, hCb⟩ := decaySet_holder ha hη m₀
          exact ⟨C, Eventually.of_forall fun L => hCb L⟩ }
  have hXm : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.1 := by fun_prop
  have hYm : Measurable fun q : ℝ × Law × ℝ × ℝ => q.2.2.2 := by fun_prop
  have hprm := hprc.measurable
  have hinfo2 := info_jointStep_isLittleO ha hb hirr hinv
    ((ae_map_iff hprm.aemeasurable (measurable_fst measurableSet_Ico)).2 htm)
    ((ae_map_iff hprm.aemeasurable ((measurable_fst.comp measurable_snd) measurableSet_Ico)).2 hX)
    ((ae_map_iff hprm.aemeasurable ((measurable_snd.comp measurable_snd) measurableSet_Ico)).2 hY)
  have hent := resampling_criterion_const hR hinfo (by
    refine hinfo2.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
    exact info_map hprm (((measurable_cell n).comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_cell n).comp (measurable_snd.comp measurable_snd))) measurable_fst)
  have hXp := (Measure.isProbabilityMeasure_map_iff (μ := Q) hXm.aemeasurable).2 inferInstance
  refine eq_parry_of_entropy hb ?_ ?_ ?_
  · exact (ae_map_iff hXm.aemeasurable measurableSet_Ico).2 hX
  · have h1 := congrArg (Measure.map fun q : ℝ × ℝ × ℝ => q.2.1) hinv.map_eq
    have h2 : Measurable fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
    rw [Measure.map_map h2 (measurable_jointStep _ _ _),
      Measure.map_map (h2.comp (measurable_jointStep _ _ _)) hprm, Measure.map_map h2 hprm] at h1
    rw [Measure.map_map (measurable_greedy b) hXm]
    exact h1
  · refine hent.congr fun n => ?_
    rw [H_map hXm (measurable_cell n)]

/-- **Equidistribution for a digit source.** -/
theorem equidistributes (hirr : Irrational (logb b a)) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf' : ∀ u, deriv f u ≠ 0) :
    ∀ᵐ u ∂(P.map y), Equidistributes (fun k => (greedy b)^[k] (f u)) (parry b) := by
  have hs := h.sampling hb hf hf'
  filter_upwards [hs.branch_lemma, h.limit_dominated hb f, hs.ae_fibre] with u h1 h2 h3
  refine hs.equidistributes_of_limits h3 fun φ hφ Q hQ hbox hlim => ?_
  have hne : (map φ atTop).NeBot := inferInstance
  exact h.limit_marginal hb hirr (hf' u) hφ hbox hlim (h2 _ hne hφ Q hQ hlim) (h1 _ hne hφ Q hQ hlim)
    hs.measurable_observe

end DigitSource

end NormalityBeyondPisot
