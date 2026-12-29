import Conjectures.BugeaudCantorSelfNormal.Rigidity
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Equidistribution from affine domination

If the orbit averages of nonnegative test functions are bounded by averages over affine images of
a self-similar law, with slopes in a compact subset of `(0, ∞)`, bounded intercepts and bounded
total mass, then the orbit equidistributes for the Rényi–Parry probability.
-/

open MeasureTheory Filter Topology Finset PisotRajchmanNormality
open scoped ENNReal NNReal BoundedContinuousFunction

namespace BugeaudCantorSelfNormal

/-- Inequalities between integrals of nonnegative test functions give absolute continuity. -/
lemma absolutelyContinuous_of_integral_le {ν η : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (h : ∀ g : ℝ →ᵇ ℝ, (∀ x, 0 ≤ g x) → ∫ x, g x ∂ν ≤ ∫ x, g x ∂η) : ν ≪ η := by
  have key : ∀ K : Set ℝ, IsClosed K → ν K ≤ η K := by
    intro K hK
    refine le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK ν)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK η) fun n => ?_
    set f := hK.apprSeq n
    have h1 := h (.ofNormedAddCommGroup (fun x => (f x : ℝ)) (by fun_prop) 1 fun x => by
      rw [Real.norm_of_nonneg (f x).coe_nonneg]
      exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hK n x) fun x => (f x).coe_nonneg
    have h2 : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], ∫⁻ x, f x ∂ρ ≠ ⊤ := fun ρ _ =>
      (f.lintegral_lt_top_of_nnreal ρ).ne
    rw [← ENNReal.toReal_le_toReal (h2 ν) (h2 η), f.toReal_lintegral_coe_eq_integral,
      f.toReal_lintegral_coe_eq_integral]
    exact h1
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [hs.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro K hK hKc
  exact le_antisymm ((key K hKc.isClosed).trans (measure_mono_null hK h0).le) zero_le

lemma continuousAt_greedy {b : ℝ} (hb : 1 < b) {x : ℝ}
    (hx : x ∉ Set.range fun m : ℤ => (m : ℝ) / b) : ContinuousAt (greedy b) x := by
  have h4 : ∀ m : ℤ, b * x ≠ m := fun m hm => hx ⟨m, by
    have : b ≠ 0 := by linarith
    simp only
    rw [← hm]; field_simp⟩
  have h5 : ContinuousAt (Int.fract : ℝ → ℝ) (b * x) := continuousAt_fract (h4 _)
  exact ContinuousAt.comp (f := fun t => b * t) h5 (by fun_prop)

/-- The average of a test function over an affine image, as a function of the affine map. -/
noncomputable def affAvg (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ →ᵇ ℝ) : ℝ × ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun z => ∫ y, g (z.1 * y + z.2) ∂μ)
    (continuous_of_dominated (bound := fun _ => ‖g‖) (fun z => by
      exact (g.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (fun z => ae_of_all _ fun y => g.norm_coe_le_norm _) (integrable_const _)
      (ae_of_all _ fun y => g.continuous.comp (by fun_prop))) ‖g‖
    fun z => (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => g.norm_coe_le_norm _)).trans
      (by simp)

lemma affAvg_apply (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ →ᵇ ℝ) (z : ℝ × ℝ) :
    affAvg μ g z = ∫ y, g (z.1 * y + z.2) ∂μ := rfl

lemma integral_affineMix (Pi : Measure (ℝ × ℝ)) [IsFiniteMeasure Pi] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (g : ℝ →ᵇ ℝ) :
    ∫ x, g x ∂(affineMix Pi μ) = ∫ z, affAvg μ g z ∂Pi := by
  rw [affineMix, integral_map (by fun_prop) g.continuous.aestronglyMeasurable, integral_prod]
  · rfl
  · exact Integrable.of_bound (g.continuous.comp (by fun_prop)).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun y => g.norm_coe_le_norm _)

instance (Pi : Measure (ℝ × ℝ)) [IsFiniteMeasure Pi] (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsFiniteMeasure (affineMix Pi μ) := by unfold affineMix; infer_instance

/-- Probabilities carried by a compact set have convergent subsequences. -/
lemma exists_subseq {X : Type*} [MeasurableSpace X] [MetricSpace X] [SecondCountableTopology X]
    [CompleteSpace X] [BorelSpace X] {Q : Set X} (hQ : IsCompact Q) (μs : ℕ → ProbabilityMeasure X)
    (h : ∀ n, (μs n : Measure X) Qᶜ = 0) : ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μs ∘ φ) atTop (𝓝 ν) ∧ (ν : Measure X) Qᶜ = 0 := by
  have hcomp : IsCompact (closure (Set.range μs)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    refine fun ε _ => ⟨Q, hQ, ?_⟩
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    rw [h]; exact bot_le
  obtain ⟨ν, -, φ, hφ, hν⟩ := hcomp.tendsto_subseq (x := μs) fun n => subset_closure ⟨_, rfl⟩
  refine ⟨ν, φ, hφ, hν, ?_⟩
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hQ.isClosed.isOpen_compl
  simpa [h] using h1

/-- **Equidistribution from affine domination.** -/
theorem equidistributes_of_domination (hSh : ShmerkinConvolution) {n : ℕ} {p u : Fin n → ℝ} {r : ℝ}
    (hp : Weights p) (hn : 2 ≤ n) (hu : Function.Injective u) (hr0 : 0 < r) (hr1 : r < 1)
    (hsep : ExpSep r u) {b : ℝ} (hb : 1 < b) (hirr : Irrational (Real.log b / Real.log r))
    [IsProbabilityMeasure (ssLaw p r u)] {x₀ : ℝ} {q : ℕ → Measure (ℝ × ℝ)}
    [∀ n, IsFiniteMeasure (q n)] {a₀ a₁ T₀ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hT₀ : 0 ≤ T₀)
    (hqR : ∀ n, q n (Set.Icc a₀ a₁ ×ˢ Set.Icc (-T₀) T₀)ᶜ = 0) {M : ℝ}
    (hM : ∀ N, avg (fun n => (q n).real Set.univ) N ≤ M)
    (hdom : ∀ g : ℝ →ᵇ ℝ, (∀ x, 0 ≤ g x) → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ N, avg (fun n => g ((greedy b)^[n] x₀)) N
        ≤ avg (fun n => ∫ z, affAvg (ssLaw p r u) g z ∂(q n)) N + e N) :
    Equidistributes (fun n => (greedy b)^[n] x₀) (parry b) := by
  have hP := isProbabilityMeasure_parry hb
  set μ := ssLaw p r u with hμ
  set R := Set.Icc a₀ a₁ ×ˢ Set.Icc (-T₀) T₀ with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  set x : ℕ → ℝ := fun n => (greedy b)^[n] x₀ with hx
  have hM0 : 0 ≤ M := by simpa [avg] using hM 0
  set M₀ := M + 1 with hM₀
  have hM₀0 : 0 < M₀ := by linarith
  -- padded mixing probabilities
  set L : ℕ → Measure (ℝ × ℝ) := fun N =>
    ((N : ℝ≥0∞) + 1)⁻¹ • ∑ n ∈ Icc 1 (N + 1), q n with hL
  have hinv : ∀ N : ℕ, ((N : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := fun N => by simp
  have hLf : ∀ N, IsFiniteMeasure (L N) := fun N => Measure.smul_finite _ (hinv N)
  have hLint : ∀ N (G : ℝ × ℝ →ᵇ ℝ), ∫ z, G z ∂(L N) = avg (fun n => ∫ z, G z ∂(q n)) (N + 1) := by
    intro N G
    rw [hL, integral_smul_measure, integral_finsetSum_measure fun i _ => G.integrable _]
    simp only [avg]
    congr 1
    rw [ENNReal.toReal_inv]; norm_cast
  have hLm : ∀ N, (L N).real Set.univ ≤ M := by
    intro N
    have h1 := hLint N (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h1
    rw [h1]; exact hM _
  set Q : ℕ → Measure (ℝ × ℝ) := fun N => ENNReal.ofReal M₀⁻¹ •
    (L N + ENNReal.ofReal (M₀ - (L N).real Set.univ) • Measure.dirac (a₀, 0)) with hQ
  have hQp : ∀ N, IsProbabilityMeasure (Q N) := by
    intro N
    constructor
    have h1 := hLm N
    simp only [hQ, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ofReal_measureReal (μ := L N), ← ENNReal.ofReal_add measureReal_nonneg (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [add_sub_cancel, inv_mul_cancel₀ hM₀0.ne', ENNReal.ofReal_one]
  have hQR : ∀ N, Q N Rᶜ = 0 := by
    intro N
    have h1 : (a₀, (0 : ℝ)) ∈ R := ⟨⟨le_rfl, ha₁⟩, by simpa using hT₀, hT₀⟩
    simp only [hQ, hL, Measure.smul_apply, Measure.add_apply, Measure.finsetSum_apply, hqR,
      sum_const_zero, smul_eq_mul, mul_zero, zero_add]
    rw [Measure.dirac_apply' _ hRc.isClosed.measurableSet.compl]
    simp [h1]
  have hQint : ∀ N (G : ℝ × ℝ →ᵇ ℝ), (∀ z, 0 ≤ G z) →
      avg (fun n => ∫ z, G z ∂(q n)) (N + 1) ≤ M₀ * ∫ z, G z ∂(Q N) := by
    intro N G hG
    have h1 := hLm N
    have h2 : 0 ≤ (M₀ - (L N).real Set.univ) * G (a₀, 0) := mul_nonneg (by linarith) (hG _)
    rw [show Q N = ENNReal.ofReal M₀⁻¹ •
      (L N + ENNReal.ofReal (M₀ - (L N).real Set.univ) • Measure.dirac (a₀, 0)) from rfl,
      integral_smul_measure, integral_add_measure (G.integrable _)
      ((G.integrable _).smul_measure ENNReal.ofReal_ne_top), hLint, integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ hM₀0.ne']
    linarith
  let QP : ℕ → ProbabilityMeasure (ℝ × ℝ) := fun N => ⟨Q N, hQp N⟩
  refine (equidistributes_iff (P := ⟨parry b, hP⟩)).2 (tendsto_of_subseq_tendsto fun ns hns => ?_)
  have hI : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨ν, φ, hφ, hν, hνI⟩ := exists_subseq hI (fun k => empP x (ns k)) fun k =>
    emp_eq_one hI.isClosed.measurableSet (fun n hn =>
      ⟨(iterate_greedy_mem' _ _ hn).1, (iterate_greedy_mem' _ _ hn).2.le⟩) _
  obtain ⟨Pi, ψ, hψ, hPi, hPiR⟩ := exists_subseq hRc
    (fun k => QP (ns (φ k))) fun k => hQR _
  have hsub : Tendsto (fun k => ns (φ (ψ k))) atTop atTop :=
    hns.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  refine ⟨φ ∘ ψ, ?_⟩
  have hν' : Tendsto (fun k => empP x (ns (φ (ψ k)))) atTop (𝓝 ν) := hν.comp hψ.tendsto_atTop
  have hPi' : Tendsto (fun k => QP (ns (φ (ψ k)))) atTop (𝓝 Pi) := hPi
  have hPi0 : (Pi : Measure (ℝ × ℝ)) {z : ℝ × ℝ | z.1 = 0} = 0 := by
    refine measure_mono_null (t := Rᶜ) (fun z hz hzR => ?_) hPiR
    have h1 := hzR.1.1
    rw [show z.1 = 0 from hz] at h1
    linarith
  have hac : (ν : Measure ℝ) ≪ affineMix (Pi : Measure (ℝ × ℝ)) μ := by
    have h1 : (ν : Measure ℝ) ≪ ENNReal.ofReal M₀ • affineMix (Pi : Measure (ℝ × ℝ)) μ := by
      have : IsFiniteMeasure (ENNReal.ofReal M₀ • affineMix (Pi : Measure (ℝ × ℝ)) μ) :=
        Measure.smul_finite _ ENNReal.ofReal_ne_top
      refine absolutelyContinuous_of_integral_le fun g hg => ?_
      obtain ⟨e, he, hge⟩ := hdom g hg
      have hG : ∀ z, 0 ≤ affAvg μ g z := fun z => integral_nonneg fun y => hg _
      rw [integral_smul_measure, integral_affineMix, ENNReal.toReal_ofReal hM₀0.le, smul_eq_mul]
      have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν' g
      have h3 := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hPi'
        (affAvg μ g)).const_mul M₀).add (he.comp ((tendsto_add_atTop_nat 1).comp hsub))
      rw [add_zero] at h3
      refine le_of_tendsto_of_tendsto' h2 h3 fun k => ?_
      change ∫ y, g y ∂(emp x (ns (φ (ψ k)))) ≤ M₀ * ∫ z, affAvg μ g z ∂(Q (ns (φ (ψ k))))
        + e (ns (φ (ψ k)) + 1)
      rw [integral_emp g.continuous.stronglyMeasurable]
      exact (hge _).trans (by gcongr; exact hQint _ _ hG)
    exact h1.trans Measure.smul_absolutelyContinuous
  have hνcont : ∀ᵐ y ∂(ν : Measure ℝ), ContinuousAt (greedy b) y := by
    have h1 : (ν : Measure ℝ) (Set.range fun m : ℤ => (m : ℝ) / b) = 0 := by
      rw [← Set.iUnion_singleton_eq_range]
      refine measure_iUnion_null fun m => hac ?_
      exact affineMix_null hPi0 (measurableSet_singleton _) fun a t ha =>
        affine_singleton hp hn hu hr0 hr1 t ha _
    exact (measure_eq_zero_iff_ae_notMem.1 h1).mono fun y hy => continuousAt_greedy hb hy
  have hinvν : (ν : Measure ℝ).map (greedy b) = ν := by
    have hTm := measurable_greedy b
    have h1 := tendsto_map_of_ae_continuousAt hν' hTm hνcont
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1 G
    have h3 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν' G
    have h4 := (tendsto_avg_shift_sub (a := fun n => G (x n)) (C := ‖G‖)
      (fun n => G.norm_coe_le_norm _) 1).comp ((tendsto_add_atTop_nat 1).comp hsub)
    have h5 := h3.add h4
    rw [add_zero] at h5
    refine tendsto_nhds_unique h2 (h5.congr fun k => ?_)
    change ∫ y, G y ∂(emp x (ns (φ (ψ k))))
      + (avg (fun n => G (x (n + 1))) (ns (φ (ψ k)) + 1)
        - avg (fun n => G (x n)) (ns (φ (ψ k)) + 1))
      = ∫ y, G y ∂((emp x (ns (φ (ψ k)))).map (greedy b))
    rw [emp_map hTm, integral_emp G.continuous.stronglyMeasurable,
      integral_emp G.continuous.stronglyMeasurable]
    simp only [hx, Function.iterate_succ_apply']
    ring
  have h1 : ν = ⟨parry b, hP⟩ := Subtype.ext
    (rigidity hSh hp hn hu hr0 hr1 hsep hb hirr (ν := ν) hνI hinvν hPi0 hac)
  rw [← h1]
  exact hν'

end BugeaudCantorSelfNormal
