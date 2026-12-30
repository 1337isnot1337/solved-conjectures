import Conjectures.FinelyOpenFinitePaths.Link

/-!
# Paths of finite length to the boundary of a finely open set

Let `V` be a finely open subset of `ℝⁿ`, `n ≥ 2`, and let `x ∈ V`.  The Keldysh measure of `V` at
`x` is the law of the position of Brownian motion from `x` at the time at which it reaches the
complement of `V`.  T. Lyons and B. Øksendal asked whether the points that can be reached from `x`
by a path of finite length in `V` carry this measure (Problem 7.50 of Hayman and Lingham).  This
module proves that they do.

* `exists_random_path`: if `V` lies in a ball of radius `R`, there is a random path of finite length
  from `x` that stays in `V` before its end, whose end has the Keldysh measure as its law, and whose
  mean length is at most `C * R`, where `C` depends only on `n`.
* `ae_accessible`: for every finely open set, almost every point with respect to the Keldysh measure
  is accessible.

Four published theorems of classical potential theory are hypotheses: `FundamentalConvergence`,
`BaseTheorem`, `HuntSweeping` and `HuntHittingPoint`.
-/

open MeasureTheory Set Filter Metric Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace FinelyOpenFinitePaths

variable {n : ℕ} {x : Eu n} {V : Set (Eu n)}

/-- A property that holds almost surely for `f` holds almost everywhere for the law of `f`, also if
the property is not measurable. -/
lemma ae_map_of_continuous {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (hf : Continuous f) {p : Y → Prop}
    (h : ∀ᵐ a ∂μ, p (f a)) : ∀ᵐ y ∂μ.map f, p y := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [ae_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  obtain ⟨K, hK, hKc, hKμ⟩ := hNm.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε.ne'
  have hfK := (hKc.image hf).isClosed.measurableSet
  calc μ.map f {y | ¬ p y} ≤ μ.map f (f '' K)ᶜ := by
        refine measure_mono fun y hy => ?_
        rintro ⟨a, ha, rfl⟩
        exact hK ha (hN hy)
    _ = μ (f ⁻¹' (f '' K)ᶜ) := Measure.map_apply hf.measurable hfK.compl
    _ ≤ μ (N ∪ Nᶜ \ K) := by
        refine measure_mono fun a ha => ?_
        by_cases haN : a ∈ N
        · exact Or.inl haN
        · exact Or.inr ⟨haN, fun h => ha ⟨a, h, rfl⟩⟩
    _ ≤ 0 + ε := (measure_union_le _ _).trans (add_le_add hN0.le hKμ.le)

lemma variation_le {γ : C(unitInterval, Eu n)} {L : ℝ} (h : LipschitzWith L.toNNReal γ) :
    eVariationOn γ univ ≤ ENNReal.ofReal L := by
  have h1 := (h.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (mapsTo_univ _ univ)
  have h2 : eVariationOn (id : unitInterval → unitInterval) univ ≤ 1 := by
    have h3 : MonotoneOn (fun s : unitInterval => (s : ℝ)) univ := fun _ _ _ _ h => h
    have h4 := h3.eVariationOn_eq (mem_univ 0) (mem_univ 1)
    have h5 : eVariationOn (id : unitInterval → unitInterval) (univ ∩ Icc 0 1) ≤ 1 := by
      change eVariationOn (fun s : unitInterval => (s : ℝ)) (univ ∩ Icc 0 1) ≤ 1
      rw [h4]; simp
    rwa [show univ ∩ Icc (0 : unitInterval) 1 = univ from eq_univ_of_forall fun s =>
      ⟨trivial, s.2.1, s.2.2⟩] at h5
  calc _ ≤ _ := h1
    _ ≤ L.toNNReal * 1 := by gcongr
    _ = _ := mul_one _

/-- **The random path of finite length.**  There is a constant `C` that depends only on `n`, and for
every finely open set `V` in a ball of radius `R` and every `x ∈ V` a probability measure `ν` on the
space of paths with these properties: almost every path starts at `x`, stays in `V` before its end,
ends outside `V` and has finite length; the end of the path has the Keldysh measure as its law; and
the mean length is at most `C * R`. -/
theorem exists_random_path.{u} (hn : 2 ≤ n) (hFC : FundamentalConvergence n) (hB : BaseTheorem n)
    (hS : HuntSweeping.{u} n) (hP : HuntHittingPoint.{u} n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Eu n) (R : ℝ) (V : Set (Eu n)), FinelyOpen V → V ⊆ ball c R →
      ∀ x ∈ V, ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (W : ℝ≥0 → S → Eu n), IsBrownianFrom x W P →
        ∃ ν : Measure C(unitInterval, Eu n), IsProbabilityMeasure ν ∧
          (∀ᵐ γ ∂ν, IsPathToBoundary V x γ ∧ eVariationOn γ univ < ∞) ∧
          ν.map (fun γ => γ 1) = keldysh W P V ∧
          ∫⁻ γ, eVariationOn γ univ ∂ν ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, hcore⟩ := exists_path_measure hn
  refine ⟨C, hC, fun c R V hVo hV x hx S _ P _ W hW => ?_⟩
  have hR : 0 < R := pos_of_mem_ball (hV hx)
  obtain ⟨hprob, hsrc⟩ := isSource_dif hn hFC hB hS hR hVo hV hx hW
  obtain ⟨Q, h1, h2, h3⟩ := hcore c R _ _ x hsrc _ (isPolar_exc (V := V) (c := c) (R := R)
    (x := x) hFC hB) (notMem_exc hVo hx)
  obtain ⟨D, hDV, hD, hDμ⟩ := exists_carrier hP hB hVo hW (hW.ae_eq hn hS hB hR hVo hV hx)
  have hend : Continuous fun q : C(unitInterval, Eu n) × ℝ => q.1 1 :=
    (continuous_eval_const (1 : unitInterval)).comp continuous_fst
  rw [← h2] at hDμ
  replace hDμ := (ae_map_iff hend.aemeasurable hD).1 hDμ
  have h4 : ∀ᵐ q ∂(Q : Measure (C(unitInterval, Eu n) × ℝ)),
      IsPathToBoundary V x q.1 ∧ eVariationOn q.1 univ < ∞ := by
    filter_upwards [h1, hDμ] with q ⟨h5, h6, h7, h8⟩ h9
    have h10 : 0 < q.2 := by
      refine lt_of_le_of_ne h7 fun h => ?_
      rw [← h, Real.toNNReal_zero] at h6
      have h11 := h6 1 0
      rw [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero, h5] at h11
      exact hDV h9 (h11 ▸ hx)
    refine ⟨⟨h5, fun s hs => ?_, hDV h9⟩, (variation_le h6).trans_lt ENNReal.ofReal_lt_top⟩
    by_contra h11
    exact (h8 h10).1 s hs (compl_subset hn hR hx hV h11 ((h8 h10).2 s))
  have h5 : IsProbabilityMeasure
      ((Q : Measure (C(unitInterval, Eu n) × ℝ)).map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨_, h5, ae_map_of_continuous continuous_fst h4, ?_, ?_⟩
  · rw [Measure.map_map (continuous_eval_const (1 : unitInterval)).measurable measurable_fst]
    exact h2
  · refine (lintegral_map_le _ measurable_fst.aemeasurable).trans (le_trans ?_ h3)
    exact lintegral_mono_ae (h1.mono fun q hq => variation_le hq.2.1)

section unbounded

variable {S : Type*} {W : ℝ≥0 → S → Eu n} {ω : S}

/-- A path is in some ball up to a given time. -/
lemma exists_ball (hc : Continuous fun t => W t ω) (x : Eu n) (T : ℝ≥0) :
    ∃ k : ℕ, x ∈ ball 0 k ∧ ∀ s ≤ T, W s ω ∈ ball 0 k := by
  obtain ⟨r, hr⟩ := ((isCompact_Icc (a := 0) (b := T)).image hc).isBounded.subset_ball 0
  obtain ⟨k, hk⟩ := exists_nat_ge (max r (‖x‖ + 1))
  refine ⟨k, by rw [mem_ball_zero_iff]; linarith [le_max_right r (‖x‖ + 1)], fun s hs => ?_⟩
  exact ball_subset_ball ((le_max_left _ _).trans hk) (hr ⟨s, ⟨zero_le, hs⟩, rfl⟩)

/-- Brownian motion from `x ∈ V` reaches the complement of `V` when it reaches its base. -/
lemma ae_hittingTime_base.{u} (hn : 2 ≤ n) (hB : BaseTheorem n) (hS : HuntSweeping.{u} n)
    (hVo : FinelyOpen V) {S : Type u} [MeasurableSpace S] {W : ℝ≥0 → S → Eu n} {P : Measure S}
    [IsProbabilityMeasure P] (hW : IsBrownianFrom x W P) :
    ∀ᵐ ω ∂P, hittingTime W Vᶜ ω = hittingTime W (base Vᶜ) ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, x ∈ ball 0 k → ∀ s : ℝ≥0, 0 < s →
      (s : ℝ≥0∞) < hittingTime W (ball 0 k)ᶜ ω → W s ω ∉ Vᶜ \ base Vᶜ := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : x ∈ ball 0 k
    · filter_upwards [hW.ae_polar hn hS (pos_of_mem_ball hk) hk (hB Vᶜ).2] with ω h _ using h
    · exact Eventually.of_forall fun _ h => absurd h hk
  filter_upwards [h1] with ω h2
  refine le_antisymm (hittingTime_anti (base_subset_compl hVo)) (le_iInf₂ fun s hs => ?_)
  refine hittingTime_le hs.1 ?_
  by_contra h3
  obtain ⟨k, hk, hks⟩ := exists_ball (hW.continuous ω) x (s + 1)
  refine h2 k hk s hs.1 (lt_of_lt_of_le (b := ((s + 1 : ℝ≥0) : ℝ≥0∞))
    (by exact_mod_cast lt_add_one s) (le_iInf₂ fun t ht => ?_)) ⟨hs.2, h3⟩
  by_contra! h4
  exact ht.2 (hks t (by exact_mod_cast h4.le))

/-- The position at the time at which Brownian motion leaves a finely open set is almost everywhere
measurable, so the Keldysh measure is its law on the event that this time is finite. -/
theorem aemeasurable_hittingPoint_compl.{u} (hn : 2 ≤ n) (hB : BaseTheorem n)
    (hS : HuntSweeping.{u} n) (hVo : FinelyOpen V) {S : Type u} [MeasurableSpace S]
    {W : ℝ≥0 → S → Eu n} {P : Measure S} [IsProbabilityMeasure P] (hW : IsBrownianFrom x W P) :
    AEMeasurable (hittingPoint W Vᶜ) P :=
  (aemeasurable_hittingPoint hW.measurable hW.continuous (hB Vᶜ).1).congr
    ((ae_hittingTime_base hn hB hS hVo hW).mono fun ω hω => by
      rw [hittingPoint, hittingPoint, hω])

/-- **Accessible points carry the Keldysh measure.**  Let `V` be finely open and `x ∈ V`.  The set
of all points that are not accessible from `x` by a path of finite length in `V` has outer measure
`0` for the Keldysh measure of `V` at `x`. -/
theorem ae_accessible.{u} (hn : 2 ≤ n) (hFC : FundamentalConvergence n) (hB : BaseTheorem n)
    (hS : HuntSweeping.{u} n) (hP : HuntHittingPoint.{u} n) (hVo : FinelyOpen V) (hx : x ∈ V)
    {S : Type u} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {W : ℝ≥0 → S → Eu n} (hW : IsBrownianFrom x W P) :
    keldysh W P V {y | ¬ Accessible V x y} = 0 := by
  obtain ⟨C, -, hC⟩ := exists_random_path hn hFC hB hS hP
  have hVk : ∀ k : ℕ, FinelyOpen (V ∩ ball 0 k) := fun k => hVo.inter (finelyOpen_ball hn 0 k)
  have h1 : ∀ k : ℕ, ∃ N, MeasurableSet N ∧ (x ∈ ball 0 k → keldysh W P (V ∩ ball 0 k) N = 0) ∧
      (x ∈ ball 0 k → {y | ¬ Accessible (V ∩ ball 0 k) x y} ⊆ N) := by
    intro k
    by_cases hk : x ∈ ball 0 k
    · obtain ⟨ν, hν, h2, h3, -⟩ := hC 0 k _ (hVk k) inter_subset_right x ⟨hx, hk⟩ S P W hW
      have h4 : ∀ᵐ y ∂ν.map (fun γ => γ 1), Accessible (V ∩ ball 0 k) x y :=
        ae_map_of_continuous (continuous_eval_const (1 : unitInterval))
          (h2.mono fun γ hγ => ⟨γ, hγ.1, rfl, hγ.2⟩)
      rw [h3] at h4
      obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h4)
      exact ⟨N, hNm, fun _ => hN0, fun _ => hN⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hk, fun h => absurd h hk⟩
  choose N hNm hN0 hN using h1
  set A : Set (Eu n) := ⋂ (k : ℕ) (_ : x ∈ ball 0 k), (N k ∪ (ball 0 k)ᶜ) with hA
  have hAm : MeasurableSet A := MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (hNm k).union measurableSet_ball.compl
  refine measure_mono_null (t := A) (fun y hy => mem_iInter₂.2 fun k hk => ?_) ?_
  · by_cases hyk : y ∈ ball 0 k
    · refine Or.inl (hN k hk fun ⟨γ, h2, h3, h4⟩ => hy ⟨γ, ⟨h2.start, fun s hs => (h2.mem s hs).1,
        fun h => h2.end_notMem ⟨h, h3 ▸ hyk⟩⟩, h3, h4⟩)
    · exact Or.inr hyk
  · have hT : ∀ {V' : Set (Eu n)}, FinelyOpen V' →
        NullMeasurableSet {ω | hittingTime W V'ᶜ ω < ∞} P := fun h => nullMeasurableSet_lt
      ((aemeasurable_hittingTime hW.measurable hW.continuous (hB _).1).congr
        ((ae_hittingTime_base hn hB hS h hW).mono fun _ h => h.symm)) aemeasurable_const
    have h2 : ∀ᵐ ω ∂P, ∀ k : ℕ, x ∈ ball 0 k → hittingTime W (V ∩ ball 0 k)ᶜ ω < ∞ →
        hittingPoint W (V ∩ ball 0 k)ᶜ ω ∉ N k := by
      refine ae_all_iff.2 fun k => ?_
      by_cases hk : x ∈ ball 0 k
      · have h3 := hN0 k hk
        rw [keldysh, Measure.map_apply_of_aemeasurable (aemeasurable_hittingPoint_compl hn hB hS
          (hVk k) hW).restrict (hNm k)] at h3
        filter_upwards [(ae_restrict_iff'₀ (hT (hVk k))).1 (measure_eq_zero_iff_ae_notMem.1 h3)]
          with ω h _ using h
      · exact Eventually.of_forall fun _ h => absurd h hk
    rw [keldysh, Measure.map_apply_of_aemeasurable
      (aemeasurable_hittingPoint_compl hn hB hS hVo hW).restrict hAm]
    refine measure_eq_zero_iff_ae_notMem.2 ((ae_restrict_iff'₀ (hT hVo)).2 ?_)
    filter_upwards [h2] with ω h3 h4 h5
    obtain ⟨k, hk, hkT⟩ := exists_ball (hW.continuous ω) x (hittingTime W Vᶜ ω).toNNReal
    have h6 : hittingTime W (V ∩ ball 0 k)ᶜ ω = hittingTime W Vᶜ ω := by
      refine le_antisymm (hittingTime_anti (compl_subset_compl.2 inter_subset_left))
        (le_iInf₂ fun s hs => ?_)
      by_contra! h7
      exact notMem_of_lt hs.1 h7 fun h8 => hs.2 ⟨h8, hkT s (ENNReal.le_toNNReal_of_coe_le h7.le
        h4.ne)⟩
    have h7 : hittingPoint W (V ∩ ball 0 k)ᶜ ω = hittingPoint W Vᶜ ω := by
      rw [hittingPoint, hittingPoint, h6]
    rcases mem_iInter₂.1 h5 k hk with h8 | h8
    · exact h3 k hk (h6 ▸ h4) (h7 ▸ h8)
    · exact h8 (hkT _ le_rfl)

end unbounded

/-- Every open set is finely open. -/
theorem finelyOpen_of_isOpen {n : ℕ} (hn : 2 ≤ n) {V : Set (Eu n)} (hV : IsOpen V) :
    FinelyOpen V := by
  refine (@isOpen_iff_mem_nhds _ (fineTopology n) V).2 fun y hy => ?_
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hV y hy
  exact (@mem_nhds_iff _ (fineTopology n) _ _).2
    ⟨_, h, finelyOpen_ball hn y r, mem_ball_self hr⟩

/-- If the complement of `V` is polar, Brownian motion never reaches it, so the Keldysh measure
is `0`. -/
theorem keldysh_eq_zero_of_isPolar.{u} {n : ℕ} {x : Eu n} {V : Set (Eu n)} (hn : 2 ≤ n)
    (hS : HuntSweeping.{u} n) (hV : IsPolar Vᶜ) {S : Type u} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {W : ℝ≥0 → S → Eu n} (hW : IsBrownianFrom x W P) :
    keldysh W P V = 0 := by
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, x ∈ ball 0 k → ∀ s : ℝ≥0, 0 < s →
      (s : ℝ≥0∞) < hittingTime W (ball 0 k)ᶜ ω → W s ω ∉ Vᶜ := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : x ∈ ball 0 k
    · filter_upwards [hW.ae_polar hn hS (pos_of_mem_ball hk) hk hV] with ω h _ using h
    · exact Eventually.of_forall fun _ h => absurd h hk
  have h2 : P {ω | hittingTime W Vᶜ ω < ∞} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (h1.mono fun ω h2 h3 => ?_)
    obtain ⟨s, hs, hsV, -⟩ := hittingTime_lt_iff.1 h3
    obtain ⟨k, hk, hks⟩ := exists_ball (hW.continuous ω) x (s + 1)
    refine h2 k hk s hs (lt_of_lt_of_le (b := ((s + 1 : ℝ≥0) : ℝ≥0∞))
      (by exact_mod_cast lt_add_one s) (le_iInf₂ fun t ht => ?_)) hsV
    by_contra! h4
    exact ht.2 (hks t (by exact_mod_cast h4.le))
  rw [keldysh, Measure.restrict_eq_zero.2 h2, Measure.map_zero]

/-- The random path of finite length for a finely open set in a closed ball. -/
theorem exists_random_path_closedBall.{u} {n : ℕ} (hn : 2 ≤ n) (hFC : FundamentalConvergence n)
    (hB : BaseTheorem n) (hS : HuntSweeping.{u} n) (hP : HuntHittingPoint.{u} n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Eu n) (R : ℝ) (V : Set (Eu n)), 0 < R → FinelyOpen V →
      V ⊆ closedBall c R →
      ∀ x ∈ V, ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (W : ℝ≥0 → S → Eu n), IsBrownianFrom x W P →
        ∃ ν : Measure C(unitInterval, Eu n), IsProbabilityMeasure ν ∧
          (∀ᵐ γ ∂ν, IsPathToBoundary V x γ ∧ eVariationOn γ univ < ∞) ∧
          ν.map (fun γ => γ 1) = keldysh W P V ∧
          ∫⁻ γ, eVariationOn γ univ ∂ν ≤ ENNReal.ofReal (C * R) := by
  obtain ⟨C, hC, h⟩ := exists_random_path hn hFC hB hS hP
  refine ⟨C * 2, by positivity, fun c R V hR hVo hV x hx S _ P _ W hW => ?_⟩
  rw [mul_assoc]
  exact h c (2 * R) V hVo (hV.trans (closedBall_subset_ball (by linarith))) x hx S P W hW

end FinelyOpenFinitePaths
