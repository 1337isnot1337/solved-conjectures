import Conjectures.PlanarShortWindows.Windows

/-! # The whole curve of window lengths

Uniform comparison over a compact interval of exponents, and the limit in law in the uniform metric. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

/-- The window length `⌊exp (u √(log n))⌋`. -/
noncomputable def win (n : ℕ) (u : ℝ) : ℕ := ⌊Real.exp (u * √(Real.log n))⌋₊

/-- The limiting curve `(u - e/u)₊`. -/
noncomputable def crv (e u : ℝ) : ℝ := max (u - e / u) 0

lemma crv_lip {e u v : ℝ} (he : 0 ≤ e) (hu : 0 < u) (h : u ≤ v) :
    crv e u ≤ crv e v ∧ crv e v ≤ crv e u + 2 * (v - u) := by
  have hv : 0 < v := hu.trans_le h
  have h1 : e / v ≤ e / u := by gcongr
  unfold crv
  refine ⟨max_le_max (by linarith) le_rfl, max_le ?_ (by have := le_max_right (u - e / u) 0; linarith)⟩
  by_cases h2 : e ≤ u ^ 2
  · have h3 : e / u - e / v ≤ v - u := by
      have h4 : e / u - e / v = e / (u * v) * (v - u) := by field_simp
      rw [h4]
      refine mul_le_of_le_one_left (by linarith) ?_
      rw [div_le_one (by positivity)]
      exact h2.trans (by rw [pow_two]; gcongr)
    have := le_max_left (u - e / u) 0; linarith
  · have h3 : u ^ 2 / v ≤ e / v := by gcongr; exact (not_le.1 h2).le
    have h4 : v - u ^ 2 / v = (v - u) * ((v + u) / v) := by field_simp; ring
    have h5 : (v - u) * ((v + u) / v) ≤ (v - u) * 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_le_iff₀ hv]; linarith
    have := le_max_right (u - e / u) 0; linarith

lemma crv_eq {e v : ℝ} (hv : 0 < v) : crv e v = v * max (1 - e / v ^ 2) 0 := by
  unfold crv
  rw [mul_max_of_nonneg _ _ hv.le, mul_zero]; congr 1; field_simp

lemma F_mono (n : ℕ) {m m' : ℕ} (h : m ≤ m') (ω : Steps) : F n m ω ≤ F n m' ω := by
  refine Finset.card_le_card (Finset.sdiff_subset_sdiff ?_ le_rfl)
  exact Finset.image_subset_image (Finset.Icc_subset_Icc_right (by omega))

lemma win_mono (n : ℕ) {u v : ℝ} (h : u ≤ v) : win n u ≤ win n v :=
  Nat.floor_le_floor (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)))

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}

lemma win_log (hn : Tendsto n l atTop) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun i => Real.log (win (n i) u) / √(Real.log (n i))) l (𝓝 u) := by
  have hS : Tendsto (fun i => √(Real.log (n i))) l atTop := Real.tendsto_sqrt_atTop.comp (log_cast_top.comp hn)
  have h1 : Tendsto (fun i => u - Real.log 2 * (√(Real.log (n i)))⁻¹) l (𝓝 u) := by
    have := (hS.inv_tendsto_atTop.const_mul (Real.log 2)).const_sub u; simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [hS.eventually_gt_atTop 0] with i hi
    have h2 : 1 ≤ Real.exp (u * √(Real.log (n i))) := Real.one_le_exp (by positivity)
    have h3 := Nat.floor_le (zero_le_one.trans h2)
    have h4 := Nat.lt_floor_add_one (Real.exp (u * √(Real.log (n i))))
    have h5 : (1 : ℝ) ≤ (win (n i) u : ℝ) := by exact_mod_cast Nat.one_le_floor_iff _ |>.2 h2
  · rw [le_div_iff₀ hi]
    have h6 : Real.exp (u * √(Real.log (n i))) ≤ 2 * win (n i) u := by unfold win at h5 ⊢; linarith
    have h7 := Real.log_le_log (Real.exp_pos _) h6
    rw [Real.log_exp, Real.log_mul two_ne_zero (by linarith)] at h7
    have h8 : (u - Real.log 2 * (√(Real.log (n i)))⁻¹) * √(Real.log (n i)) = u * √(Real.log (n i)) - Real.log 2 := by
      field_simp
    linarith
  · rw [div_le_iff₀ hi]
    have h7 := Real.log_le_log (by linarith) h3
    rwa [Real.log_exp] at h7

/-- Each of these lengths is a short window. -/
lemma win_win (hn : Tendsto n l atTop) {u : ℝ} (hu : 0 < u) : Win l n fun i => win (n i) u where
  n_top := hn
  m_top := tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    ((Real.tendsto_sqrt_atTop.comp (log_cast_top.comp hn)).const_mul_atTop hu))
  small := by
    have h1 := (win_log hn hu).mul (Real.tendsto_sqrt_atTop.comp (log_cast_top.comp hn)).inv_tendsto_atTop
    rw [mul_zero] at h1
    refine h1.congr fun i => ?_
    simp only [Pi.inv_apply, Function.comp_apply]
    rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt (Real.log_natCast_nonneg _)]

lemma win_sq (hn : Tendsto n l atTop) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun i => Real.log (win (n i) u) ^ 2 / Real.log (n i)) l (𝓝 (u ^ 2)) := by
  refine ((win_log hn hu).pow 2).congr fun i => ?_
  rw [div_pow, Real.sq_sqrt (Real.log_natCast_nonneg _)]

/-- A finite union of events of vanishing probability. -/
lemma Pr_exists {κ : Type*} [Finite κ] {A : κ → ι → Set Steps} (h : ∀ k, Tendsto (fun i => Pr (A k i)) l (𝓝 0)) :
    Tendsto (fun i => Pr {ω | ∃ k, ω ∈ A k i}) l (𝓝 0) := by
  have := Fintype.ofFinite κ
  refine squeeze_zero (fun i => Pr_nonneg _) (fun i => ?_)
    (by simpa using tendsto_finsetSum (Finset.univ : Finset κ) fun k _ => h k)
  refine (Pr_mono fun ω hω => ?_).trans (Pr_biUnion Finset.univ fun k => A k i)
  obtain ⟨k, hk⟩ := hω
  exact mem_biUnion (Finset.mem_univ k) hk

/-- Equation (1) at one point of the curve. -/
lemma curve_point [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) {u : ℝ} (hu : 0 < u) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun i => Pr {ω | ε ≤ |Real.log (1 + F (n i) (win (n i) u) ω) / √(Real.log (n i)) -
      crv (En' (n i) ω) u|}) l (𝓝 0) := by
  have h1 := size_law hD (win_win hn hu) (ε := ε / (4 * u)) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun i => Pr_nonneg _) ?_ h1
  have h2 := win_log hn hu
  have h3 : Tendsto (fun i => |Real.log (win (n i) u) / √(Real.log (n i)) - u|) l (𝓝 0) := by
    have := (h2.sub_const u).abs; simpa using this
  filter_upwards [h2.eventually_lt_const (show u < 2 * u by linarith), h2.eventually_const_lt hu,
    h3.eventually_lt_const (show 0 < ε / 4 by positivity), (win_win hn hu).H_top.eventually_gt_atTop 0]
    with i h4 h5 h6 h7
  refine Pr_mono fun ω hω => ?_
  have hω' : ε ≤ |Real.log (1 + F (n i) (win (n i) u) ω) / √(Real.log (n i)) - crv (En' (n i) ω) u| := hω
  change ε / (4 * u) ≤ |_ - _|
  have hE : 0 ≤ En' (n i) ω := by unfold En'; positivity
  generalize En' (n i) ω = e at hω' hE ⊢
  generalize Real.log (1 + (F (n i) (win (n i) u) ω : ℝ)) = f at hω' ⊢
  have hS : 0 < √(Real.log (n i)) := Real.sqrt_pos.2 h7
  have hSS := Real.sq_sqrt h7.le
  generalize √(Real.log (n i)) = T at hω' h4 h5 h6 hS hSS
  generalize Real.log (win (n i) u) = L at h4 h5 h6 ⊢
  rw [← hSS]
  have hL : 0 < L := by
    have := mul_pos h5 hS; rwa [div_mul_cancel₀ _ hS.ne'] at this
  set v := L / T with hv
  have h8 : f / T - crv e v = v * (f / L - max (1 - T ^ 2 * e / L ^ 2) 0) := by
    rw [crv_eq h5, mul_sub, hv]; congr 1
    · field_simp
    · congr 2; field_simp
  have h9 : |crv e v - crv e u| ≤ 2 * |v - u| := by
    rcases le_total u v with h10 | h10
    · have := crv_lip hE hu h10
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have := crv_lip hE h5 h10
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have h10 : ε ≤ |f / T - crv e v| + |crv e v - crv e u| := by
    refine hω'.trans ((le_of_eq ?_).trans (abs_add_le _ _)); congr 1; ring
  rw [h8, abs_mul, abs_of_pos h5] at h10
  by_contra h11
  have h11 := not_le.1 h11
  have h12 := mul_lt_mul_of_pos_left h11 h5
  have h13 : v * (ε / (4 * u)) ≤ 2 * u * (ε / (4 * u)) := by gcongr
  have h14 : 2 * u * (ε / (4 * u)) = ε / 2 := by field_simp; norm_num
  linarith

/-- **Theorem 1**, equation (3). -/
theorem curve_law [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) {a b : ℝ} (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun i => Pr {ω | ∃ u ∈ Icc a b, ε ≤
      |Real.log (1 + F (n i) (win (n i) u) ω) / √(Real.log (n i)) - crv (En' (n i) ω) u|}) l (𝓝 0) := by
  set h := ε / 8 with hh
  have hh0 : 0 < h := by positivity
  set N := ⌈(b - a) / h⌉₊ with hN
  have h1 := Pr_exists (κ := Fin (N + 2)) fun k => curve_point hD hn (u := a + k * h) (by positivity) hh0
  refine squeeze_zero (fun i => Pr_nonneg _) (fun i => Pr_mono ?_) h1
  rintro ω ⟨u, hu, hω⟩
  have hE : 0 ≤ En' (n i) ω := by unfold En'; positivity
  by_contra h2
  simp only [mem_ofPred_eq, not_exists, not_le] at h2
  set k := ⌊(u - a) / h⌋₊ with hk
  have h3 : (k : ℝ) * h ≤ u - a := by
    rw [← le_div_iff₀ hh0]; exact Nat.floor_le (div_nonneg (by linarith [hu.1]) hh0.le)
  have h4 : u - a < (k + 1) * h := by
    rw [← div_lt_iff₀ hh0]; exact Nat.lt_floor_add_one _
  have h5 : k ≤ N := (Nat.floor_le_ceil _).trans (Nat.ceil_le_ceil (by gcongr; exact hu.2))
  have h6 := h2 ⟨k, by omega⟩
  have h7 := h2 ⟨k + 1, by omega⟩
  simp only [Nat.cast_add, Nat.cast_one] at h6 h7
  have hS := Real.sqrt_nonneg (Real.log (n i))
  have hf : ∀ {v w : ℝ}, v ≤ w → Real.log (1 + F (n i) (win (n i) v) ω) / √(Real.log (n i)) ≤
      Real.log (1 + F (n i) (win (n i) w) ω) / √(Real.log (n i)) := fun {v w} hvw => by
    have : (F (n i) (win (n i) v) ω : ℝ) ≤ F (n i) (win (n i) w) ω :=
      by exact_mod_cast F_mono (n i) (win_mono (n i) hvw) ω
    gcongr
  have hu0 : 0 < u := ha.trans_le hu.1
  have h8 := hf (show a + k * h ≤ u by linarith)
  have h9 := hf (show u ≤ a + (k + 1) * h by linarith)
  have h10 := crv_lip hE (show 0 < a + k * h by positivity) (show a + k * h ≤ u by linarith)
  have h11 := crv_lip hE hu0 (show u ≤ a + (k + 1) * h by linarith)
  have h12 := abs_lt.1 h6
  have h13 := abs_lt.1 h7
  rcases le_abs.1 hω with h14 | h14 <;> linarith

/-- **Theorem 1**, equation (3), stated with the supremum. -/
theorem curve_sup [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) {a b : ℝ} (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun i => Pr {ω | ε ≤ ⨆ u : Icc a b,
      |Real.log (1 + F (n i) (win (n i) u) ω) / √(Real.log (n i)) - crv (En' (n i) ω) u|}) l (𝓝 0) := by
  refine squeeze_zero (fun i => Pr_nonneg _) (fun i => Pr_mono ?_) (curve_law hD hn (b := b) ha (half_pos hε))
  intro ω hω
  by_contra h
  simp only [mem_ofPred_eq, not_exists, not_and, not_le] at h
  have h1 : ⨆ u : Icc a b, |Real.log (1 + F (n i) (win (n i) u) ω) / √(Real.log (n i)) - crv (En' (n i) ω) u| ≤
      ε / 2 := Real.iSup_le (fun u => (h u u.2).le) (half_pos hε).le
  have h2 := (show ε ≤ _ from hω).trans h1
  linarith

/-- The observed curve, as a point of the space of functions on `[a, b]` with the uniform metric. -/
noncomputable def obs (a b : ℝ) (n : ℕ) (ω : Steps) : UniformFun (Icc a b) ℝ :=
  UniformFun.ofFun fun u => Real.log (1 + F n (win n u) ω) / √(Real.log n)

/-- The limiting curve `u ↦ (u - e/u)₊` in the same space. -/
noncomputable def lim (a b e : ℝ) : UniformFun (Icc a b) ℝ := UniformFun.ofFun fun u => crv e u

lemma continuous_lim {a : ℝ} (b : ℝ) (ha : 0 < a) : Continuous (lim a b) := by
  rw [continuous_iff_continuousAt]
  intro e
  rw [ContinuousAt, UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds e (show 0 < ε * a by positivity)] with e' he' u
  have hu : 0 < (u : ℝ) := ha.trans_le u.2.1
  rw [Metric.mem_ball, Real.dist_eq] at he'
  change dist (crv e u) (crv e' u) < ε
  rw [Real.dist_eq]
  refine (abs_max_sub_max_le_abs _ _ _).trans_lt ?_
  rw [show (u : ℝ) - e / u - (u - e' / u) = (e' - e) / u by ring, abs_div, abs_of_pos hu, div_lt_iff₀ hu]
  exact he'.trans_le (mul_le_mul_of_nonneg_left u.2.1 hε.le)

lemma dep_obs (a b : ℝ) (n : ℕ) : Dep (n + win n b) (obs a b n) := by
  intro ω ω' h
  refine congrArg UniformFun.ofFun (funext fun u => ?_)
  rw [((dep_F n (win n u)).mono (Nat.add_le_add_left (win_mono n u.2.2) n)) ω ω' h]

/-- **Theorem 1**: the observed curve converges in law in the uniform metric to `u ↦ (u - E/u)₊`. -/
theorem curve_limit [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) {a b : ℝ} (ha : 0 < a)
    (Ψ : BoundedContinuousFunction (UniformFun (Icc a b) ℝ) ℝ) :
    Tendsto (fun i => ∫ ω, Ψ (obs a b (n i) ω) ∂W) l (𝓝 (∫ e, Ψ (lim a b e) ∂(expMeasure 1))) := by
  have hcont := continuous_lim b ha
  have h1 : Tendsto (fun i => ∫ ω, Ψ (lim a b (En' (n i) ω)) ∂W) l (𝓝 (∫ e, Ψ (lim a b e) ∂(expMeasure 1))) := by
    have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (En'_law hn).tendsto)
      (Ψ.compContinuous ⟨lim a b, hcont⟩)
    have h3 : ∀ i, ∫ x, (Ψ.compContinuous ⟨lim a b, hcont⟩) x ∂(W.map (En' (n i))) =
        ∫ ω, Ψ (lim a b (En' (n i) ω)) ∂W := fun i =>
      integral_map (measurable_En' _).aemeasurable
        (Ψ.compContinuous ⟨lim a b, hcont⟩).continuous.aestronglyMeasurable
    have h4 : ∫ x, (Ψ.compContinuous ⟨lim a b, hcont⟩) x ∂((expMeasure 1).map id) =
        ∫ e, Ψ (lim a b e) ∂(expMeasure 1) := by rw [Measure.map_id]; rfl
    rw [← h4]
    exact h2.congr h3
  have hi1 : ∀ i, Integrable (fun ω => Ψ (obs a b (n i) ω)) W := fun i => ((dep_obs a b (n i)).comp Ψ).integrable
  have hi2 : ∀ i, Integrable (fun ω => Ψ (lim a b (En' (n i) ω))) W := fun i =>
    (((dep_loc (n i)).comp fun k : ℕ => Ψ (lim a b (π * k / Real.log (n i))))).integrable
  have h5 : Tendsto (fun i => ∫ ω, |Ψ (obs a b (n i) ω) - Ψ (lim a b (En' (n i) ω))| ∂W) l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun i =>
      hc.trans_le (integral_nonneg fun _ => abs_nonneg _), fun c hc => ?_⟩
    set B := 2 * ‖Ψ‖ + 1 with hB
    have hB0 : 0 < B := by positivity
    obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ Real.exp (-M) < c / (4 * B) := by
      obtain ⟨M, h1, h2⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
        (show 0 < c / (4 * B) by positivity)).and (eventually_ge_atTop 0)).exists
      exact ⟨M, h2, h1⟩
    have hK : IsCompact (lim a b '' Icc 0 M) := isCompact_Icc.image hcont
    have h6 := hK.uniformContinuousAt_of_continuousAt Ψ (fun x _ => Ψ.continuous.continuousAt)
      (Metric.dist_mem_uniformity (half_pos hc))
    obtain ⟨δ, hδ, h7⟩ := (UniformFun.hasBasis_uniformity_of_basis (Icc a b) ℝ
      Metric.uniformity_basis_dist).mem_iff.1 h6
    have h8 := ((En'_le hn hM0).const_sub 1).add (curve_law hD hn (b := b) ha hδ)
    rw [sub_sub_cancel, add_zero] at h8
    filter_upwards [h8.eventually_lt_const hM] with i h9
    set D := {ω | En' (n i) ω ≤ M}ᶜ ∪ {ω | ∃ u ∈ Icc a b, δ ≤
      |Real.log (1 + F (n i) (win (n i) u) ω) / √(Real.log (n i)) - crv (En' (n i) ω) u|} with hDd
    have h10 : Pr D < c / (4 * B) := by
      refine (Pr_union _ _).trans_lt ?_
      have h5 : Pr {ω | En' (n i) ω ≤ M}ᶜ = 1 - Pr {ω | En' (n i) ω ≤ M} :=
        Pr_compl (measurable_En' _ measurableSet_Iic)
      rwa [h5]
    set D' := toMeasurable W D with hD'
    have h11 : Pr D' = Pr D := by rw [Pr, Pr, Measure.real, Measure.real, measure_toMeasurable]
    have h12 : ∀ ω, |Ψ (obs a b (n i) ω) - Ψ (lim a b (En' (n i) ω))| ≤
        c / 2 + B * D'.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases hω : ω ∈ D'
      · rw [indicator_of_mem hω, mul_one]
        have h13 := Ψ.norm_coe_le_norm (obs a b (n i) ω)
        have h14 := Ψ.norm_coe_le_norm (lim a b (En' (n i) ω))
        rw [Real.norm_eq_abs] at h13 h14
        have := (abs_sub _ _).trans (add_le_add h13 h14)
        linarith
      · rw [indicator_of_notMem hω, mul_zero, add_zero]
        have h13 : ω ∉ D := fun h => hω (subset_toMeasurable _ _ h)
        simp only [hDd, mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at h13
        have hE : 0 ≤ En' (n i) ω := by unfold En'; positivity
        have h14 : (lim a b (En' (n i) ω), obs a b (n i) ω) ∈ UniformFun.gen (Icc a b) ℝ {p | dist p.1 p.2 < δ} := by
          intro u
          change dist (crv (En' (n i) ω) u) _ < δ
          rw [dist_comm]; exact h13.2 u u.2
        have h15 := h7 h14 (mem_image_of_mem _ ⟨hE, not_lt.1 h13.1⟩)
        change dist _ _ < c / 2 at h15
        rw [dist_comm, Real.dist_eq] at h15
        exact h15.le
    have hmD : MeasurableSet D' := measurableSet_toMeasurable _ _
    have hi3 : Integrable (fun ω => c / 2 + B * D'.indicator (fun _ => (1 : ℝ)) ω) W :=
      (integrable_const _).add (((integrable_const 1).indicator hmD).const_mul B)
    refine (integral_mono ((hi1 i).sub (hi2 i)).abs hi3 h12).trans_lt ?_
    have h16 : ∫ ω, (c / 2 + B * D'.indicator (fun _ => (1 : ℝ)) ω) ∂W = c / 2 + B * Pr D' := by
      rw [integral_add (integrable_const _) (((integrable_const 1).indicator hmD).const_mul B),
        integral_const_mul, ← Pr_eq_integral hmD]; simp
    rw [h16, h11]
    have h17 := mul_lt_mul_of_pos_left h10 hB0
    have h18 : B * (c / (4 * B)) = c / 4 := by field_simp
    linarith
  have h19 : Tendsto (fun i => ∫ ω, Ψ (obs a b (n i) ω) ∂W - ∫ ω, Ψ (lim a b (En' (n i) ω)) ∂W) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) h5
    rw [← integral_sub (hi1 i) (hi2 i)]
    exact abs_integral_le_integral_abs
  have := h19.add h1
  simpa using this

end PlanarShortWindows
