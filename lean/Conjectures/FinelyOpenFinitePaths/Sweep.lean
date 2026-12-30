import Conjectures.FinelyOpenFinitePaths.Green
import Conjectures.FinelyOpenFinitePaths.Polar

/-!
# The Green function of a ball and swept functions
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

namespace FinelyOpenFinitePaths

variable {n : ℕ} {c x : Eu n} {r : ℝ} {Ω : Set (Eu n)} {u v : Eu n → EReal}

lemma SuperharmonicOn.congr (hu : SuperharmonicOn u Ω) (h : ∀ y ∈ Ω, u y = v y) :
    SuperharmonicOn v Ω where
  lsc y hy a ha := by
    have h1 : a < u y := by rw [h y hy]; exact ha
    filter_upwards [hu.lsc y hy a h1, self_mem_nhdsWithin] with z h2 h3
    change a < v z
    rw [← h z h3]; exact h2
  ne_bot z hz := h z hz ▸ hu.ne_bot z hz
  exists_ne_top z hz := by
    obtain ⟨y, h1, h2⟩ := hu.exists_ne_top z hz
    exact ⟨y, h1, h y (connectedComponentIn_subset _ _ h1) ▸ h2⟩
  mean_le z ρ hρ hsub hz := by
    have hzΩ : z ∈ Ω := hsub (mem_closedBall_self hρ.le)
    obtain ⟨h1, h2, h3⟩ := hu.mean_le z ρ hρ hsub (h z hzΩ ▸ hz)
    have h4 : ∀ᵐ y ∂volume.restrict (closedBall z ρ), u y = v y :=
      (ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun y hy => h y (hsub hy))
    have h5 : (fun y => (u y).toReal) =ᵐ[volume.restrict (closedBall z ρ)] fun y => (v y).toReal :=
      h4.mono fun y hy => congrArg EReal.toReal hy
    refine ⟨?_, h2.congr h5, ?_⟩
    · filter_upwards [h1, h4] with y h6 h7 using h7 ▸ h6
    · rw [← average_congr h5, ← h z hzΩ]; exact h3

/-- The sum with a smooth superharmonic function. -/
lemma SuperharmonicOn.add_smooth (hn : 1 ≤ n) (hu : SuperharmonicOn u Ω) (hΩ : IsOpen Ω)
    {f : Eu n → ℝ} (hf : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y) (hΔ : ∀ y ∈ Ω, Δ f y ≤ 0) :
    SuperharmonicOn (fun y => u y + (f y : EReal)) Ω := by
  have hs := superharmonicOn_coe hn hΩ hf hΔ
  refine ⟨hu.lsc.add' hs.lsc fun y hy => EReal.continuousAt_add
      (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)),
    fun z hz => EReal.add_ne_bot_iff.2 ⟨hu.ne_bot z hz, EReal.coe_ne_bot _⟩, fun z hz => ?_,
    fun z ρ hρ hsub hz => ?_⟩
  · obtain ⟨y, h1, h2⟩ := hu.exists_ne_top z hz
    exact ⟨y, h1, EReal.add_ne_top h2 (EReal.coe_ne_top _)⟩
  · have hzΩ : z ∈ Ω := hsub (mem_closedBall_self hρ.le)
    have hz' : u z ≠ ⊤ := fun h => hz (by
      simp only [h]; exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _))
    obtain ⟨h1, h2, h3⟩ := hu.mean_le z ρ hρ hsub hz'
    obtain ⟨-, h5, h6⟩ := hs.mean_le z ρ hρ hsub (EReal.coe_ne_top _)
    have h7 : ∀ y ∈ Ω, u y ≠ ⊤ → (u y + (f y : EReal)).toReal = (u y).toReal + f y :=
      fun y hy h => by rw [EReal.toReal_add h (hu.ne_bot y hy) (EReal.coe_ne_top _)
        (EReal.coe_ne_bot _), EReal.toReal_coe]
    have h8 : (fun y => (u y).toReal + f y) =ᵐ[volume.restrict (closedBall z ρ)]
        fun y => (u y + (f y : EReal)).toReal := by
      filter_upwards [h1, ae_restrict_mem measurableSet_closedBall] with y h9 h10
      exact (h7 y (hsub h10) h9).symm
    simp only [EReal.toReal_coe] at h5 h6
    refine ⟨h1.mono fun y h => EReal.add_ne_top h (EReal.coe_ne_top _), (h2.add h5).congr h8, ?_⟩
    rw [← average_congr h8, h7 z hzΩ hz', setAverage_eq, integral_add h2 h5, smul_add,
      ← setAverage_eq, ← setAverage_eq]
    exact add_le_add h3 h6

/-- A positive multiple. -/
lemma SuperharmonicOn.const_mul (hu : SuperharmonicOn u Ω) {a : ℝ} (ha : 0 < a) :
    SuperharmonicOn (fun y => (a : EReal) * u y) Ω := by
  have ha' : (0 : EReal) < a := by exact_mod_cast ha
  have hne : ∀ t : EReal, t ≠ ⊤ → (a : EReal) * t ≠ ⊤ := fun t ht h => by
    induction t with
    | bot => rw [EReal.coe_mul_bot_of_pos ha] at h; exact absurd h (by simp)
    | coe t => rw [← EReal.coe_mul] at h; exact EReal.coe_ne_top _ h
    | top => exact ht rfl
  have hnb : ∀ t : EReal, t ≠ ⊥ → (a : EReal) * t ≠ ⊥ := fun t ht h => by
    induction t with
    | bot => exact ht rfl
    | coe t => rw [← EReal.coe_mul] at h; exact EReal.coe_ne_bot _ h
    | top => rw [EReal.coe_mul_top_of_pos ha] at h; exact absurd h (by simp)
  refine ⟨?_, fun z hz => hnb _ (hu.ne_bot z hz), fun z hz => ?_, fun z ρ hρ hsub hz => ?_⟩
  · have hc : Continuous fun t : EReal => (a : EReal) * t := continuous_iff_continuousAt.2 fun t =>
      (EReal.continuousAt_mul (p := ((a : EReal), t)) (Or.inl ha'.ne') (Or.inl ha'.ne')
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).comp
          (f := fun t : EReal => ((a : EReal), t)) (by fun_prop)
    exact hc.comp_lowerSemicontinuousOn hu.lsc
      fun s t h => mul_le_mul_of_nonneg_left h ha'.le
  · obtain ⟨y, h1, h2⟩ := hu.exists_ne_top z hz
    exact ⟨y, h1, hne _ h2⟩
  · have hz' : u z ≠ ⊤ := fun h => hz (by simp only [h]; exact EReal.coe_mul_top_of_pos ha)
    obtain ⟨h1, h2, h3⟩ := hu.mean_le z ρ hρ hsub hz'
    simp only [EReal.toReal_mul, EReal.toReal_coe]
    refine ⟨h1.mono fun y h => hne _ h, h2.const_mul a, ?_⟩
    rw [setAverage_eq, integral_const_mul, smul_eq_mul, mul_left_comm, ← smul_eq_mul (a := _⁻¹),
      ← setAverage_eq]
    exact mul_le_mul_of_nonneg_left h3 ha.le

/-- The Green function with pole `x` is superharmonic. -/
lemma superharmonicOn_green (hn : 2 ≤ n) (hr : 0 < r) (hx : x ∈ ball c r) :
    SuperharmonicOn (fun y => (green c r x y : EReal)) (ball c r) := by
  have hq : ∀ y ∈ ball c r, 0 < refl c r x y := fun y hy =>
    refl_pos hr hx (ball_subset_closedBall hy)
  refine (((superharmonic_pole hn x).mono_univ isOpen_ball).add_smooth (by omega) isOpen_ball
    (f := fun y => -har c r x y) (fun y hy => (contDiffAt_har (hq y hy) 2).neg)
    (fun y hy => ?_)).congr fun y hy => ?_
  · have : Δ (fun y => -har c r x y) y = -Δ (har c r x) y := congrFun (laplacian_neg) y
    rw [this, lap_har hr (hq y hy), neg_zero]
  · by_cases h : y = x
    · subst h
      rw [green_self, pole, ite_eq_left rfl]
      exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    · rw [green_of_ne h, pole, ite_eq_right h, ← EReal.coe_add, EReal.coe_ennreal_ofReal,
        max_eq_left (gr_pos hn hr hx hy h).le]
      rfl

lemma measurable_green (c : Eu n) (r : ℝ) :
    Measurable fun q : Eu n × Eu n => green c r q.1 q.2 := by
  have h1 : Measurable fun q : Eu n × Eu n => gr c r q.1 q.2 := by
    refine Measurable.sub (measurable_fundamental.comp (measurable_snd.sub measurable_fst)) ?_
    have h2 : Measurable (profile n) := by
      unfold profile
      split_ifs
      · exact (Real.measurable_log.neg).div_const 2
      · exact measurable_id.pow_const _
    refine h2.comp ?_
    unfold refl
    fun_prop
  unfold green
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst) measurable_const h1.ennreal_ofReal

/-! ### Swept functions -/

variable {A : Set (Eu n)} {g : Eu n → ℝ≥0∞}

lemma reduced_le {h : Eu n → ℝ≥0∞} (hh : SuperharmonicOn (fun z => (h z : EReal)) Ω)
    (hA : ∀ z ∈ A, g z ≤ h z) (y : Eu n) : reduced Ω A g y ≤ h y :=
  iInf₂_le h ⟨hh, hA⟩

lemma le_reduced {y : Eu n} (hy : y ∈ A) : g y ≤ reduced Ω A g y :=
  le_iInf₂ fun _ hh => hh.2 y hy

lemma swept_le_reduced (y : Eu n) : swept Ω A g y ≤ reduced Ω A g y :=
  liminf_le_of_frequently_le' (frequently_iff.2 fun hU => ⟨y, mem_of_mem_nhds hU, le_rfl⟩)

/-- The swept function is lower semicontinuous. -/
lemma eventually_le_swept {y : Eu n} {a : ℝ≥0∞} (h : a < swept Ω A g y) :
    ∀ᶠ z in 𝓝 y, a ≤ swept Ω A g z := by
  have h1 : ∀ᶠ z in 𝓝 y, a < reduced Ω A g z := eventually_lt_of_lt_liminf h
  filter_upwards [eventually_eventually_nhds.2 h1] with z hz
  exact le_liminf_of_le (by isBoundedDefault) (hz.mono fun _ h => h.le)

/-- The swept function and the reduced function are equal outside a polar set. -/
lemma isPolar_exceptional (hFC : FundamentalConvergence n) (hΩ : IsOpen Ω) :
    IsPolar {y ∈ Ω | swept Ω A g y < reduced Ω A g y} := by
  have h1 := hFC Ω ((fun (v : Eu n → ℝ≥0∞) z => (v z : EReal)) ''
    {v | SuperharmonicOn (fun z => (v z : EReal)) Ω ∧ ∀ z ∈ A, g z ≤ v z}) hΩ
    (by rintro _ ⟨v, hv, rfl⟩; exact hv.1)
    (fun K _ _ => ⟨0, by rintro _ ⟨v, hv, rfl⟩ y _; exact EReal.coe_ennreal_nonneg _⟩)
  refine h1.mono fun y hy => ⟨hy.1, ?_⟩
  obtain ⟨a, ha1, ha2⟩ := exists_between hy.2
  obtain ⟨b, hb1, hb2⟩ := exists_between ha2
  have h2 : ∃ᶠ z in 𝓝 y, reduced Ω A g z < a := frequently_lt_of_liminf_lt (by isBoundedDefault) ha1
  refine lt_of_le_of_lt (liminf_le_of_frequently_le' (x := (a : EReal)) (h2.mono fun z hz => ?_))
    (lt_of_lt_of_le (EReal.coe_ennreal_lt_coe_ennreal_iff.2 hb1) (le_iInf₂ ?_))
  · simp only [reduced, iInf_lt_iff] at hz
    obtain ⟨v, hv, hvz⟩ := hz
    exact (iInf₂_le _ (mem_image_of_mem _ hv)).trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 hvz.le)
  · rintro _ ⟨v, hv, rfl⟩
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (hb2.le.trans (iInf₂_le v hv))

/-- Sweeping on a polar set gives zero. -/
lemma swept_polar (hn : 1 ≤ n) {Z : Set (Eu n)} (hZ : IsPolar Z) (hAZ : A ⊆ Z) (y : Eu n)
    (hy : y ∈ ball c r) : swept (ball c r) A g y = 0 := by
  obtain ⟨u, hu, hZu⟩ := hZ
  obtain ⟨m, hm, hmu⟩ := exists_lower_bound hu (isCompact_closedBall c r)
  have h1 : ∀ z ∈ ball c r, u z ≠ ⊤ → reduced (ball c r) A g z = 0 := by
    intro z hz hzu
    have h2 : ∀ ε : ℝ, 0 < ε → reduced (ball c r) A g z ≤ ENNReal.ofReal (ε * ((u z).toReal + m)) := by
      intro ε hε
      set v : Eu n → ℝ≥0∞ := fun w => ((ε : EReal) * (u w + (m : ℝ))).toENNReal with hv
      have hpos : ∀ w ∈ ball c r, 0 ≤ (ε : EReal) * (u w + (m : ℝ)) := by
        intro w hw
        refine mul_nonneg (by exact_mod_cast hε.le) ?_
        have h3 := add_le_add_left (hmu w (ball_subset_closedBall hw)) ((m : ℝ) : EReal)
        rwa [← EReal.coe_add, neg_add_cancel, EReal.coe_zero] at h3
      have hs : SuperharmonicOn (fun w => (v w : EReal)) (ball c r) :=
        (((hu.mono_univ isOpen_ball).add_smooth hn isOpen_ball (f := fun _ => m)
          (fun _ _ => contDiffAt_const) (fun w _ => (congrFun laplacian_const w).le)).const_mul
          hε).congr fun w hw => (EReal.coe_toENNReal (hpos w hw)).symm
      refine (reduced_le hs (fun w hw => ?_) z).trans (le_of_eq ?_)
      · simp only [hv, hZu w (hAZ hw)]
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos hε]
        simp
      · simp only [hv]
        rw [← EReal.coe_toReal hzu (hu.ne_bot z (mem_univ _)), ← EReal.coe_add, ← EReal.coe_mul,
          EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe, EReal.toReal_coe]
    have h4 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε * ((u z).toReal + m))) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ => ENNReal.ofReal (ε * ((u z).toReal + m)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h5 := this.tendsto 0
      simp only [zero_mul, ENNReal.ofReal_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    refine le_antisymm (ge_of_tendsto h4 ?_) zero_le
    filter_upwards [self_mem_nhdsWithin] with ε hε using h2 ε hε
  refine le_antisymm (liminf_le_of_frequently_le' (frequently_iff.2 fun {U} hU => ?_)) zero_le
  have h2 : U ∩ ball c r ∈ 𝓝 y := inter_mem hU (isOpen_ball.mem_nhds hy)
  obtain ⟨z, hz, hzu⟩ : ∃ z ∈ U ∩ ball c r, u z ≠ ⊤ := by
    by_contra! h3
    exact (Measure.measure_pos_of_mem_nhds volume h2).ne'
      (measure_mono_null (fun z hz => not_not.2 (h3 z hz)) (ae_iff.1 hu.ae_ne_top))
  exact ⟨z, hz.1, (h1 z hz.2 hzu).le⟩

end FinelyOpenFinitePaths
