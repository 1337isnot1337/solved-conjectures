import Conjectures.FinelyOpenFinitePaths.Superharmonic

/-!
# The Green function of a ball
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

namespace FinelyOpenFinitePaths

variable {n : ℕ} {c x : Eu n} {r : ℝ}

/-- The squared distance from `y` to the reflection of `x` in the sphere, times the factor
`‖x - c‖ ^ 2 / r ^ 2`. -/
noncomputable def refl (c : Eu n) (r : ℝ) (x y : Eu n) : ℝ :=
  ‖x - c‖ ^ 2 / r ^ 2 * ‖y - c‖ ^ 2 - 2 * inner ℝ (x - c) (y - c) + r ^ 2

/-- The harmonic part of the Green function. -/
noncomputable def har (c : Eu n) (r : ℝ) (x y : Eu n) : ℝ := profile n (refl c r x y)

/-- The Green function of a ball, off the diagonal. -/
noncomputable def gr (c : Eu n) (r : ℝ) (x y : Eu n) : ℝ := fundamental (y - x) - har c r x y

open Classical in
/-- The Green function of the ball `ball c r`. -/
noncomputable def green (c : Eu n) (r : ℝ) (x y : Eu n) : ℝ≥0∞ :=
  if y = x then ∞ else ENNReal.ofReal (gr c r x y)

lemma green_self (c : Eu n) (r : ℝ) (x : Eu n) : green c r x x = ∞ := by simp [green]

lemma green_of_ne {y : Eu n} (hy : y ≠ x) :
    green c r x y = ENNReal.ofReal (gr c r x y) := by simp [green, hy]

lemma refl_sub (hr : 0 < r) (x y : Eu n) : refl c r x y =
    ‖y - x‖ ^ 2 + (r ^ 2 - ‖x - c‖ ^ 2) * (r ^ 2 - ‖y - c‖ ^ 2) / r ^ 2 := by
  have h1 : ‖y - x‖ ^ 2 = ‖y - c‖ ^ 2 - 2 * inner ℝ (x - c) (y - c) + ‖x - c‖ ^ 2 := by
    rw [← sub_sub_sub_cancel_right y x c, norm_sub_sq_real, real_inner_comm]
  rw [refl, h1]
  field_simp
  ring

lemma sq_lt_of_mem (hx : x ∈ ball c r) : ‖x - c‖ ^ 2 < r ^ 2 := by
  rw [mem_ball, dist_eq_norm] at hx
  exact pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero

lemma sq_le_of_mem {y : Eu n} (hy : y ∈ closedBall c r) : ‖y - c‖ ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall, dist_eq_norm] at hy
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2

lemma le_refl' (hr : 0 < r) (hx : x ∈ ball c r) {y : Eu n} (hy : y ∈ closedBall c r) :
    ‖y - x‖ ^ 2 ≤ refl c r x y := by
  rw [refl_sub hr]
  have := div_nonneg (mul_nonneg (sub_nonneg.2 (sq_lt_of_mem hx).le)
    (sub_nonneg.2 (sq_le_of_mem hy))) (sq_nonneg r)
  linarith

lemma refl_pos (hr : 0 < r) (hx : x ∈ ball c r) {y : Eu n} (hy : y ∈ closedBall c r) :
    0 < refl c r x y := by
  by_cases h : y = x
  · subst h
    rw [refl_sub hr]
    have := sub_pos.2 (sq_lt_of_mem hx)
    rw [sub_self, norm_zero]; positivity
  · have := norm_pos_iff.2 (sub_ne_zero.2 h)
    exact lt_of_lt_of_le (by positivity) (le_refl' hr hx hy)

lemma refl_eq_quad (x : Eu n) : refl c r x = quad (‖x - c‖ ^ 2 / r ^ 2)
    (‖x - c‖ ^ 2 / r ^ 2 * ‖c‖ ^ 2 + 2 * inner ℝ (x - c) c + r ^ 2)
    ((x - c) + (‖x - c‖ ^ 2 / r ^ 2) • c) := by
  ext y
  rw [refl, quad, norm_sub_sq_real y c, inner_sub_right, inner_add_left, inner_smul_left,
    real_inner_comm y c]
  simp only [conj_trivial]
  ring

lemma contDiff_refl (x : Eu n) {k : ℕ∞} : ContDiff ℝ k (refl c r x) := by
  rw [refl_eq_quad]; exact contDiff_quad _ _ _

lemma contDiffAt_har {y : Eu n} (hq : 0 < refl c r x y) (k : ℕ∞) :
    ContDiffAt ℝ k (har c r x) y :=
  (contDiffAt_profile hq k).comp y (contDiff_refl x).contDiffAt

lemma lap_har (hr : 0 < r) {y : Eu n} (hq : 0 < refl c r x y) : Δ (har c r x) y = 0 := by
  have h1 : har c r x = fun y => profile n (quad (‖x - c‖ ^ 2 / r ^ 2)
      (‖x - c‖ ^ 2 / r ^ 2 * ‖c‖ ^ 2 + 2 * inner ℝ (x - c) c + r ^ 2)
      ((x - c) + (‖x - c‖ ^ 2 / r ^ 2) • c) y) := by
    ext y; rw [har, refl_eq_quad]
  rw [h1, lap_profile_quad _ _ _ _ (by rw [← refl_eq_quad]; exact hq)]
  have h2 : ‖(x - c) + (‖x - c‖ ^ 2 / r ^ 2) • c‖ ^ 2 - ‖x - c‖ ^ 2 / r ^ 2 *
      (‖x - c‖ ^ 2 / r ^ 2 * ‖c‖ ^ 2 + 2 * inner ℝ (x - c) c + r ^ 2) = 0 := by
    rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_of_nonneg (by positivity)]
    field_simp
    ring
  rw [h2]; ring

lemma eventually_refl_pos {y : Eu n} (hq : 0 < refl c r x y) : ∀ᶠ z in 𝓝 y, 0 < refl c r x z :=
  (contDiff_refl x (k := 0)).continuous.continuousAt.eventually_const_lt hq

lemma harmonicAt_har (hr : 0 < r) {y : Eu n} (hq : 0 < refl c r x y) :
    HarmonicAt (har c r x) y :=
  ⟨contDiffAt_har hq 2, (eventually_refl_pos hq).mono fun _ hz => lap_har hr hz⟩

lemma gr_pos (hn : 2 ≤ n) (hr : 0 < r) (hx : x ∈ ball c r) {y : Eu n} (hy : y ∈ ball c r)
    (h : y ≠ x) : 0 < gr c r x y := by
  have h1 := norm_pos_iff.2 (sub_ne_zero.2 h)
  refine sub_pos.2 (profile_strictAnti hn (by positivity) ?_)
  rw [refl_sub hr]
  have := div_pos (mul_pos (sub_pos.2 (sq_lt_of_mem hx)) (sub_pos.2 (sq_lt_of_mem hy)))
    (pow_pos hr 2)
  linarith

lemma green_pos (hn : 2 ≤ n) (hr : 0 < r) (hx : x ∈ ball c r) {y : Eu n} (hy : y ∈ ball c r) :
    0 < green c r x y := by
  by_cases h : y = x
  · subst h; rw [green_self]; exact ENNReal.zero_lt_top
  · rw [green_of_ne h]; exact ENNReal.ofReal_pos.2 (gr_pos hn hr hx hy h)

lemma continuousAt_gr {y : Eu n} (hq : 0 < refl c r x y) (h : y ≠ x) :
    ContinuousAt (gr c r x) y :=
  (continuousAt_fundamental h).sub (contDiffAt_har hq 0).continuousAt

/-- The Green function is small near the sphere. -/
lemma exists_gr_lt (hr : 0 < r) (hx : x ∈ ball c r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ < r, 0 ≤ ρ ∧ ∀ y ∈ ball c r, ρ < dist y c → y ≠ x ∧ gr c r x y < ε := by
  set d := (r - dist x c) / 2 with hd
  have hd0 : 0 < d := by have := mem_ball.1 hx; rw [hd]; linarith
  set A : Set (Eu n) := closedBall c r ∩ {y | d ≤ dist y x} with hA
  have hAc : IsCompact A := (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hAne : ∀ y ∈ A, y ≠ x := fun y hy h => by
    have := hy.2
    rw [mem_ofPred_eq, h, dist_self] at this
    linarith
  have hcont : ContinuousOn (gr c r x) A := fun y hy =>
    (continuousAt_gr (refl_pos hr hx hy.1) (hAne y hy)).continuousWithinAt
  set T : Set (Eu n) := A ∩ gr c r x ⁻¹' Ici ε with hT
  have hTc : IsCompact T := hAc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed hAc.isClosed isClosed_Ici) inter_subset_left
  have hTr : ∀ y ∈ T, dist y c < r := by
    intro y hy
    refine lt_of_le_of_ne hy.1.1 fun h => ?_
    have h1 : ε ≤ gr c r x y := hy.2
    have h2 : gr c r x y = 0 := by
      rw [gr, har, refl_sub hr, ← dist_eq_norm y c, h, sub_self, mul_zero, zero_div, add_zero,
        fundamental, sub_self]
    linarith
  obtain ⟨ρ, hρr, hρ0, hρ⟩ : ∃ ρ < r, 0 ≤ ρ ∧ ∀ y ∈ T, dist y c ≤ ρ := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨0, hr, le_rfl, by simp [h]⟩
    · obtain ⟨y, hy, hmax⟩ := hTc.exists_isMaxOn h
        (f := fun y => dist y c) (continuous_id.dist continuous_const).continuousOn
      exact ⟨dist y c, hTr y hy, dist_nonneg, fun z hz => hmax hz⟩
  refine ⟨max ρ (dist x c + d), max_lt hρr (by rw [hd]; linarith [mem_ball.1 hx]),
    le_max_of_le_left hρ0, fun y hy hyc => ?_⟩
  have h1 : y ∈ A := ⟨ball_subset_closedBall hy, by
    have := (le_max_right _ _).trans_lt hyc
    have := dist_triangle y x c
    change d ≤ dist y x
    linarith⟩
  refine ⟨hAne y h1, ?_⟩
  by_contra! h2
  exact absurd (hρ y ⟨h1, h2⟩) (not_le.2 ((le_max_left _ _).trans_lt hyc))

/-- The Laplacian of an affine function. -/
lemma lap_affine (β : ℝ) (w y : Eu n) : Δ (quad 0 β w) y = 0 := by
  rw [lap_eq_sum (contDiff_quad 0 β w (k := 2)).contDiffAt]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : (fun y => fderiv ℝ (quad 0 β w) y (ev i)) = fun _ => 2 * (0 - w i) := by
    ext y; rw [fderiv_quad, zero_mul]
  rw [this]; simp

/-- A harmonic function that is less than `ε` near the sphere is less than or equal to `ε`. -/
lemma harmonic_le (hn : 1 ≤ n) {u : Eu n → ℝ} (hu : HarmonicOnNhd u (ball c r)) {ρ ε : ℝ}
    (hρ : ρ < r) (hρ0 : 0 ≤ ρ) (h : ∀ y ∈ ball c r, ρ < dist y c → u y < ε) :
    ∀ y ∈ ball c r, u y ≤ ε := by
  have hr : 0 < r := by linarith
  intro z hz
  by_contra! hlt
  obtain ⟨ρ', h1, h2⟩ := exists_between hρ
  set η := (u z - ε) / (2 * r ^ 2) with hη
  have hη0 : 0 < η := div_pos (sub_pos.2 hlt) (by positivity)
  have hsub : closedBall c ρ' ⊆ ball c r := closedBall_subset_ball h2
  have hcu : ContinuousOn u (ball c r) := hu.continuousOn
  set v : Eu n → ℝ := fun y => u y + η * ‖y - c‖ ^ 2 with hv
  have hz' : z ∈ closedBall c ρ' := by
    by_contra h3
    rw [mem_closedBall, not_le] at h3
    exact absurd (h z hz (h1.trans h3)) (not_lt.2 hlt.le)
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall c ρ').exists_isMaxOn ⟨z, hz'⟩
    (f := v) ((hcu.mono hsub).add (by fun_prop))
  have hmax' : ∀ y ∈ closedBall c ρ', v y ≤ v w := fun y hy => hmax hy
  have hwρ : dist w c ≤ ρ := by
    by_contra! h3
    have h4 := h w (hsub hw) h3
    have h5 : v z ≤ v w := hmax' z hz'
    have h6 : η * ‖w - c‖ ^ 2 ≤ η * r ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_lt_of_mem (hsub hw)).le hη0.le
    have h7 : η * r ^ 2 = (u z - ε) / 2 := by rw [hη]; field_simp
    have h8 : 0 ≤ η * ‖z - c‖ ^ 2 := by positivity
    simp only [hv] at h5
    linarith
  set δ := ρ' - ρ with hδ
  have hδ0 : 0 < δ := sub_pos.2 h1
  have hball : closedBall w δ ⊆ closedBall c ρ' := fun y hy => by
    rw [mem_closedBall] at hy ⊢
    linarith [dist_triangle y w c]
  set β := η * (‖w‖ ^ 2 - ‖c‖ ^ 2) with hβ
  set f : Eu n → ℝ := fun y => -u y + quad 0 β (η • (w - c)) y with hf
  have hfv : ∀ y, f y = -v y + η * ‖y - w‖ ^ 2 := by
    intro y
    simp only [hf, hv, quad, hβ]
    rw [norm_sub_sq_real y w, norm_sub_sq_real y c, inner_smul_left, inner_sub_left,
      real_inner_comm y w, real_inner_comm y c]
    simp only [conj_trivial]
    ring
  have hq2 : ContDiff ℝ 2 (quad 0 β (η • (w - c))) := contDiff_quad 0 β _ (k := 2)
  have hfC : ∀ y ∈ ball c r, ContDiffAt ℝ 2 f y := fun y hy => (hu y hy).1.neg.add hq2.contDiffAt
  have hav := average_le_aux hn isOpen_ball hfC hδ0 (hball.trans hsub) fun y hy => by
    have hyb := hsub (hball hy)
    have e1 : Δ f y = Δ (-u) y + Δ (quad 0 β (η • (w - c))) y :=
      (hu y hyb).1.neg.laplacian_add hq2.contDiffAt
    have e2 : Δ u y = 0 := (hu y hyb).2.eq_of_nhds
    rw [e1, lap_affine, laplacian_neg, Pi.neg_apply, e2]; simp
  have hvol : 0 < volume.real (closedBall w δ) := ENNReal.toReal_pos
    (measure_closedBall_pos _ _ hδ0).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  have hfi : IntegrableOn f (closedBall w δ) := ContinuousOn.integrableOn_compact
    (isCompact_closedBall _ _) fun y hy =>
      (hfC y (hsub (hball hy))).continuousAt.continuousWithinAt
  have hsq : 0 < ∫ y in closedBall w δ, η * ‖y - w‖ ^ 2 := by
    have hci : IntegrableOn (fun y => η * ‖y - w‖ ^ 2) (closedBall w δ) :=
      (by fun_prop : Continuous fun y : Eu n => η * ‖y - w‖ ^ 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y => by positivity) hci]
    have : closedBall w δ \ {w} ⊆
        Function.support (fun y => η * ‖y - w‖ ^ 2) ∩ closedBall w δ := fun y hy =>
      ⟨by
        have h0 := norm_pos_iff.2 (sub_ne_zero.2 hy.2)
        change η * ‖y - w‖ ^ 2 ≠ 0
        positivity, hy.1⟩
    refine lt_of_lt_of_le ?_ (measure_mono this)
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [measure_sdiff_null (measure_singleton w)]
    exact measure_closedBall_pos _ _ hδ0
  have h9 : ∫ y in closedBall w δ, (-v w + η * ‖y - w‖ ^ 2) ≤ ∫ y in closedBall w δ, f y := by
    refine setIntegral_mono_on ?_ hfi measurableSet_closedBall fun y hy => ?_
    · exact (by fun_prop : Continuous fun y : Eu n => -v w + η * ‖y - w‖ ^ 2).continuousOn
        |>.integrableOn_compact (isCompact_closedBall _ _)
    · rw [hfv]; linarith [hmax' y (hball hy)]
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol, hfv w, sub_self, norm_zero] at hav
  rw [integral_add (integrableOn_const
    (isCompact_closedBall _ _).measure_lt_top.ne) ((by fun_prop : Continuous fun y : Eu n =>
    η * ‖y - w‖ ^ 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)),
    setIntegral_const, smul_eq_mul] at h9
  nlinarith

/-- `green c r` is the Green function of the ball. -/
theorem isGreenFunction_green (hn : 2 ≤ n) (hr : 0 < r) :
    IsGreenFunction (ball c r) (green c r) where
  pole x _ := green_self c r x
  singular x hx := ⟨har c r x, fun y hy => harmonicAt_har hr
    (refl_pos hr hx (ball_subset_closedBall hy)), fun y hy h => by
      rw [green_of_ne h]
      exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (gr_pos hn hr hx hy h).le⟩⟩
  minorant x hx u hu hle y hy := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ρ, h1, h2, h3⟩ := exists_gr_lt hr hx hε
    rw [zero_add]
    refine harmonic_le (by omega) hu h1 h2 (fun z hz hzc => ?_) y hy
    obtain ⟨h4, h5⟩ := h3 z hz hzc
    have h6 := hle z hz
    rw [green_of_ne h4] at h6
    exact ((ENNReal.ofReal_le_ofReal_iff (gr_pos hn hr hx hz h4).le).1 h6).trans_lt h5

end FinelyOpenFinitePaths
