import Conjectures.BerndtssonZeros.Mollify
import Mathlib.Topology.UrysohnsLemma

/-!
# A uniform bound for the approximations

The half-disc integrals of the smooth approximations are bounded after a small translation in the
imaginary directions, which is the same for infinitely many of them.
-/

open MeasureTheory Set Filter Metric Topology

namespace BerndtssonZeros

variable {n : ℕ} {K : Set (Fin n → ℝ)} {u : (Fin n → ℂ) → EReal} {x₀ : Fin n → ℝ} {ρ C : ℝ}
  {l : (Fin n → ℝ) →L[ℝ] ℝ}

lemma swapB {g : (Fin n → ℝ) → ℝ → ℝ} (hg : Continuous fun p : (Fin n → ℝ) × ℝ => g p.1 p.2)
    (r a b : ℝ) : ∫ y in closedBall (0 : Fin n → ℝ) r, ∫ s in a..b, g y s =
      ∫ s in a..b, ∫ y in closedBall (0 : Fin n → ℝ) r, g y s := by
  refine (intervalIntegral_integral_swap ?_).symm
  have h : Continuous fun p : ℝ × (Fin n → ℝ) => g p.2 p.1 :=
    hg.comp (by fun_prop : Continuous fun p : ℝ × (Fin n → ℝ) => (p.2, p.1))
  rw [Measure.prod_restrict]
  have := h.continuousOn.integrableOn_compact (μ := volume)
    ((isCompact_uIcc (a := a) (b := b)).prod (isCompact_closedBall (0 : Fin n → ℝ) r))
  exact this.mono_set (Set.prod_mono uIoc_subset_uIcc le_rfl)

lemma bx_avg {g : (Fin n → ℝ) → ℝ → ℝ → ℝ}
    (hg : Continuous fun p : (Fin n → ℝ) × ℝ × ℝ => g p.1 p.2.1 p.2.2) {r M : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 5, ∀ t ∈ Icc (-3:ℝ) 3, ∫ y in closedBall (0 : Fin n → ℝ) r, g y s t ≤ M) :
    Continuous (fun y => bx 0 5 (-3) 3 (g y)) ∧
      ∫ y in closedBall (0 : Fin n → ℝ) r, bx 0 5 (-3) 3 (g y) ≤ 30 * M := by
  have c1 : Continuous fun p : (Fin n → ℝ) × ℝ => ∫ t in (-3:ℝ)..3, g p.1 p.2 t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (Fin n → ℝ) × ℝ) t => g p.1 p.2 t)
      (hg.comp (by fun_prop : Continuous fun q : ((Fin n → ℝ) × ℝ) × ℝ => (q.1.1, q.1.2, q.2))) _ _
  have c2 : Continuous fun y => bx 0 5 (-3) 3 (g y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y s => ∫ t in (-3:ℝ)..3, g y s t) c1 _ _
  refine ⟨c2, ?_⟩
  simp only [bx]
  rw [swapB c1]
  have e : ∀ s, ∫ y in closedBall (0 : Fin n → ℝ) r, ∫ t in (-3:ℝ)..3, g y s t =
      ∫ t in (-3:ℝ)..3, ∫ y in closedBall (0 : Fin n → ℝ) r, g y s t := fun s =>
    swapB (g := fun y t => g y s t) (hg.comp
      (by fun_prop : Continuous fun q : (Fin n → ℝ) × ℝ => (q.1, s, q.2))) _ _ _
  have hc : IsCompact (closedBall (0 : Fin n → ℝ) r) := isCompact_closedBall _ _
  have c3 : Continuous fun p : ℝ × ℝ => ∫ y in closedBall (0 : Fin n → ℝ) r, g y p.1 p.2 :=
    continuous_parametric_integral_of_continuous
      (f := fun (p : ℝ × ℝ) y => g y p.1 p.2) (hg.comp
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × (Fin n → ℝ) => (q.2, q.1.1, q.1.2))) hc
  simp_rw [e]
  have := bx_mono (a := 0) (b := 5) (c := -3) (d := 3) (by norm_num) (by norm_num) c3
    (continuous_const (y := M)) h
  refine this.trans (le_of_eq ?_)
  simp [bx]; ring

/-- The average in the imaginary directions over a slice. -/
lemma slice_avg (hρ : 0 < ρ) {v Φ : (Fin n → ℂ) → ℝ} (hv : Good v x₀ ρ) (hΦ : Continuous Φ)
    (hc : HasCompactSupport Φ) (h0 : ∀ z, 0 ≤ -v z * Φ z) {ε₀ s t : ℝ} (hs : s ∈ Icc (1/20 : ℝ) 5)
    (ht : t ∈ Icc (-3 : ℝ) 3)
    (h1 : ∀ x ∈ closedBall x₀ (3 * ρ), ∀ y : Fin n → ℝ, ‖y‖ ≤ ε₀ + 3 * (‖x₀‖ + 3 * ρ) →
      dist x x₀ ≤ 5 / 2 * ρ → Φ (cpx (s • x) y) = 1) :
    ∫ y in closedBall (0 : Fin n → ℝ) ε₀, -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) v y s t ≤
      20 ^ n * ∫ z, -v z * Φ z := by
  set η := ct x₀ (9 / 4 * ρ) (5 / 2 * ρ) with hη
  have hw : Wt x₀ ρ η := wt_ct hρ
  have cv := hv.c2.continuous
  have ccpx := continuous_cpx (n := n)
  set G : (Fin n → ℂ) → ℝ := fun z => -v z * Φ z with hG
  have cG : Continuous G := by fun_prop
  have hGc : HasCompactSupport G := hc.mul_left
  have iG : Integrable G := cG.integrable_of_hasCompactSupport hGc
  have hs0 : 0 < s := by linarith [hs.1]
  have iG2 : Integrable fun p : (Fin n → ℝ) × (Fin n → ℝ) => G (cpx p.1 p.2) :=
    (volume_preserving_cpx.integrable_comp_emb measurableEmbedding_cpx).2 iG
  rw [Measure.volume_eq_prod] at iG2
  set H : (Fin n → ℝ) → ℝ := fun x => ∫ y, G (cpx x y) with hH
  have iH : Integrable H := iG2.integral_prod_left
  have H0 : ∀ x, 0 ≤ H x := fun x => integral_nonneg fun _ => h0 _
  have eH : ∫ x, H x = ∫ z, G z := by
    rw [← volume_preserving_cpx.integral_comp measurableEmbedding_cpx, Measure.volume_eq_prod,
      integral_prod _ iG2]
  have pt : ∀ x y : Fin n → ℝ, cm Complex.I y + s • cm 1 x + t • cm Complex.I x =
      cpx (s • x) (t • x + y) :=
    fun x y => by ext i; apply Complex.ext <;> simp [cpx]; ring
  have e1 : ∀ y, -PP η v y s t = ∫ x, η x * -v (cpx (s • x) (t • x + y)) := fun y => by
    rw [PP, pav, ← integral_neg]; congr 1; ext x; rw [pt]; ring
  simp_rw [e1]
  have sw : ∫ y in closedBall (0 : Fin n → ℝ) ε₀, ∫ x, η x * -v (cpx (s • x) (t • x + y)) =
      ∫ x, ∫ y in closedBall (0 : Fin n → ℝ) ε₀, η x * -v (cpx (s • x) (t • x + y)) := by
    refine integral_integral_swap ?_
    have c : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        η p.2 * -v (cpx (s • p.2) (t • p.2 + p.1)) := by
      have := hw.cont
      have a : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => cpx (s • p.2) (t • p.2 + p.1) :=
        ccpx.comp (by fun_prop : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          (s • p.2, t • p.2 + p.1))
      fun_prop
    have i := c.continuousOn.integrableOn_compact (μ := volume)
      ((isCompact_closedBall (0 : Fin n → ℝ) ε₀).prod hw.compact)
    have i' : IntegrableOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        η p.2 * -v (cpx (s • p.2) (t • p.2 + p.1))) (closedBall 0 ε₀ ×ˢ univ) := by
      refine i.of_forall_sdiff_eq_zero (isClosed_closedBall.measurableSet.prod .univ) fun p hp => ?_
      have : p.2 ∉ tsupport η := fun h => hp.2 ⟨hp.1.1, h⟩
      rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at i'
    exact i'
  rw [sw]
  have key : ∀ x, ∫ y in closedBall (0 : Fin n → ℝ) ε₀, η x * -v (cpx (s • x) (t • x + y)) ≤
      H (s • x) := fun x => by
    by_cases hx : η x = 0
    · simp only [hx, zero_mul, integral_zero]; exact H0 _
    have hd : dist x x₀ ≤ 5 / 2 * ρ := ct_dist (by linarith) hx
    have hx3 : x ∈ closedBall x₀ (3 * ρ) := by rw [mem_closedBall]; linarith
    have hxn : ‖x‖ ≤ ‖x₀‖ + 3 * ρ := by
      calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
        _ ≤ ‖x₀‖ + dist x x₀ := by rw [dist_eq_norm]; exact norm_add_le _ _
        _ ≤ _ := by linarith
    have cs : Continuous fun y => G (cpx (s • x) y) := cG.comp (ccpx.comp
      (by fun_prop : Continuous fun y : Fin n → ℝ => (s • x, y)))
    have iS : Integrable fun y => G (cpx (s • x) y) := by
      refine cs.integrable_of_hasCompactSupport (HasCompactSupport.intro
        (hGc.isCompact.image continuous_imV) fun y hy => ?_)
      exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, imV_cpx _ _⟩
    have iS' : Integrable fun y => G (cpx (s • x) (t • x + y)) := iS.comp_add_left (t • x)
    calc _ ≤ ∫ y in closedBall (0 : Fin n → ℝ) ε₀, G (cpx (s • x) (t • x + y)) := by
          refine setIntegral_mono_on ?_ iS'.integrableOn isClosed_closedBall.measurableSet
            fun y hy => ?_
          · refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (Continuous.continuousOn ?_)
            have a : Continuous fun y : Fin n → ℝ => cpx (s • x) (t • x + y) :=
              ccpx.comp (by fun_prop : Continuous fun y : Fin n → ℝ => (s • x, t • x + y))
            fun_prop
          have ht' : |t| ≤ 3 := abs_le.2 ht
          have h2 := h1 x hx3 (t • x + y) (by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs, add_comm]
            exact add_le_add (mem_closedBall_zero_iff.1 hy) (mul_le_mul ht' hxn (norm_nonneg _)
              (by norm_num))) hd
          have h3 : 0 ≤ -v (cpx (s • x) (t • x + y)) := neg_nonneg.2
            (hv.nonpos _ s x hx3 hs0.le (reV_cpx _ _))
          simp only [hG, h2, mul_one]
          exact mul_le_of_le_one_left h3 ct_le_one
      _ ≤ ∫ y, G (cpx (s • x) (t • x + y)) := setIntegral_le_integral iS'
          (Eventually.of_forall fun _ => h0 _)
      _ = H (s • x) := integral_add_left_eq_self (fun y => G (cpx (s • x) y)) (t • x)
  calc _ ≤ ∫ x, H (s • x) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
          (iH.comp_smul hs0.ne') (Eventually.of_forall key)
        refine setIntegral_nonneg isClosed_closedBall.measurableSet fun y _ => ?_
        by_cases hx : η x = 0
        · simp [hx]
        have hd : dist x x₀ ≤ 3 * ρ := hw.supp x hx
        exact mul_nonneg (hw.nonneg x) (neg_nonneg.2 (hv.nonpos _ s x hd hs0.le (reV_cpx _ _)))
    _ = |(s ^ n)⁻¹| * ∫ x, H x := by
        rw [Measure.integral_comp_smul]; simp
    _ ≤ 20 ^ n * ∫ x, H x := by
        refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg H0)
        rw [abs_of_pos (by positivity), inv_le_comm₀ (by positivity) (by positivity), ← inv_pow]
        gcongr; linarith [hs.1]
    _ = _ := by rw [eH]

lemma Good.shift {v : (Fin n → ℂ) → ℝ} (hv : Good v x₀ ρ) (y : Fin n → ℝ) :
    Good (fun z => v (z + cm Complex.I y)) x₀ ρ := by
  have e : ∀ z : Fin n → ℂ, reV (z + cm Complex.I y) = reV z := fun z => by
    rw [reV_add, reV_cm]; simp
  refine ⟨hv.c2.comp (contDiff_id.add contDiff_const), fun z s x hx hs hz => ?_,
    fun z s x hx hs hz w => ?_⟩
  · exact hv.nonpos _ s x hx hs ((e z).trans hz)
  · rw [levi_shift]; exact hv.psh _ s x hx hs ((e z).trans hz) w

lemma Nr_shift (v : (Fin n → ℂ) → ℝ) (y : Fin n → ℝ) (s t : ℝ) :
    Nr (fun z => v (z + cm Complex.I y)) x₀ ρ s t =
      -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) v y s t := by
  rw [Nr, PP, PP, pav, pav]
  congr 2; ext x; congr 2
  simp only [map_zero, zero_add]; abel

/-- After one small translation, the half-disc integrals are bounded for approximations with
arbitrarily small parameter. -/
theorem Loc.exists_shift (h : Loc K u x₀ ρ C l) {ε₀ : ℝ} (hε : 0 < ε₀) :
    ∃ M : ℝ, ∃ y : Fin n → ℝ, ‖y‖ ≤ ε₀ ∧ ∀ δ₀ > 0, ∃ δ, δ ≤ δ₀ ∧ ∃ _ : 0 < δ, ∃ hr : 0 < ρ * δ,
      JJ (Nr (fun z => app u x₀ ρ C l δ hr (z + cm Complex.I y)) x₀ ρ) ≤ M := by
  have hρ := h.pos; have hx0 := h.x0_pos; have hle := h.le
  set Y := ε₀ + 3 * (‖x₀‖ + 3 * ρ) with hY
  set Q : Set (Fin n → ℂ) := (fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => cpx (p.1 • p.2.1) p.2.2) ''
    (Icc (1/20) 5 ×ˢ closedBall x₀ (5 / 2 * ρ) ×ˢ closedBall 0 Y) with hQ
  have ccpx := continuous_cpx (n := n)
  have hQc : IsCompact Q := by
    refine (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image ?_
    exact ccpx.comp (by fun_prop : Continuous fun p : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
      (p.1 • p.2.1, p.2.2))
  set O : Set (Fin n → ℂ) := {z | ∃ s : ℝ, 0 < s ∧ s • reV z ∈ Metric.ball x₀ (3 * ρ)} with hO
  have hOo : IsOpen O := by
    have : O = ⋃ s ∈ Ioi (0:ℝ), (fun z : Fin n → ℂ => s • reV z) ⁻¹' Metric.ball x₀ (3 * ρ) := by
      ext z; simp [hO]
    rw [this]
    have c := continuous_reV (n := n)
    exact isOpen_biUnion fun s _ => isOpen_ball.preimage (by fun_prop)
  have hQO : Q ⊆ O := by
    rintro _ ⟨⟨s, x, y⟩, ⟨hs, hx, _⟩, rfl⟩
    have hs0 : 0 < s := by linarith [hs.1]
    refine ⟨s⁻¹, inv_pos.2 hs0, ?_⟩
    dsimp only
    rw [reV_cpx, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, mem_ball]
    exact (mem_closedBall.1 hx).trans_lt (by linarith)
  obtain ⟨O', hO'o, hQO', hO'O, hO'c⟩ := exists_open_between_and_isCompact_closure hQc hOo hQO
  obtain ⟨Φ, hΦ1, hΦ0, hΦc, hΦb⟩ := exists_continuous_one_zero_of_isCompact hQc
    hO'o.isClosed_compl (disjoint_compl_right_iff_subset.2 hQO')
  have hOcone : ∀ z ∈ O, ∃ s : ℝ, 0 ≤ s ∧ ∃ x ∈ closedBall x₀ (3 * ρ), reV z = s • x := by
    rintro z ⟨s, hs, hz⟩
    exact ⟨s⁻¹, (inv_pos.2 hs).le, _, ball_subset_closedBall hz, by
      rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]⟩
  have hsupp : ∀ z, Φ z ≠ 0 → z ∈ O := fun z hz => by
    by_contra h'
    exact hz (hΦ0 fun h2 => h' (hO'O (subset_closure h2)))
  have hOW : O ⊆ WW x₀ ρ l := by
    rintro z ⟨s, hs, hz⟩
    set x := s • reV z with hx
    have hd : ‖x - x₀‖ < 3 * ρ := by rwa [← dist_eq_norm]
    have l1 : |l x - 1| * ‖x₀‖ ≤ ‖x - x₀‖ := by
      have := h.lam_le (x - x₀); rwa [map_sub, h.lam_one] at this
    have l1' : |l x - 1| < 1 / 4 := by
      by_contra h'; push Not at h'
      nlinarith [mul_le_mul_of_nonneg_right h' hx0.le]
    have b1 := abs_lt.1 l1'
    have e1 : reV z = s⁻¹ • x := by rw [hx, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have hsi := inv_pos.2 hs
    have e2 : ‖x - l x • x₀‖ < 8 * ρ * l x := by
      have : x - l x • x₀ = (x - x₀) - (l x - 1) • x₀ := by ext i; simp; ring
      rw [this]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith
    change 0 < l (reV z) ∧ ‖reV z - l (reV z) • x₀‖ < 8 * ρ * l (reV z)
    rw [e1, map_smul, smul_eq_mul]
    refine ⟨mul_pos hsi (by linarith), ?_⟩
    rw [mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hsi.le]
    calc _ < s⁻¹ * (8 * ρ * l x) := by gcongr
      _ = _ := by ring
  have hsW : tsupport Φ ⊆ WW x₀ ρ l := by
    refine (closure_mono fun z hz => ?_ : tsupport Φ ⊆ closure O').trans (hO'O.trans hOW)
    by_contra h'
    exact hz (hΦ0 h')
  obtain ⟨δ₁, hδ₁, hw⟩ := h.weak Φ.continuous hΦc hsW one_pos
  obtain ⟨CH, hCH, hopf⟩ := hopf
  set I := ∫ z, UU u x₀ C l z * Φ z with hI
  set B := closedBall (0 : Fin n → ℝ) ε₀ with hB
  set N : ℝ := 30 * (20 ^ n * (1 + |I|)) with hN
  have hN0 : 0 ≤ N := by positivity
  set F : ℝ → (Fin n → ℝ) → ℝ := fun δ y => if hr : 0 < ρ * δ then
    bx 0 5 (-3) 3 (fun s t => -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) (app u x₀ ρ C l δ hr) y s t * eta s)
      else 0 with hF
  have hFm : ∀ δ, 0 < δ → δ ≤ δ₁ → Continuous (F δ) ∧ (∀ y, 0 ≤ F δ y) ∧ ∫ y in B, F δ y ≤ N := by
    intro δ hδ hδ1
    have hr : 0 < ρ * δ := by positivity
    have hg := h.good hδ hr
    set v := app u x₀ ρ C l δ hr with hv
    have hwt : Wt x₀ ρ (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) := wt_ct hρ
    have cj : Continuous fun p : (Fin n → ℝ) × ℝ × ℝ =>
        -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) v p.1 p.2.1 p.2.2 * eta p.2.1 := by
      have a1 : Continuous fun p : (Fin n → ℝ) × ℝ × ℝ =>
          PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) v p.1 p.2.1 p.2.2 := by
        refine continuous_cutoff_integral (P := (Fin n → ℝ) × ℝ × ℝ) hwt.cont hwt.compact
          (f := fun p x => v (cm Complex.I p.1 + p.2.1 • cm 1 x + p.2.2 • cm Complex.I x)) ?_
        exact hg.c2.continuous.comp (by fun_prop)
      have := continuous_eta
      fun_prop
    have pos : ∀ z, 0 ≤ -v z * Φ z := fun z => by
      by_cases hz : Φ z = 0
      · simp [hz]
      obtain ⟨s, hs, x, hx, e⟩ := hOcone z (hsupp z hz)
      exact mul_nonneg (neg_nonneg.2 (hg.nonpos z s x hx hs e)) (hΦb z).1
    have hint : ∫ z, -v z * Φ z ≤ 1 + |I| := by
      have := abs_le.1 (hw δ hδ hr hδ1)
      have e : ∫ z, -v z * Φ z = -∫ z, v z * Φ z := by rw [← integral_neg]; simp
      rw [e]; linarith [neg_abs_le I, this.1]
    have hint0 : 0 ≤ ∫ z, -v z * Φ z := integral_nonneg pos
    have slice : ∀ s ∈ Icc (0:ℝ) 5, ∀ t ∈ Icc (-3:ℝ) 3, ∫ y in B,
        -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) v y s t * eta s ≤ 20 ^ n * (1 + |I|) := by
      intro s hs t ht
      have hb : 0 ≤ (20:ℝ) ^ n * (1 + |I|) := by positivity
      rcases le_or_gt s (1/20) with h1 | h1
      · rw [eta_zero h1]; simpa using hb
      rw [integral_mul_const]
      have a1 := slice_avg hρ hg Φ.continuous hΦc pos (ε₀ := ε₀) ⟨h1.le, hs.2⟩ ht
        (fun x _ y hy hd => hΦ1 ⟨(s, x, y), ⟨⟨h1.le, hs.2⟩, mem_closedBall.2 hd,
          mem_closedBall_zero_iff.2 hy⟩, rfl⟩)
      have a2 : 0 ≤ ∫ y in B, -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) v y s t :=
        integral_nonneg fun y => neg_nonneg.2 (PP_nonpos hwt hg y hs.1 t)
      calc _ ≤ ∫ y in B, -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) v y s t :=
            mul_le_of_le_one_right a2 (eta_le_one s)
        _ ≤ _ := a1.trans (by gcongr)
    have := bx_avg cj slice
    have eF : F δ = fun y => bx 0 5 (-3) 3 (fun s t =>
        -PP (ct x₀ (9 / 4 * ρ) (5 / 2 * ρ)) v y s t * eta s) := by
      ext y; simp only [hF]; rw [dite_eq_left hr]
    rw [eF]
    exact ⟨this.1, fun y => bx_nonneg (by norm_num) (by norm_num) fun s hs t _ =>
      mul_nonneg (neg_nonneg.2 (PP_nonpos hwt hg y hs.1 t)) (eta_nonneg s), this.2⟩
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  set V := volume.real B with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume _ hε).ne'
    measure_closedBall_lt_top.ne
  set dj : ℕ → ℝ := fun j => δ₁ / (j + 1) with hdj
  have dj0 : ∀ j, 0 < dj j := fun j => by positivity
  have dj1 : ∀ j, dj j ≤ δ₁ := fun j => div_le_self hδ₁.le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  have fatou := lintegral_liminf_le (μ := volume.restrict B) (u := atTop)
    (f := fun j y => ENNReal.ofReal (F (dj j) y)) fun j =>
      (hFm _ (dj0 j) (dj1 j)).1.measurable.ennreal_ofReal
  have up : liminf (fun j => ∫⁻ y in B, ENNReal.ofReal (F (dj j) y)) atTop ≤ ENNReal.ofReal N := by
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun j => ?_)
    obtain ⟨c, p, i⟩ := hFm _ (dj0 j) (dj1 j)
    rw [← ofReal_integral_eq_lintegral_ofReal (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall p)]
    exact ENNReal.ofReal_le_ofReal i
  have ex : ∃ y ∈ B, liminf (fun j => ENNReal.ofReal (F (dj j) y)) atTop ≤
      ENNReal.ofReal (N / V) := by
    by_contra! hcon
    have : ENNReal.ofReal N < ∫⁻ y in B, liminf (fun j => ENNReal.ofReal (F (dj j) y)) atTop := by
      have e : ENNReal.ofReal N = ∫⁻ _ in B, ENNReal.ofReal (N / V) := by
        rw [setLIntegral_const, ← ENNReal.ofReal_toReal (a := volume B) measure_closedBall_lt_top.ne,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; exact (div_mul_cancel₀ N hV0.ne').symm
      rw [e]
      refine setLIntegral_strict_mono hBm ?_ ?_ ?_ (Eventually.of_forall hcon)
      · exact (measure_closedBall_pos volume _ hε).ne'
      · exact Measurable.liminf fun j => (hFm _ (dj0 j) (dj1 j)).1.measurable.ennreal_ofReal
      · rw [← e]; exact ENNReal.ofReal_ne_top
    exact absurd (this.trans_le (fatou.trans up)) (lt_irrefl _)
  obtain ⟨y, hyB, hy⟩ := ex
  refine ⟨CH * (N / V + 1), y, mem_closedBall_zero_iff.1 hyB, fun δ₀ hδ₀ => ?_⟩
  have fr : ∃ᶠ j in atTop, ENNReal.ofReal (F (dj j) y) < ENNReal.ofReal (N / V + 1) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (hy.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have ev : ∀ᶠ j in atTop, dj j ≤ δ₀ := by
    have : Tendsto dj atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ₁
      rw [mul_zero] at this
      exact this.congr fun j => by rw [hdj]; ring
    exact (this.eventually (gt_mem_nhds hδ₀)).mono fun _ h => h.le
  obtain ⟨j, hj1, hj2⟩ := (fr.and_eventually ev).exists
  have hr : 0 < ρ * dj j := mul_pos hρ (dj0 j)
  refine ⟨dj j, hj2, dj0 j, hr, ?_⟩
  have hg := (h.good (dj0 j) hr).shift y
  have h1 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hj1
  obtain ⟨Fs, Fss, Ft, Ftt, c2, lap⟩ := PP_C2 (wt_ct (x₀ := x₀) hρ) hg 0
  have c2' : C2 (Nr (fun z => app u x₀ ρ C l (dj j) hr (z + cm Complex.I y)) x₀ ρ)
      (fun s t => -Fs s t) (fun s t => -Fss s t) (fun s t => -Ft s t) (fun s t => -Ftt s t) :=
    ⟨fun s t => (c2.ds s t).neg, fun s t => (c2.dss s t).neg, fun s t => (c2.dt s t).neg,
      fun s t => (c2.dtt s t).neg, c2.c.neg, c2.cs.neg, c2.css.neg, c2.ct.neg, c2.ctt.neg⟩
  refine (hopf _ _ _ _ _ c2' (fun s hs t => Nr_nonneg hρ hg hs t) fun s hs t => ?_).trans ?_
  · have := LL_nonneg (wt_ct (x₀ := x₀) hρ) hg 0 hs t
    rw [← lap] at this; linarith
  · refine mul_le_mul_of_nonneg_left ?_ hCH.le
    refine le_trans (le_of_eq ?_) h1.le
    simp only [hF]
    rw [dite_eq_left hr]
    congr 1; ext s t; rw [Nr_shift]

end BerndtssonZeros
