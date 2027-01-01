import Conjectures.PlanarShortWindows.Levels

/-! # Locating a moving threshold

Equation (17) of the written proof: the crossing index at which the fraction of missed sites falls
below `e^{-t}` is close to `t log m / c`. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- At least the fraction `e^{-t}` of the sites of `V` lies in `T`. -/
def Big (t : ℝ) (V T : Finset Site) : Prop := Real.exp (-t) * V.card ≤ T.card

lemma Big.anti {s t : ℝ} (h : s ≤ t) {V T : Finset Site} (hb : Big s V T) : Big t V T :=
  le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Nat.cast_nonneg _)) hb

lemma Big.mono {t : ℝ} {V T T' : Finset Site} (h : T ⊆ T') (hb : Big t V T) : Big t V T' :=
  le_trans hb (by exact_mod_cast Finset.card_le_card h)

lemma Big.pos {t : ℝ} {V T : Finset Site} (hV : 0 < V.card) (hb : Big t V T) : 1 ≤ T.card := by
  have h1 : (0 : ℝ) < T.card := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (by exact_mod_cast hV)) hb
  exact_mod_cast h1

/-- Large thresholds only ask for one site. -/
lemma Big.cap {t : ℝ} {m : ℕ} (hm : 1 ≤ m) {V T : Finset Site} (hV : 0 < V.card) (hV' : V.card ≤ m + 1)
    (hb : Big t V T) : Big (min t (Real.log m) + 1) V T := by
  rcases le_total t (Real.log m) with h | h
  · rw [min_eq_left h]; exact hb.anti (by linarith)
  · rw [min_eq_right h]
    have h1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hb.pos hV
    refine le_trans ?_ h1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hV1 : (V.card : ℝ) ≤ m + 1 := by exact_mod_cast hV'
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log m), Real.exp_log (by linarith)]
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le two_pos (by have := Real.add_one_le_exp (1 : ℝ); linarith)
    calc (m : ℝ)⁻¹ * Real.exp (-1) * V.card ≤ (m : ℝ)⁻¹ * (1 / 2) * (2 * m) := by gcongr; linarith
      _ = 1 := by field_simp

/-- The crossing index at the relative position `1 + δ`. -/
noncomputable def kk (m : ℕ) (s δ : ℝ) : ℕ := ⌈(1 + δ) * (s * Real.log m / cc)⌉₊

variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {b r : ι → ℝ} {t : ι → ℝ}

lemma kk_ge (m : ℕ) (s δ : ℝ) : (1 + δ) * (s * Real.log m / cc) ≤ kk m s δ := Nat.le_ceil _

lemma kk_le {m : ℕ} {s δ : ℝ} (h : 0 ≤ (1 + δ) * (s * Real.log m / cc)) :
    (kk m s δ : ℝ) ≤ (1 + δ) * (s * Real.log m / cc) + 1 := (Nat.ceil_lt_add_one h).le

lemma kk_pos {m : ℕ} {s δ : ℝ} (hδ : -1 < δ) (hs : 0 < s) (hm : 0 < Real.log m) : 1 ≤ kk m s δ :=
  Nat.ceil_pos.2 (mul_pos (by linarith) (div_pos (mul_pos hs hm) cc_pos))

/-- The Markov bound for the event that many sites are missed. -/
lemma big_markov (hM : Mid l m b r) {η : ℝ} (hη : 0 < η) : ∀ᶠ i in l, ∀ E : ℕ, 1 ≤ E → ∀ t : ℝ,
    PP {p | Inside (r i) (rng (m i) p.1) ∧ Big t (rng (m i) p.1) (mis (r i) (rng (m i) p.1) E p.2)} ≤
      2 * Real.exp (t - ((E - 1 : ℕ) : ℝ) * ((1 - η) * cc / Real.log (m i))) := by
  filter_upwards [miss_first hM hη] with i hi E hE t
  refine (PP_rng_and_le (m i) (P := Inside (r i)) (Q := fun V ω => Big t V (mis (r i) V E ω))
    (fun V => meas_mis (r i) V E fun T => Big t V T) fun ζ hζ => ?_).trans
    (mul_le_of_le_one_right (by positivity) (Pr_le_one _))
  have hV : (0 : ℝ) < (rng (m i) ζ).card := by exact_mod_cast card_rng_pos (m i) ζ
  refine (mis_markov _ E (mul_pos (Real.exp_pos _) hV) fun y hy => (hi y (hζ y hy) E hE).1).trans (le_of_eq ?_)
  rw [sub_eq_add_neg t, Real.exp_add, Real.exp_neg t]
  field_simp

/-- **Equation (17)**: the location of the threshold, when its relative position converges. -/
lemma sharp [l.NeBot] (hD : DPRZ) (hm : Tendsto m l atTop) {t₀ : ℝ} (ht₀ : 0 < t₀) (ht : ∀ i, t₀ ≤ t i) {α : ℝ}
    (hα : Tendsto (fun i => min (t i) (Real.log (m i)) / Real.log (m i)) l (𝓝 α)) :
    ∃ b r : ι → ℝ, Mid l m b r ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      Tendsto (fun i => PP {p | ¬ Big (t i) (rng (m i) p.1)
        (mis (r i) (rng (m i) p.1) (kk (m i) (min (t i) (Real.log (m i))) (-δ)) p.2)}) l (𝓝 0) ∧
      Tendsto (fun i => PP {p | Inside (r i) (rng (m i) p.1) ∧ Big (t i) (rng (m i) p.1)
        (mis (r i) (rng (m i) p.1) (kk (m i) (min (t i) (Real.log (m i))) δ) p.2)}) l (𝓝 0) := by
  have hc := cc_pos
  have hL : Tendsto (fun i => Real.log (m i)) l atTop := log_cast_top.comp hm
  set s : ι → ℝ := fun i => min (t i) (Real.log (m i)) with hs
  have hs0 : ∀ᶠ i in l, t₀ ≤ s i := by
    filter_upwards [hL.eventually_ge_atTop t₀] with i hi using le_min (ht i) hi
  by_cases h0 : α = 0
  · subst h0
    have hsL : Tendsto (fun i => √(s i / Real.log (m i))) l (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hα; rwa [Real.sqrt_zero] at this
    have hM : Mid l m (fun i => √(Real.log (m i) / s i)) fun i => √(m i) * Real.exp √(Real.log (m i) / s i) :=
      { m_top := hm
        b_top := by
          refine Real.tendsto_sqrt_atTop.comp ?_
          have h1 : Tendsto (fun i => s i / Real.log (m i)) l (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨hα, ?_⟩
            filter_upwards [hs0, hL.eventually_gt_atTop 0] with i h1 h2
            exact div_pos (ht₀.trans_le h1) h2
          exact h1.inv_tendsto_nhdsGT_zero.congr fun i => by simp
        small := by
          have h1 : Tendsto (fun i => √(1 / t₀) * (√(Real.log (m i)))⁻¹) l (𝓝 0) := by
            have := (Real.tendsto_sqrt_atTop.comp hL).inv_tendsto_atTop.const_mul √(1 / t₀); simpa using this
          refine squeeze_zero' ?_ ?_ h1
          · filter_upwards [hL.eventually_gt_atTop 0] with i hi; positivity
          · filter_upwards [hs0, hL.eventually_gt_atTop 0] with i h1 h2
            have h3 : Real.log (m i) / s i ≤ 1 / t₀ * Real.log (m i) := by
              rw [one_div_mul_eq_div]; gcongr
            calc √(Real.log (m i) / s i) / Real.log (m i) ≤ √(1 / t₀ * Real.log (m i)) / Real.log (m i) := by
                  gcongr
              _ = √(1 / t₀) * (√(Real.log (m i)) / Real.log (m i)) := by
                  rw [Real.sqrt_mul (by positivity), mul_div_assoc]
              _ = _ := by rw [Real.sqrt_div_self', ← one_div (√(Real.log (m i)))]
        r_eq := fun i => rfl }
    refine ⟨_, _, hM, fun δ hδ hδ1 => ?_⟩
    have hts : ∀ᶠ i in l, s i = t i := by
      filter_upwards [hα.eventually_lt_const one_pos, hL.eventually_gt_atTop 0] with i h1 h2
      rw [div_lt_one h2] at h1
      exact min_eq_left (by by_contra h3; exact absurd h1 (not_lt.2 (by rw [min_eq_right (not_le.1 h3).le])))
    have key : ∀ δ' : ℝ, -1 < δ' → δ' < 1 → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i => PP {p | ε * (pm (m i) (max 1 (kk (m i) (s i) δ')) * (rng (m i) p.1).card) ≤
          |((mis (√(m i) * Real.exp √(Real.log (m i) / s i)) (rng (m i) p.1) (max 1 (kk (m i) (s i) δ')) p.2).card : ℝ) -
            pm (m i) (max 1 (kk (m i) (s i) δ')) * (rng (m i) p.1).card|}) l (𝓝 0) := by
      intro δ' h1 h2 ε hε
      refine concentration hM (k := fun i => max 1 (kk (m i) (s i) δ')) (fun i => le_max_left _ _) ?_ hε
      have h3 : Tendsto (fun i => (2 / cc + 1 / t₀ * (Real.log (m i))⁻¹) *
          (√(s i / Real.log (m i)) ^ 2 + √(s i / Real.log (m i)))) l (𝓝 0) := by
        have h4 := ((hL.inv_tendsto_atTop.const_mul (1 / t₀)).const_add (2 / cc)).mul ((hsL.pow 2).add hsL)
        simpa using h4
      refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h3
      filter_upwards [hs0, hL.eventually_gt_atTop 0] with i h4 h5
      have hsp : 0 < s i := ht₀.trans_le h4
      have h6 := kk_pos (m := m i) h1 hsp h5
      rw [max_eq_right h6]
      have h7 := kk_le (m := m i) (s := s i) (δ := δ') (mul_nonneg (by linarith) (by positivity))
      have h8 : (kk (m i) (s i) δ' : ℝ) ≤ (2 / cc + 1 / t₀ * (Real.log (m i))⁻¹) * (s i * Real.log (m i)) := by
        refine h7.trans ?_
        have h9 : (1 + δ') * (s i * Real.log (m i) / cc) ≤ 2 * (s i * Real.log (m i) / cc) := by gcongr; linarith
        have h10 : 1 ≤ s i / t₀ := by rw [le_div_iff₀ ht₀]; linarith
        have h11 : (2 / cc + 1 / t₀ * (Real.log (m i))⁻¹) * (s i * Real.log (m i)) =
            2 * (s i * Real.log (m i) / cc) + s i / t₀ := by field_simp
        linarith
      have h12 : √(s i / Real.log (m i)) ^ 2 = s i / Real.log (m i) := Real.sq_sqrt (by positivity)
      have h13 : s i * Real.log (m i) * (1 + √(Real.log (m i) / s i)) / Real.log (m i) ^ 2 =
          √(s i / Real.log (m i)) ^ 2 + √(s i / Real.log (m i)) := by
        have h14 : √(Real.log (m i) / s i) * (s i / Real.log (m i)) = √(s i / Real.log (m i)) := by
          rw [show Real.log (m i) / s i = (s i / Real.log (m i))⁻¹ by rw [inv_div], Real.sqrt_inv]
          nth_rewrite 2 [← h12]
          have : √(s i / Real.log (m i)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
          field_simp
        rw [h12, ← h14]
        field_simp
      calc _ ≤ (2 / cc + 1 / t₀ * (Real.log (m i))⁻¹) * (s i * Real.log (m i)) *
            (1 + √(Real.log (m i) / s i)) / Real.log (m i) ^ 2 := by gcongr
        _ = _ := by rw [← h13]; ring
    constructor
    · -- below
      set ε := 1 - Real.exp (-(δ * t₀ / 2)) with hε
      have hε0 : 0 < ε := by
        rw [hε, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]; positivity
      refine squeeze_zero' (Eventually.of_forall fun i => PP_nonneg _) ?_ (key (-δ) (by linarith) (by linarith) ε hε0)
      filter_upwards [hs0, hL.eventually_gt_atTop 0, hts, hL.eventually_ge_atTop (2 * cc / (δ * t₀))]
        with i h1 h2 h3 h4
      have hsp : 0 < s i := ht₀.trans_le h1
      rw [max_eq_right (kk_pos (m := m i) (δ := -δ) (by linarith) hsp h2)]
      refine PP_mono fun p hp => ?_
      have hp' : ¬ Big (t i) _ _ := hp
      by_contra h5
      rw [mem_ofPred_eq, not_le] at h5
      have h5 := (abs_lt.1 h5).1
      refine hp' ?_
      change Real.exp (-t i) * _ ≤ ((mis _ _ (kk (m i) (s i) (-δ)) p.2).card : ℝ)
      rw [← h3]
      have h6 : Real.exp (-s i) ≤ (1 - ε) * pm (m i) (kk (m i) (s i) (-δ)) := by
        rw [hε, sub_sub_cancel, pm, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h7 := kk_le (m := m i) (s := s i) (δ := -δ) (mul_nonneg (by linarith) (by positivity))
        have h8 : (kk (m i) (s i) (-δ) : ℝ) * (cc / Real.log (m i)) ≤ (1 - δ) * s i + cc / Real.log (m i) := by
          refine (mul_le_mul_of_nonneg_right h7 (by positivity)).trans (le_of_eq ?_)
          field_simp; ring
        have h9 : cc / Real.log (m i) ≤ δ * t₀ / 2 := by
          rw [div_le_iff₀ h2]
          rw [div_le_iff₀ (by positivity)] at h4; linarith
        have h10 : δ * t₀ ≤ δ * s i := mul_le_mul_of_nonneg_left h1 hδ.le
        linarith
      have h7 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) (rng (m i) p.1).card)
      linarith
    · -- above
      set ε := Real.exp (δ * t₀) - 1 with hε
      have hε0 : 0 < ε := by
        rw [hε, sub_pos, Real.one_lt_exp_iff]; positivity
      refine squeeze_zero' (Eventually.of_forall fun i => PP_nonneg _) ?_ (key δ (by linarith) (by linarith) ε hε0)
      filter_upwards [hs0, hL.eventually_gt_atTop 0, hts] with i h1 h2 h3
      have hsp : 0 < s i := ht₀.trans_le h1
      rw [max_eq_right (kk_pos (m := m i) (δ := δ) (by linarith) hsp h2)]
      refine PP_mono fun p hp => ?_
      have hp' : Real.exp (-t i) * _ ≤ ((mis _ _ (kk (m i) (s i) δ) p.2).card : ℝ) := hp.2
      rw [← h3] at hp'
      have h6 : (1 + ε) * pm (m i) (kk (m i) (s i) δ) ≤ Real.exp (-s i) := by
        rw [hε, add_sub_cancel, pm, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h7 := kk_ge (m i) (s i) δ
        have h8 : (1 + δ) * s i ≤ (kk (m i) (s i) δ : ℝ) * (cc / Real.log (m i)) := by
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h7 (by positivity))
          field_simp
        have h10 : δ * t₀ ≤ δ * s i := mul_le_mul_of_nonneg_left h1 hδ.le
        linarith
      have h7 := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) (rng (m i) p.1).card)
      rw [mem_ofPred_eq]
      refine le_trans ?_ (le_abs_self _)
      linarith
  · -- a positive logarithmic fraction
    have hα0 : 0 ≤ α := ge_of_tendsto hα (by
      filter_upwards [hs0, hL.eventually_gt_atTop 0] with i h1 h2 using div_nonneg (ht₀.le.trans h1) h2.le)
    have hα0 : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
    have hα1 : α ≤ 1 := le_of_tendsto hα (by
      filter_upwards [hL.eventually_gt_atTop 0] with i h2
      rw [div_le_one h2]; exact min_le_right _ _)
    have hM : Mid l m (fun i => √(Real.log (m i))) fun i => √(m i) * Real.exp √(Real.log (m i)) := mid_of hm
    refine ⟨_, _, hM, fun δ hδ hδ1 => ?_⟩
    have hinv : Tendsto (fun i => (Real.log (m i))⁻¹) l (𝓝 0) := hL.inv_tendsto_atTop
    constructor
    · -- below
      have hδα : 0 < δ * α := by positivity
      have hδα1 : δ * α ≤ δ := mul_le_of_le_one_right hδ.le hα1
      have hu : Tendsto (fun i => (1 - δ) * (s i / Real.log (m i)) + cc * (Real.log (m i))⁻¹ ^ 2) l
          (𝓝 ((1 - δ) * α)) := by
        have := (hα.const_mul (1 - δ)).add ((hinv.pow 2).const_mul cc); simpa using this
      have hg : Tendsto (fun i => s i / Real.log (m i) - Real.log 2 * (Real.log (m i))⁻¹ -
          ((1 - δ) * (s i / Real.log (m i)) + cc * (Real.log (m i))⁻¹ ^ 2)) l (𝓝 (δ * α)) := by
        have h1 := (hα.sub (hinv.const_mul (Real.log 2))).sub hu
        rw [mul_zero, sub_zero, show α - (1 - δ) * α = δ * α by ring] at h1
        exact h1
      refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (PP_nonneg _), fun a ha => ?_⟩
      filter_upwards [level_low hD hM (show 0 < δ * α / 4 by positivity) (by linarith) (half_pos ha), hs0,
        hL.eventually_gt_atTop 0, hu.eventually_lt_const (show (1 - δ) * α < 1 - δ * α / 4 by linarith),
        hg.eventually_const_lt (show δ * α / 4 < δ * α by linarith), hm.eventually_ge_atTop 1]
        with i h1 h2 h3 h4 h5 h6
      have hsp : 0 < s i := ht₀.trans_le h2
      have h7 := kk_le (m := m i) (s := s i) (δ := -δ) (mul_nonneg (by linarith) (by positivity))
      have h8 : cc * (kk (m i) (s i) (-δ) : ℝ) / Real.log (m i) ^ 2 ≤
          (1 - δ) * (s i / Real.log (m i)) + cc * (Real.log (m i))⁻¹ ^ 2 := by
        calc _ ≤ cc * ((1 + -δ) * (s i * Real.log (m i) / cc) + 1) / Real.log (m i) ^ 2 := by gcongr
          _ = _ := by field_simp; ring
      refine ((PP_mono fun p hp => ?_).trans (h1 _ (kk_pos (by linarith) hsp h3) (h8.trans h4.le))).trans_lt
        (half_lt_self ha)
      have hp' : ¬ Big (t i) _ _ := hp
      unfold Big at hp'
      refine (not_le.1 hp').le.trans ?_
      have hm1 : (1 : ℝ) ≤ m i := by exact_mod_cast h6
      have hV : ((rng (m i) p.1).card : ℝ) ≤ 2 * m i := by
        have : ((rng (m i) p.1).card : ℝ) ≤ m i + 1 := by exact_mod_cast card_rng_le _ _
        linarith
      have h9 : Real.exp (-t i) * (rng (m i) p.1).card ≤ Real.exp (-s i) * (2 * m i) := by
        gcongr; exact min_le_left _ _
      refine h9.trans ?_
      have h10 : Real.exp (-s i) * (2 * m i) = Real.exp (-s i + (Real.log 2 + Real.log (m i))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log two_pos, Real.exp_log (by linarith)]
      rw [h10]
      refine Real.exp_le_exp.2 ?_
      have h11 : -s i + (Real.log 2 + Real.log (m i)) =
          Real.log (m i) * (1 - (s i / Real.log (m i) - Real.log 2 * (Real.log (m i))⁻¹)) := by field_simp; ring
      rw [h11]
      exact mul_le_mul_of_nonneg_left (by linarith) h3.le
    · -- above
      have hst : Tendsto s l atTop := by
        have h1 := Tendsto.pos_mul_atTop hα0 hα hL
        refine h1.congr' ?_
        filter_upwards [hL.eventually_gt_atTop 0] with i hi using div_mul_cancel₀ _ hi.ne'
      have hlim : Tendsto (fun i => 2 * Real.exp (1 + cc * (Real.log (m i))⁻¹ - δ / 2 * s i)) l (𝓝 0) := by
        have h1 : Tendsto (fun i => 1 + cc * (Real.log (m i))⁻¹ - δ / 2 * s i) l atBot := by
          have h2 := (tendsto_neg_atTop_atBot.comp (hst.const_mul_atTop (half_pos hδ))).atBot_add
            ((hinv.const_mul cc).const_add 1)
          refine h2.congr fun i => ?_
          simp only [Function.comp_apply]; ring
        have := (Real.tendsto_exp_atBot.comp h1).const_mul 2
        simpa using this
      refine squeeze_zero' (Eventually.of_forall fun i => PP_nonneg _) ?_ hlim
      filter_upwards [big_markov hM (show 0 < δ / 4 by positivity), hs0, hL.eventually_gt_atTop 0,
        hm.eventually_ge_atTop 1] with i h1 h2 h3 h4
      have hsp : 0 < s i := ht₀.trans_le h2
      have hk := kk_pos (m := m i) (δ := δ) (by linarith) hsp h3
      refine (PP_mono ?_).trans ((h1 _ hk (s i + 1)).trans ?_)
      · rintro p ⟨h5, h6⟩
        exact ⟨h5, h6.cap h4 (card_rng_pos _ _) (card_rng_le _ _)⟩
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
        have h7 := kk_ge (m i) (s i) δ
        have h8 : ((1 + δ) * (s i * Real.log (m i) / cc) - 1) * ((1 - δ / 4) * cc / Real.log (m i)) ≤
            ((kk (m i) (s i) δ - 1 : ℕ) : ℝ) * ((1 - δ / 4) * cc / Real.log (m i)) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg (by linarith) hc.le) h3.le)
          rw [Nat.cast_sub hk, Nat.cast_one]; linarith
        have h9 : ((1 + δ) * (s i * Real.log (m i) / cc) - 1) * ((1 - δ / 4) * cc / Real.log (m i)) =
            (1 + δ) * (1 - δ / 4) * s i - (1 - δ / 4) * (cc * (Real.log (m i))⁻¹) := by field_simp
        have h10 : (1 + δ / 2) * s i ≤ (1 + δ) * (1 - δ / 4) * s i := by
          refine mul_le_mul_of_nonneg_right ?_ hsp.le
          have := mul_le_mul_of_nonneg_left hδ1.le hδ.le; linarith
        have h11 : 0 ≤ δ / 4 * (cc * (Real.log (m i))⁻¹) := by positivity
        linarith

end PlanarShortWindows
