import Conjectures.QueffelecContinuedFractionNormal.Ergodic
import Conjectures.QueffelecContinuedFractionNormal.Maximal
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Long prefixes are good outside a small set

Almost every continued fraction has the Gauss frequencies and denominators growing at most
exponentially. By continuity of measure both hold uniformly from some length on outside a set of
small Lebesgue measure. This gives a weighted bound for finite families of first bad prefixes.
-/

namespace QueffelecContinuedFractionNormal

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem prefix_drop_pre {x : ℝ} {w : List ℕ} {n i : ℕ} (hi : i + w.length ≤ n) :
    w <+: (pre x n).drop i ↔ pre (gauss^[i] x) w.length = w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  have e : (pre x (i + w.length + m)).drop i =
      pre (gauss^[i] x) w.length ++ pre (gauss^[w.length] (gauss^[i] x)) m := by
    rw [add_assoc, pre_add, List.drop_left' (length_pre x i), pre_add]
  rw [e]
  constructor
  · intro h
    exact ((List.prefix_of_prefix_length_le h (List.prefix_append _ _)
      (length_pre _ _).ge).eq_of_length (length_pre _ _).symm).symm
  · intro h
    conv_lhs => rw [← h]
    exact List.prefix_append _ _

open scoped Classical in
/-- The count inside a prefix differs from the number of occurrence starts by at most the length. -/
theorem cnt_pre_bounds {w : List ℕ} (x : ℝ) (n : ℕ) :
    cnt w (pre x n) ≤ ((Finset.range n).filter fun i => pre (gauss^[i] x) w.length = w).card ∧
      ((Finset.range n).filter fun i => pre (gauss^[i] x) w.length = w).card ≤
        cnt w (pre x n) + w.length := by
  rw [cnt, length_pre]
  constructor
  · refine Finset.card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, (prefix_drop_pre ?_).1 hi.2⟩
    have := hi.2.length_le
    have h1 := Finset.mem_range.1 hi.1
    rw [List.length_drop, length_pre] at this
    omega
  · have : ((Finset.range n).filter fun i => pre (gauss^[i] x) w.length = w) ⊆
        ((Finset.range n).filter fun i => w <+: (pre x n).drop i) ∪ Finset.Ico (n - w.length) n := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      by_cases h : i + w.length ≤ n
      · exact Or.inl ⟨hi.1, (prefix_drop_pre h).2 hi.2⟩
      · right; omega
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Nat.card_Ico]; omega

open scoped Classical in
theorem birkhoffSum_cyl {w : List ℕ} {x : ℝ} (hx : x ∈ Irr) (n : ℕ) :
    birkhoffSum gauss ((cyl w).indicator (1 : ℝ → ℝ)) n x =
      ((Finset.range n).filter fun i => pre (gauss^[i] x) w.length = w).card := by
  rw [birkhoffSum, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : gauss^[i] x ∈ cyl w ↔ pre (gauss^[i] x) w.length = w :=
    ⟨fun h => h.2, fun h => ⟨irr_iterate hx i, h⟩⟩
  by_cases h : pre (gauss^[i] x) w.length = w
  · rw [indicator_of_mem (this.2 h), ite_eq_left h]; rfl
  · rw [indicator_of_notMem (fun h' => h (this.1 h')), ite_eq_right h]

/-- Almost every point has the Gauss frequency of a word. -/
theorem ae_disc {w : List ℕ} (hw : Pos w) :
    ∀ᵐ x ∂mu, Tendsto (fun n : ℕ => disc w (pre x n) / n) atTop (𝓝 0) := by
  classical
  have hm : Measurable ((cyl w).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator (measurableSet_cyl w)
  have hi : Integrable ((cyl w).indicator (1 : ℝ → ℝ)) mu :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_cyl w)
  have hv : ∫ x, (cyl w).indicator (1 : ℝ → ℝ) x ∂mu = gm w := by
    rw [integral_indicator_one (measurableSet_cyl w), measureReal_def, mu_cyl hw,
      ENNReal.toReal_ofReal (gm_nonneg w)]
  filter_upwards [ae_tendsto_birkhoffSum_div ergodic_gauss hm hi, ae_mem_irr] with x h hx
  rw [hv] at h
  have h2 : Tendsto (fun n : ℕ => birkhoffSum gauss ((cyl w).indicator (1 : ℝ → ℝ)) n x / n - gm w)
      atTop (𝓝 0) := by simpa using h.sub_const (gm w)
  have h3 : Tendsto (fun n : ℕ => (w.length : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h4 : Tendsto (fun n : ℕ => birkhoffSum gauss ((cyl w).indicator (1 : ℝ → ℝ)) n x / n - gm w -
      (w.length : ℝ) / n) atTop (𝓝 0) := by simpa using h2.sub h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h2 ?_ ?_ <;>
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨b1, b2⟩ := cnt_pre_bounds (w := w) x n
    rw [birkhoffSum_cyl hx, disc, length_pre]
    have b1' : (cnt w (pre x n) : ℝ) ≤
      ((Finset.range n).filter fun i => pre (gauss^[i] x) w.length = w).card := by exact_mod_cast b1
    have b2' : (((Finset.range n).filter fun i => pre (gauss^[i] x) w.length = w).card : ℝ) ≤
      cnt w (pre x n) + w.length := by exact_mod_cast b2
    rw [sub_div, mul_div_cancel_left₀ _ hn0.ne']
    have c1 := div_le_div_of_nonneg_right b1' hn0.le
    have c2 := div_le_div_of_nonneg_right b2' hn0.le
    rw [add_div] at c2
    linarith

/-! ### Growth of denominators -/

theorem integrable_log_cf : Integrable (fun x => Real.log (cf x 0 + 1)) mu := by
  have hm : Measurable fun x => Real.log (cf x 0 + 1) :=
    Real.measurable_log.comp ((measurable_from_top.comp (measurable_cf 0)).add_const 1)
  have h1 : IntegrableOn (fun x : ℝ => 2 * x ^ (-(1 / 2) : ℝ)) Irr := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul 2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    exact this.mono_set fun x hx => ⟨hx.1, hx.2.1.le⟩
  have h2 : IntegrableOn (fun x => Real.log (cf x 0 + 1)) Irr := by
    refine h1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Irr] with x hx
    have c0 : (0 : ℝ) ≤ cf x 0 := by positivity
    have c1 : (cf x 0 : ℝ) ≤ x⁻¹ := by
      have := inv_eq hx
      linarith [(irr_gauss hx).1]
    have hx0 : (0 : ℝ) ≤ x⁻¹ := (inv_pos.2 hx.1).le
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    have e : x ^ (-(1 / 2) : ℝ) = √(x⁻¹) := by
      rw [Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
    rw [e]
    have s0 := Real.sqrt_nonneg x⁻¹
    have s1 := Real.sq_sqrt hx0
    calc Real.log (cf x 0 + 1) ≤ Real.log ((√x⁻¹ + 1) ^ 2) :=
          Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log (√x⁻¹ + 1) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * √x⁻¹ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < √x⁻¹ + 1)]
  have hle : mu ≤ ENNReal.ofReal (1 / Real.log 2) • volume.restrict Irr := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [mu, withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Irr)] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have := log_two_pos
    exact one_div_le_one_div_of_le this (by nlinarith [hx.1])
  exact (h2.smul_measure ENNReal.ofReal_ne_top).mono_measure hle

theorem log_den_pre_le {x : ℝ} (hx : x ∈ Irr) (n : ℕ) :
    Real.log (den (pre x n)) ≤ birkhoffSum gauss (fun x => Real.log (cf x 0 + 1)) n x := by
  induction n generalizing x with
  | zero => simp [pre]
  | succ n ih =>
    have hp := pos_pre (irr_gauss hx) n
    have h0 : (0 : ℝ) < den (pre (gauss x) n) := by exact_mod_cast den_pos hp
    rw [birkhoffSum_succ', pre_succ, den_cons]
    have h1 : (num (pre (gauss x) n) : ℝ) ≤ den (pre (gauss x) n) := by
      exact_mod_cast num_le_den hp
    have h2 : (0 : ℝ) < cf x 0 := by exact_mod_cast cf_pos hx 0
    push_cast
    calc Real.log (cf x 0 * den (pre (gauss x) n) + num (pre (gauss x) n))
        ≤ Real.log ((cf x 0 + 1) * den (pre (gauss x) n)) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log (cf x 0 + 1) + Real.log (den (pre (gauss x) n)) :=
          Real.log_mul (by positivity) h0.ne'
      _ ≤ _ := add_le_add_right (ih (irr_gauss hx)) _

/-- Denominators grow at most exponentially, with an absolute rate. -/
theorem exists_rate : ∃ C : ℕ, ∀ᵐ x ∂mu, ∃ R : ℕ, ∀ n, den (pre x n) ≤ R * 2 ^ (C * n) := by
  have hl := log_two_pos
  obtain ⟨C, hC⟩ := exists_nat_gt ((∫ x, Real.log (cf x 0 + 1) ∂mu) / Real.log 2)
  rw [div_lt_iff₀ hl] at hC
  refine ⟨C, ?_⟩
  have hm : Measurable fun x => Real.log (cf x 0 + 1) :=
    Real.measurable_log.comp ((measurable_from_top.comp (measurable_cf 0)).add_const 1)
  have := ae_bddAbove_birkhoffSum (g := fun x => Real.log (cf x 0 + 1) - C * Real.log 2)
    ergodic_gauss (hm.sub_const _) (integrable_log_cf.sub (integrable_const _)) (by
      rw [integral_sub integrable_log_cf (integrable_const _), integral_const]
      simp only [probReal_univ, one_smul]
      linarith)
  filter_upwards [this, ae_mem_irr] with x ⟨B, hB⟩ hx
  obtain ⟨R, hR⟩ := exists_nat_ge (Real.exp B)
  refine ⟨R, fun n => ?_⟩
  have h1 := log_den_pre_le hx n
  have h2 := hB n
  have e : birkhoffSum gauss (fun x => Real.log (cf x 0 + 1) - C * Real.log 2) n x =
      birkhoffSum gauss (fun x => Real.log (cf x 0 + 1)) n x - n * (C * Real.log 2) := by
    simp [birkhoffSum, Finset.sum_sub_distrib]
  rw [e] at h2
  have h0 : (0 : ℝ) < den (pre x n) := by exact_mod_cast den_pos (pos_pre hx n)
  have h3 : (den (pre x n) : ℝ) ≤ R * 2 ^ (C * n) := by
    calc (den (pre x n) : ℝ) = Real.exp (Real.log (den (pre x n))) := (Real.exp_log h0).symm
      _ ≤ Real.exp (B + (C * n : ℕ) * Real.log 2) := Real.exp_le_exp.2 (by push_cast; linarith)
      _ = Real.exp B * 2 ^ (C * n) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos]
      _ ≤ _ := by gcongr
  exact_mod_cast h3

/-- The prefixes excluded by the grid count. -/
def Bad (F : Finset (List ℕ)) (ε : ℝ) (C L R : ℕ) (U : List ℕ) : Prop :=
  (L ≤ U.length ∧ ∃ w ∈ F, ε * U.length < |disc w U|) ∨ R * 2 ^ (C * U.length) < den U

/-- The set where some prefix is excluded has small Lebesgue measure for suitable thresholds. -/
theorem exists_small : ∃ C : ℕ, ∀ (F : Finset (List ℕ)), (∀ w ∈ F, Pos w) → ∀ ε : ℝ, 0 < ε →
    ∀ η : ℝ, 0 < η → ∃ L R : ℕ,
      volume {x | x ∈ Irr ∧ ∃ n, Bad F ε C L R (pre x n)} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC⟩ := exists_rate
  refine ⟨C, fun F hF ε hε η hη => ?_⟩
  set B : ℕ → Set ℝ := fun N => {x | x ∈ Irr ∧ ∃ n, Bad F ε C N N (pre x n)} with hB
  have hBm : ∀ N, MeasurableSet (B N) := fun N => by
    have : B N = Irr ∩ ⋃ n, {x | Bad F ε C N N (pre x n)} := by ext; simp [hB]
    rw [this]
    exact measurableSet_Irr.inter (MeasurableSet.iUnion fun n => measurableSet_pre n _)
  have hanti : Antitone B := by
    rintro M N hMN x ⟨hx, n, h⟩
    refine ⟨hx, n, ?_⟩
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨hMN.trans h1, h2⟩
    · exact Or.inr ((Nat.mul_le_mul_right _ hMN).trans_lt h)
  have hfin : volume (B 0) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [volume_Irr]; exact ENNReal.one_ne_top) (measure_mono fun x hx => hx.1)
  have hlim := tendsto_measure_iInter_atTop (μ := volume) (s := B)
    (fun N => (hBm N).nullMeasurableSet) hanti ⟨0, hfin⟩
  have hzero : volume (⋂ N, B N) = 0 := by
    have hall : ∀ᵐ x ∂mu, x ∉ ⋂ N, B N := by
      have hd : ∀ᵐ x ∂mu, ∀ w ∈ F, Tendsto (fun n : ℕ => disc w (pre x n) / n) atTop (𝓝 0) :=
        (ae_ball_iff F.countable_toSet).2 fun w hw => ae_disc (hF w hw)
      filter_upwards [hC, hd] with x ⟨R, hR⟩ h2 hmem
      have h3 : ∀ᶠ n : ℕ in atTop, ∀ w ∈ F, |disc w (pre x n) / n| < ε := by
        refine (Finset.eventually_all F).2 fun w hw => ?_
        have := (h2 w hw).eventually (Metric.ball_mem_nhds 0 hε)
        simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using this
      obtain ⟨L, hL⟩ := eventually_atTop.1 h3
      obtain ⟨-, n, h | h⟩ := mem_iInter.1 hmem (max (L + 1) R)
      · obtain ⟨h4, w, hw, h5⟩ := h
        rw [length_pre] at h4 h5
        have hn0 : (0 : ℝ) < n := by
          have := (le_max_left (L + 1) R).trans h4
          exact_mod_cast (by omega : 0 < n)
        have := hL n ((Nat.le_succ L).trans ((le_max_left _ _).trans h4)) w hw
        rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0] at this
        linarith
      · rw [length_pre] at h
        exact absurd ((hR n).trans (Nat.mul_le_mul_right _ (le_max_right _ _))) (not_le.2 h)
    have h2 : ∀ᵐ x ∂(volume.restrict Irr), x ∉ ⋂ N, B N := absCont_mu.ae_le hall
    rw [ae_iff] at h2
    have h3 : {a | ¬ a ∉ ⋂ N, B N} = ⋂ N, B N := by ext; simp
    rw [h3, Measure.restrict_apply (MeasurableSet.iInter hBm)] at h2
    rwa [inter_eq_left.2 fun x hx => (mem_iInter.1 hx 0).1] at h2
  rw [hzero] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  exact ⟨N, N, hN⟩

theorem clen_nonneg (W : List ℕ) : 0 ≤ clen W := by unfold clen; positivity

/-- The total length of finitely many cylinders of first words is at most twice the measure. -/
theorem sum_clen_le (P : List ℕ → Prop) {η : ℝ} (hη : 0 ≤ η)
    (h : volume {x | x ∈ Irr ∧ ∃ n, P (pre x n)} ≤ ENNReal.ofReal η) (G : Finset (List ℕ))
    (hG : ∀ W ∈ G, W ∈ firsts P) : ∑ W ∈ G, clen W ≤ 2 * η := by
  have h1 : ∀ W ∈ G, ENNReal.ofReal (clen W / 2) ≤ volume (cyl W) := fun W hW => by
    have := half_le_volume_ev (hG W hW).1 measurableSet_Irr Subset.rfl
    rwa [volume_Irr, mul_one, ← cyl_eq (hG W hW).1] at this
  have h2 : ∑ W ∈ G, ENNReal.ofReal (clen W / 2) ≤ ENNReal.ofReal η := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← measure_biUnion_finset (fun U hU V hV hne => firsts_disjoint P (hG U hU) (hG V hV) hne)
      fun W _ => measurableSet_cyl W]
    refine le_trans (measure_mono ?_) h
    rw [← iUnion_firsts]
    exact iUnion₂_subset fun W hW => subset_iUnion₂_of_subset W (hG W hW) Subset.rfl
  rw [← ENNReal.ofReal_sum_of_nonneg fun W _ => by linarith [clen_nonneg W],
    ENNReal.ofReal_le_ofReal_iff hη, ← Finset.sum_div] at h2
  linarith

end QueffelecContinuedFractionNormal
