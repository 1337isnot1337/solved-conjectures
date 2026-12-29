import Conjectures.QueffelecContinuedFractionNormal.Gauss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Gauss measure is invariant and ergodic
-/

namespace QueffelecContinuedFractionNormal

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The Gauss density. -/
noncomputable def rho (x : ℝ) : ℝ := 1 / (Real.log 2 * (1 + x))

theorem measurable_rho : Measurable rho :=
  measurable_const.div (measurable_const.mul (measurable_const.add measurable_id))

/-- The Gauss measure `dt / ((1 + t) log 2)` on the irrational points of the unit interval. -/
noncomputable def mu : Measure ℝ :=
  (volume.restrict Irr).withDensity fun x => ENNReal.ofReal (rho x)

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem mu_apply {A : Set ℝ} (hA : MeasurableSet A) :
    mu A = ∫⁻ x in A ∩ Irr, ENNReal.ofReal (rho x) := by
  rw [mu, withDensity_apply _ hA, Measure.restrict_restrict hA]

theorem mu_absCont : mu ≪ volume.restrict Irr := withDensity_absolutelyContinuous _ _

theorem ae_mem_irr : ∀ᵐ x ∂mu, x ∈ Irr :=
  mu_absCont.ae_le (ae_restrict_mem measurableSet_Irr)

theorem absCont_mu : volume.restrict Irr ≪ mu := by
  refine withDensity_absolutelyContinuous' (measurable_rho.ennreal_ofReal.aemeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Irr] with x hx
  have := log_two_pos
  have := hx.1
  rw [Ne, ENNReal.ofReal_eq_zero, not_le, rho]
  positivity

/-! ### Invariance -/

theorem hasSum_branches {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + t) ^ 2 * rho (ev [k + 1] t)) (rho t) := by
  have hl := log_two_pos
  have term : ∀ k : ℕ, 1 / (((k + 1 : ℕ) : ℝ) + t) ^ 2 * rho (ev [k + 1] t) =
      1 / Real.log 2 * (1 / ((k : ℝ) + 1 + t) - 1 / (((k + 1 : ℕ) : ℝ) + 1 + t)) := by
    intro k
    have h1 : (0 : ℝ) < k + 1 + t := by positivity
    simp only [rho, ev_cons, ev_nil]
    push_cast
    field_simp
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have h1 : ∀ n : ℕ, ∑ k ∈ Finset.range n, 1 / (((k + 1 : ℕ) : ℝ) + t) ^ 2 * rho (ev [k + 1] t) =
        1 / Real.log 2 * (1 / (1 + t) - 1 / ((n : ℝ) + 1 + t)) := by
      intro n
      rw [Finset.sum_congr rfl fun k _ => term k, ← Finset.mul_sum,
        Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 1 + t))]
      simp
    simp only [h1]
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + t)) atTop (𝓝 0) := by
      simp only [one_div]
      refine tendsto_inv_atTop_zero.comp ?_
      exact tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h3 := (h2.const_sub (1 / (1 + t))).const_mul (1 / Real.log 2)
    convert h3 using 2
    rw [rho]; field_simp; ring
  · intro k
    have := ev_nonneg [k + 1] ht.le
    unfold rho; positivity

theorem preimage_gauss (A : Set ℝ) :
    gauss ⁻¹' A ∩ Irr = ⋃ k : ℕ, ev [k + 1] '' (A ∩ Irr) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨h, hx⟩
    refine ⟨cf x 0 - 1, gauss x, ⟨h, irr_gauss hx⟩, ?_⟩
    rw [Nat.sub_add_cancel (cf_pos hx 0)]
    have := ev_pre hx 1
    rwa [pre_succ] at this
  · rintro ⟨k, t, ⟨h, ht⟩, rfl⟩
    obtain ⟨h1, _, h3⟩ := ev_single_irr k.succ_pos ht
    exact ⟨by rw [mem_preimage, h3]; exact h, h1⟩

theorem pos_single (k : ℕ) : Pos [k + 1] := by
  intro a ha; rw [List.mem_singleton.1 ha]; omega

theorem mu_gauss {A : Set ℝ} (hA : MeasurableSet A) : mu (gauss ⁻¹' A) = mu A := by
  have hB := hA.inter measurableSet_Irr
  have hBI : A ∩ Irr ⊆ Irr := inter_subset_right
  rw [mu_apply (measurable_gauss hA), mu_apply hA, preimage_gauss, lintegral_iUnion]
  · simp only [lintegral_ev (pos_single _) hB hBI, den_single, den'_single]
    rw [← lintegral_tsum]
    · refine setLIntegral_congr_fun hB fun t ht => ?_
      have ht0 : 0 < t := ht.2.1
      have h := hasSum_branches ht0
      have hn : ∀ k : ℕ, 0 ≤ 1 / (((k + 1 : ℕ) : ℝ) + t) ^ 2 * rho (ev [k + 1] t) := by
        intro k
        have := ev_nonneg [k + 1] ht0.le
        have := log_two_pos
        unfold rho; positivity
      rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn h.summable]
      refine tsum_congr fun k => ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      simp
    · intro k
      have h1 : Measurable fun t : ℝ => ev [k + 1] t := by
        simp only [ev_cons, ev_nil]; fun_prop
      refine Measurable.aemeasurable (Measurable.mul (Measurable.ennreal_ofReal ?_)
        (Measurable.ennreal_ofReal (measurable_rho.comp h1)))
      fun_prop
  · exact fun k => measurableSet_ev (pos_single k) hB hBI
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    have h1 := (ev_single_irr i.succ_pos (hBI hs)).2.1
    have h2 := (ev_single_irr j.succ_pos (hBI ht)).2.1
    rw [h, h1] at h2
    exact hij (by omega)

theorem measurePreserving_gauss : MeasurePreserving gauss mu mu :=
  ⟨measurable_gauss, Measure.ext fun A hA => by rw [Measure.map_apply measurable_gauss hA, mu_gauss hA]⟩

/-! ### Mass of a cylinder -/

theorem mu_cyl {W : List ℕ} (hW : Pos W) : mu (cyl W) = ENNReal.ofReal (gm W) := by
  have hl := log_two_pos
  have hd : (0 : ℝ) < den W := by exact_mod_cast den_pos hW
  have e1 : cyl W ∩ Irr = cyl W := inter_eq_left.2 fun x hx => hx.1
  set f : ℝ → ℝ := fun t => 1 / (den W + den' W * t) ^ 2 * rho (ev W t) with hf
  set F : ℝ → ℝ := fun t => (Real.log (den W + num W + (den' W + num' W) * t) -
    Real.log (den W + den' W * t)) / Real.log 2 with hF
  set s : ℝ := (-1) ^ W.length with hs
  have hdet : (den W : ℝ) * num' W - den' W * num W = s := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (det_eq W)
    push_cast at this
    exact this
  have hs2 : s * s = 1 := by rw [hs, ← mul_pow]; norm_num
  have hfpos : ∀ t, 0 ≤ t → 0 ≤ f t := by
    intro t ht
    have := ev_nonneg W ht
    simp only [hf, rho]; positivity
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (s * f t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h0 := ht.1
    have p1 : (0 : ℝ) < den W + num W + (den' W + num' W) * t := by positivity
    have p2 : (0 : ℝ) < den W + den' W * t := by positivity
    have a1 : HasDerivAt (fun t : ℝ => (den W : ℝ) + num W + (den' W + num' W) * t)
        (den' W + num' W) t := by
      simpa using ((hasDerivAt_id t).const_mul (den' W + num' W : ℝ)).const_add (den W + num W : ℝ)
    have a2 : HasDerivAt (fun t : ℝ => (den W : ℝ) + den' W * t) (den' W) t := by
      simpa using ((hasDerivAt_id t).const_mul (den' W : ℝ)).const_add (den W : ℝ)
    convert ((a1.log p1.ne').sub (a2.log p2.ne')).div_const (Real.log 2) using 1
    have e : 1 + ev W t = (den W + num W + (den' W + num' W) * t) / (den W + den' W * t) := by
      rw [ev_eq hW h0]; field_simp; ring
    simp only [hf, rho]
    rw [e, ← hdet]
    field_simp
    ring
  have hcont : ContinuousOn f (Icc 0 1) := by
    have hc : ContinuousOn (fun t => (num W + num' W * t : ℝ) / (den W + den' W * t)) (Icc 0 1) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
      have := ht.1; positivity
    have hc2 : ContinuousOn (fun t : ℝ => 1 / (den W + den' W * t : ℝ) ^ 2 *
        (1 / (Real.log 2 * (1 + (num W + num' W * t) / (den W + den' W * t))))) (Icc 0 1) := by
      refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
        (ContinuousOn.div (by fun_prop) (continuousOn_const.mul (continuousOn_const.add hc))
          fun t ht => ?_)
      · have := ht.1; positivity
      · have := ht.1; positivity
    refine hc2.congr fun t ht => ?_
    simp only [hf, rho, ev_eq hW ht.1]
  have hint : IntervalIntegrable f volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hint.const_mul s)
  rw [intervalIntegral.integral_const_mul] at ftc
  have hFe : ∀ t, 0 ≤ t → F t = Real.log (1 + ev W t) / Real.log 2 := by
    intro t h0
    have p1 : (0 : ℝ) < den W + num W + (den' W + num' W) * t := by positivity
    have p2 : (0 : ℝ) < den W + den' W * t := by positivity
    simp only [hF]
    rw [← Real.log_div p1.ne' p2.ne', ev_eq hW h0]
    congr 2
    field_simp; ring
  have hval : ∫ t in (0 : ℝ)..1, f t = gm W := by
    have h1 : ∫ t in (0 : ℝ)..1, f t = s * (F 1 - F 0) := by rw [← ftc, ← mul_assoc, hs2, one_mul]
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..1, f t :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht => hfpos t ht.1
    rw [← abs_of_nonneg h2, h1, abs_mul, hFe 1 zero_le_one, hFe 0 le_rfl, ← sub_div, abs_div,
      abs_of_pos hl, gm]
    have : |s| = 1 := by rw [hs, abs_pow]; simp
    rw [this, one_mul]
  rw [mu_apply (measurableSet_cyl W), e1, cyl_eq hW,
    lintegral_ev hW measurableSet_Irr Subset.rfl, ← hval,
    intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
  · have e2 : volume.restrict Irr = volume.restrict (Ioc (0 : ℝ) 1) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      refine Measure.restrict_congr_set ?_
      have h : ∀ᵐ x : ℝ, Irrational x := (countable_range ((↑) : ℚ → ℝ)).ae_notMem _
      filter_upwards [h] with x hx
      exact propext ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hx⟩⟩
    rw [← e2]
    refine setLIntegral_congr_fun measurableSet_Irr fun t ht => ?_
    simp only [hf]
    have := ht.1
    rw [ENNReal.ofReal_mul (by positivity)]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hfpos t ht.1.le

instance : IsProbabilityMeasure mu := by
  constructor
  have h := mu_cyl pos_nil
  have h1 : gm [] = 1 := by
    have := log_two_pos
    simp only [gm, ev_nil]
    norm_num [abs_of_pos this, this.ne']
  rw [h1, ENNReal.ofReal_one] at h
  have h2 : cyl [] = Irr := by ext x; simp [cyl, pre]
  rw [h2] at h
  refine le_antisymm ?_ (h ▸ measure_mono (subset_univ _))
  rw [← h]
  exact measure_mono_ae (by filter_upwards [ae_mem_irr] with x hx _ using hx)

/-! ### Ergodicity -/

theorem volume_mul_eq_zero {s : Set ℝ} (hs : MeasurableSet s) (hinv : gauss ⁻¹' s = s) :
    volume (s ∩ Irr) * volume (Irr \ s) = 0 := by
  have hit : ∀ n x, gauss^[n] x ∈ s ↔ x ∈ s := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply, ih, ← mem_preimage, hinv]
  have hA := hs.inter measurableSet_Irr
  have hAI : s ∩ Irr ⊆ Irr := inter_subset_right
  have hBfin : volume (Irr \ s) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [volume_Irr]; exact ENNReal.one_ne_top) (measure_mono sdiff_subset)
  have hBm : MeasurableSet (Irr \ s) := measurableSet_Irr.diff hs
  have key : ∀ δ : ℝ≥0∞, δ ≠ 0 → ENNReal.ofReal (1 / 2) * (volume (s ∩ Irr) * volume (Irr \ s)) ≤ δ := by
    intro δ hδ
    obtain ⟨O, hO, hOo, hOv⟩ := (Irr \ s).exists_isOpen_lt_add hBfin hδ
    set P : List ℕ → Prop := fun W => cyl W ⊆ O
    have hc : (firsts P).Countable := to_countable _
    have h1 : volume (Irr \ s) ≤ ∑' W : firsts P, volume (cyl W) := by
      rw [← measure_biUnion hc (firsts_disjoint P) fun W _ => measurableSet_cyl W, iUnion_firsts]
      exact measure_mono fun x hx => ⟨hx.1, exists_cyl_subset hOo hx.1 (hO hx)⟩
    have h2 : ∀ W : firsts P, ENNReal.ofReal (1 / 2) * (volume (s ∩ Irr) * volume (cyl W)) ≤
        volume (ev W '' (s ∩ Irr)) := by
      intro W
      refine le_trans ?_ (half_le_volume_ev W.2.1 hA hAI)
      calc ENNReal.ofReal (1 / 2) * (volume (s ∩ Irr) * volume (cyl W))
          = (ENNReal.ofReal (1 / 2) * volume (cyl W)) * volume (s ∩ Irr) := by ring
        _ ≤ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (clen W)) * volume (s ∩ Irr) := by
            gcongr; exact volume_cyl_le W.2.1
        _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
    have h3 : ∀ W : firsts P, ev W '' (s ∩ Irr) ⊆ cyl W := fun W => by
      rw [cyl_eq W.2.1]; exact image_mono hAI
    have h4 : ∑' W : firsts P, volume (ev W '' (s ∩ Irr)) ≤ volume (O \ (Irr \ s)) := by
      rw [← measure_biUnion hc
        (fun U hU V hV h => (firsts_disjoint P hU hV h).mono (h3 ⟨U, hU⟩) (h3 ⟨V, hV⟩))
        fun W hW => measurableSet_ev hW.1 hA hAI]
      refine measure_mono (iUnion₂_subset fun W hW => ?_)
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨hW.2.1 (h3 ⟨W, hW⟩ ⟨t, ht, rfl⟩), fun hc => hc.2 ?_⟩
      rw [← hit W.length, (ev_irr hW.1 ht.2).2.2]
      exact ht.1
    have h5 : volume (O \ (Irr \ s)) ≤ δ := by
      rw [measure_sdiff hO hBm.nullMeasurableSet hBfin]
      exact tsub_le_iff_left.2 hOv.le
    calc ENNReal.ofReal (1 / 2) * (volume (s ∩ Irr) * volume (Irr \ s))
        ≤ ENNReal.ofReal (1 / 2) * (volume (s ∩ Irr) * ∑' W : firsts P, volume (cyl W)) := by gcongr
      _ = ∑' W : firsts P, ENNReal.ofReal (1 / 2) * (volume (s ∩ Irr) * volume (cyl W)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := (ENNReal.tsum_le_tsum h2).trans (h4.trans h5)
  have h0 : ENNReal.ofReal (1 / 2) * (volume (s ∩ Irr) * volume (Irr \ s)) = 0 := by
    by_contra h
    have h2 := key _ (ENNReal.half_pos h).ne'
    have h3 : ENNReal.ofReal (1 / 2) * (volume (s ∩ Irr) * volume (Irr \ s)) ≠ ∞ := by
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ?_ hBfin)
      exact ne_top_of_le_ne_top (by rw [volume_Irr]; exact ENNReal.one_ne_top) (measure_mono hAI)
    exact absurd h2 (not_le.2 (ENNReal.half_lt_self h h3))
  rcases mul_eq_zero.1 h0 with h | h
  · norm_num at h
  · exact h

/-- The continued fraction map is ergodic for the Gauss measure. -/
theorem ergodic_gauss : Ergodic gauss mu := by
  refine Ergodic.of_preimage_eq measurePreserving_gauss fun s hs hinv => ?_
  rw [eventuallyEmptyOrUniv_iff]
  rcases mul_eq_zero.1 (volume_mul_eq_zero hs hinv) with h | h
  · right
    have h1 : ∀ᵐ x ∂(volume.restrict Irr), x ∉ s := by
      rw [ae_iff]
      simpa [Measure.restrict_apply hs] using h
    exact mu_absCont.ae_le h1
  · left
    have h1 : ∀ᵐ x ∂(volume.restrict Irr), x ∈ s := by
      rw [ae_iff]
      have h2 : volume.restrict Irr sᶜ = 0 := by
        rw [Measure.restrict_apply hs.compl]
        refine measure_mono_null ?_ h
        rintro x ⟨h1, h2⟩
        exact ⟨h2, h1⟩
      exact h2
    exact mu_absCont.ae_le h1

end QueffelecContinuedFractionNormal
