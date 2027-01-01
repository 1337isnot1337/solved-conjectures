import Conjectures.UniquenessThresholdSpanningTrees.Jump

/-!
# The probability `a` as a function of `p`

Lemma 6 (a), Lemma 6 (c) and Lemma 7 of the written proof.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
open WiredMinimalSpanningForestEnds (Labels law openGraph)
open MinimalSpanningForests (law_closed)

namespace UniquenessThresholdSpanningTrees

variable {R : ℕ} {p : ℝ}

/-- The function `a` is nonincreasing. -/
lemma aa_antitone (R : ℕ) : Antitone (aa R) := fun _ _ h ↦
  measure_mono fun _ hω ↦ sep_anti h hω

/-! ## Lemma 7 -/

/-- **Lemma 7.** If `a(p) = 0`, then there is exactly one infinite cluster. -/
theorem UIC_of_aa (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1)
    (hU : ∀ᵐ ω ∂law (Gr R), Un ω p) (h : aa R p = 0) : UIC R p := by
  refine UIC_of_law_Sig hM h0 h1 hU (measure_mono_null (fun ω hω ↦ ?_) h)
  have hω : sep univ ω p 1 (1 * wG) := hω
  change sep _ ω p (gL 1) (gL (1 * om 1))
  rw [map_mul, map_one]
  exact sep_mono (subset_univ _) hω

/-! ## Lemma 6 (a) -/

lemma side_mem_br {j : ZMod nn} (hj : j ≠ 0) : gL (et gn * om j) ∈ br 1 := by
  rw [gL_mem_br, inv_one, one_mul]
  refine ⟨by rw [qq_mul_om, qq_et]; exact gn_ne_one, fun v h ↦ hj ?_⟩
  simpa using congrArg ix h

/-- If all sides of the polygon `η ⟨ω⟩` except `⟨η⟩` have an open bridge in this polygon, then the two
ends of these bridges are joined. -/
lemma reachable_polygon {ω : Om R} (h : ∀ j : ZMod nn, j ≠ 0 →
    (ω (bE R (gL (et gn * om j))) : ℝ) ≤ p) :
    (hb (br 1) ω p).Reachable (gL (et gn * om 1)) (gL (et gn)) := by
  have key : ∀ n : ℕ, n < nn → (hb (br 1) ω p).Reachable (gL (et gn * om 1))
      (gL (et gn * om ((n + 1 : ℕ) : ZMod nn))) := by
    intro n
    induction n with
    | zero => intro _; rw [zero_add, Nat.cast_one]
    | succ n ih =>
      intro hn
      have hne : ((n + 1 : ℕ) : ZMod nn) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h ↦ absurd (Nat.le_of_dvd (Nat.succ_pos n) h) (by omega)
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      have e : gL (et gn * om ((n + 1 + 1 : ℕ) : ZMod nn)) =
          gL (et gn * om ((n + 1 : ℕ) : ZMod nn)) * wG := by
        rw [wG, ← map_mul, mul_assoc, ← om_add, Nat.cast_add (n + 1) 1, Nat.cast_one]
      rw [e]
      exact ⟨⟨w_adj R _, h _ hne⟩, Or.inr (Or.inl ⟨rfl, side_mem_br hne⟩)⟩
  have h1 := key (nn - 1) (by decide)
  rwa [show ((nn - 1 + 1 : ℕ) : ZMod nn) = 0 by decide, om_zero, mul_one] at h1

lemma aa_le (hM : Big R) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) :
    aa R p ≤ ENNReal.ofReal (2 * epsR R + 99 * (1 - p)) := by
  classical
  have e0 := epsR_nonneg R
  have hsub : Is R p 1 ⊆ ({ω | ¬ good ω p (gL (et gn))} ∪ {ω | ¬ good ω p (gL (et gn * om 1))}) ∪
      ⋃ j ∈ (Finset.univ.filter fun j : ZMod nn ↦ j ≠ 0),
        {ω | p < (ω (bE R (gL (et gn * om j))) : ℝ)} := by
    intro ω (hω : sep (br 1) ω p (gL 1) (gL (1 * om 1)))
    by_contra hcon
    simp only [mem_union, not_or, mem_iUnion, not_exists, mem_ofPred, not_not, not_lt] at hcon
    obtain ⟨⟨g1, g2⟩, h3⟩ := hcon
    refine hω _ _ ?_ ?_ g1 g2 (reachable_polygon fun j hj ↦
      h3 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).symm
    · exact fc_gL.2 (by have := ve_mul_et 1 gn; rwa [one_mul] at this)
    · exact fc_gL.2 (by have := ve_mul_et_om 1 gn; rwa [one_mul] at this)
  have hc : (Finset.univ.filter fun j : ZMod nn ↦ j ≠ 0).card = 99 := by decide
  have hone : ∀ j ∈ (Finset.univ.filter fun j : ZMod nn ↦ j ≠ 0),
      law (Gr R) {ω | p < (ω (bE R (gL (et gn * om j))) : ℝ)} ≤ ENNReal.ofReal (1 - p) := by
    intro j _
    have := law_closed (G := Gr R) (by linarith : 0 ≤ p) h1 {bE R (gL (et gn * om j))}
    simpa using this.le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add (law_bad_one hM h0 h1 _)
    (law_bad_one hM h0 h1 _))) ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ hone))).trans (le_of_eq ?_)
  rw [hc, eps, nsmul_eq_mul, ENNReal.ofReal_add (by positivity) (by nlinarith),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 99), two_mul, ENNReal.ofReal_add e0 e0]
  norm_num

/-- **Lemma 6 (a).** -/
theorem aa_eq_zero (hM : Big R) (h0 : 1 - 1 / (8 * (nn : ℝ) ^ 3) ≤ p) (h1 : p ≤ 1)
    (hU : ∀ᵐ ω ∂law (Gr R), Un ω p) : aa R p = 0 := by
  rw [nn] at h0
  have h2 : 1 / 2 ≤ p := by norm_num at h0 ⊢; linarith
  refine (aa_jump hM h2 h1 hU).resolve_right fun h ↦ ?_
  have h3 := h.trans (aa_le hM h2 h1)
  have h4 := hM.epsR_le
  have h5 := epsR_nonneg R
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith), nn] at h3
  norm_num at h0 h3 h4
  linarith

/-! ## Lemma 6 (c) -/

/-- Almost surely no label is equal to `p`. -/
lemma ae_label_ne (p : ℝ) : ∀ᵐ ω ∂law (Gr R), ∀ e, (ω e : ℝ) ≠ p := by
  refine ae_all_iff.2 fun e ↦ ?_
  have h1 : MeasurePreserving (fun ω : Om R ↦ ω e) (law (Gr R)) volume :=
    measurePreserving_eval_infinitePi (fun _ : (Gr R).edgeSet ↦ (volume : Measure unitInterval)) e
  have hs : Set.Subsingleton {u : unitInterval | (u : ℝ) = p} := fun a ha b hb ↦
    Subtype.ext (Eq.trans ha (Eq.symm hb))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have h2 := h1.measure_preimage (hs.measurableSet).nullMeasurableSet
  exact h2.trans (hs.measure_zero _)

lemma exists_reachable_lt {S : Set G} {ω : Om R} {u : ℕ → ℝ} (hmono : Monotone u)
    (hlim : Tendsto u atTop (𝓝 p)) (hne : ∀ e, (ω e : ℝ) ≠ p) {x y : G}
    (h : (hb S ω p).Reachable x y) : ∃ k, (hb S ω (u k)).Reachable x y := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => exact ⟨0, .rfl⟩
  | @cons x z y hxz _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨⟨h', hle⟩, ha⟩ := hxz
    obtain ⟨m, hm⟩ := ((hlim.eventually_const_lt (lt_of_le_of_ne hle (hne _))).exists)
    refine ⟨max k m, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable
      (⟨⟨h', hm.le.trans (hmono (le_max_right _ _))⟩, ha⟩ : (hb S ω _).Adj x z))
      (hk.mono (hb_mono_p S ω (hmono (le_max_left _ _))))⟩

/-- **Lemma 6 (c).** The function `a` is left-continuous at every `p > 1/2`. -/
theorem aa_leftContinuous (hM : Big R) (h0 : 1 / 2 < p)
    (hU : ∀ᵐ ω ∂law (Gr R), Un ω p) : ContinuousWithinAt (aa R) (Iic p) p := by
  let u : ℕ → ℝ := fun k ↦ p - (p - 1 / 2) / (k + 1)
  have hmono : Monotone u := fun a b hab ↦ by
    have : (p - 1 / 2) / ((b : ℝ) + 1) ≤ (p - 1 / 2) / ((a : ℝ) + 1) := by
      gcongr
    change p - _ ≤ p - _; linarith
  have hlim : Tendsto u atTop (𝓝 p) := by
    have h2 : Tendsto (fun k : ℕ ↦ (p - 1 / 2) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (p - 1 / 2)
    have := h2.const_sub p
    rw [sub_zero] at this
    refine this.congr fun k ↦ ?_
    change _ = p - _; rw [mul_one_div]
  have hlt : ∀ k, u k < p := fun k ↦ by
    have : 0 < (p - 1 / 2) / ((k : ℝ) + 1) := div_pos (by linarith) (by positivity)
    change p - _ < p; linarith
  have hge : ∀ k, 1 / 2 ≤ u k := fun k ↦ by
    have : (p - 1 / 2) / ((k : ℝ) + 1) ≤ (p - 1 / 2) / 1 := by
      gcongr
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    change _ ≤ p - _; linarith
  have h2 : Tendsto (fun k ↦ aa R (u k)) atTop (𝓝 (law (Gr R) (⋂ k, Is R (u k) 1))) :=
    tendsto_measure_iInter_atTop (fun k ↦ (measurableSet_Is _ _).nullMeasurableSet)
      (fun a b hab ω hω ↦ sep_anti (hmono hab) hω) ⟨0, measure_ne_top _ _⟩
  have h3 : law (Gr R) (⋂ k, Is R (u k) 1) ≤ aa R p := by
    refine measure_mono_ae ?_
    filter_upwards [hU, ae_Ex hM le_rfl (by norm_num), ae_label_ne p] with ω hU hE hne hω
    by_contra hcon
    have hcon : ¬ sep (br 1) ω p (gL 1) (gL (1 * om 1)) := hcon
    obtain ⟨x, hx, gx⟩ := hE (gL 1)
    obtain ⟨y, hy, gy⟩ := hE (gL (1 * om 1))
    obtain ⟨k, hk⟩ := exists_reachable_lt hmono hlim hne (reachable_of_not_sep hU hcon hx hy
      (good_mono h0.le gx) (good_mono h0.le gy))
    exact mem_iInter.1 hω k x y hx hy (good_mono (hge k) gx) (good_mono (hge k) gy) hk
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · exact eventually_mem_nhdsWithin.mono fun q hq ↦ hb.trans_le (aa_antitone R hq)
  · obtain ⟨k, hk⟩ := (h2.eventually_lt_const (h3.trans_lt hb)).exists
    exact mem_nhdsWithin_of_mem_nhds
      (Filter.mem_of_superset (Ioi_mem_nhds (hlt k)) fun q hq ↦
        (aa_antitone R (le_of_lt hq)).trans_lt hk)

end UniquenessThresholdSpanningTrees
