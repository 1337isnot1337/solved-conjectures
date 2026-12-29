import Conjectures.HadamardGapLowerGrowth.Final
import Conjectures.HadamardGapLowerGrowth.Finite
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# The choice of the levels

If the lower limit is finite and positive on a set of positive measure, then density points of the
sets on which (9) holds give rescaled series with the properties `Resc`. Together with `no_resc`
and `ae_not_tendsto` this proves the theorem in logarithmic coordinates.
-/

open MeasureTheory Real Complex Filter Topology Finset

namespace HadamardGapLowerGrowth

variable {q : ℝ} {n : ℕ → ℝ} {a : ℕ → ℂ}

/-- The rescaling at one density point. In the written proof `G` is the set `G_m`. -/
lemma exists_resc (H : Core q n a) {ℓ p τ r₀ θ x : ℝ} (hℓ : 0 < ℓ) (hp : 3 ≤ p) {G : Set ℝ}
    (hG : MeasurableSet G) (hθ : θ ∈ G)
    (hlow : ∀ θ' ∈ G, ∀ x, 0 < x → x < τ → (1 - 2 / p) * ℓ ≤ Z a n x θ')
    (hden : ∀ r, 0 < r → r < r₀ → volume.real (Metric.closedBall θ r \ G) ≤ 2 * r / p ^ 2)
    (hx : 0 < x) (hxr : p * x < r₀) (hxτ : (p + 1) * x < τ) (hZ : Z a n x θ ≤ (1 + 2 / p) * ℓ) :
    ∃ b l ν B Y, Resc q ℓ p b l ν B Y := by
  have hp0 : 0 < p := by linarith
  have h2p : 0 ≤ (1 - 2 / p) * ℓ := by
    have : 2 / p ≤ 1 := by rw [div_le_one hp0]; linarith
    have : 0 ≤ 1 - 2 / p := by linarith
    positivity
  have hμ := H.mu_pos hx
  -- the scale `h`
  obtain ⟨y0, hy0, hy0x, hy0m⟩ : ∃ y, 0 < y ∧ y < x ∧ mu a n y = 2 * mu a n x := by
    obtain ⟨z, h1, h2⟩ := ((H.unb.eventually_ge_atTop (2 * mu a n x)).and
      (Ioo_mem_nhdsGT hx)).exists
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc' h2.2.le
      (H.continuousOn_mu.mono fun t ht => h2.1.trans_le ht.1) ⟨by linarith, h1⟩
    refine ⟨y, h2.1.trans_le hy.1, lt_of_le_of_ne hy.2 fun h => ?_, hyv⟩
    rw [h] at hyv; linarith
  obtain ⟨h, hh⟩ : ∃ h, h = x - y0 := ⟨_, rfl⟩
  have hh0 : 0 < h := by linarith
  have hhx : h < x := by linarith
  obtain ⟨ν, hν⟩ := H.exists_max hx
  let b : ℕ → ℂ := fun k => coef a n x k * ex (n k) θ / (mu a n x : ℂ)
  let l : ℕ → ℝ := fun k => n k * h
  have hc : ∀ k y, c b l k y = c a n k (x + h * y) / mu a n x := fun k y => by
    simp only [c, b, l]
    rw [norm_div, norm_mul, norm_ex, mul_one, norm_coef, c, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hμ, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
    congr 3; ring
  have hb : ∀ k, ‖b k‖ = c a n k x / mu a n x := fun k => by
    have := hc k 0
    simpa [c] using this
  have hF : ∀ y u, F b l y u = F a n (x + h * y) (θ + h * u) / mu a n x := fun y u => by
    rw [F, F, HadamardGapLowerGrowth.G, HadamardGapLowerGrowth.G, ← tsum_div_const]
    refine tsum_congr fun k => ?_
    simp only [coef, b, l, ex]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    simp only [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hpos : ∀ y, -(x / h) < y → 0 < x + h * y := fun y hy => by
    rw [neg_lt, lt_div_iff₀ hh0] at hy; linarith
  have hle : ∀ k, ‖b k‖ ≤ 2 * rexp (-l k) := fun k => by
    rw [hb, div_le_iff₀ hμ, c_shift a n k y0 x]
    calc _ ≤ mu a n y0 * rexp (n k * (y0 - x)) := by gcongr; exact H.c_le_mu hy0 k
      _ = _ := by
          have e : n k * (y0 - x) = -l k := by simp only [l]; rw [hh]; ring
          rw [hy0m, e]; ring
  refine ⟨b, l, ν, {u | θ + h * u ∉ G}, x / h, ⟨H.freq.smul hh0, (one_lt_div hh0).2 hhx, ?_, ?_,
    hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    simp only [hc]
    exact (H.summ _ (hpos y hy)).div_const _
  · intro k
    rw [hb, div_le_one hμ]; exact H.c_le_mu hx k
  · rw [hb, hν, div_self hμ.ne']
  · obtain ⟨k, hk⟩ := H.exists_max hy0
    refine ⟨k, ?_⟩
    rw [hb, c_shift a n k y0 x, hk, hy0m, mul_right_comm, mul_div_assoc, div_self hμ.ne', mul_one]
    congr 2; simp only [l]; rw [hh]; ring
  · obtain ⟨z, h1, h2⟩ := ((H.unb.eventually_gt_atTop (c a n ν 0)).and (Ioo_mem_nhdsGT hx)).exists
    obtain ⟨k, hk⟩ := H.exists_max h2.1
    have h3 : c a n ν z < c a n k z := by
      rw [hk]; exact (H.c_anti ν h2.1.le).trans_lt h1
    have e : x + h * ((z - x) / h) = z := by field_simp; ring
    refine ⟨(z - x) / h, ?_, ?_, k, ?_, ?_⟩
    · rw [← neg_div]; gcongr; linarith [h2.1]
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith [h2.2]) hh0.le
    · by_contra hkν
      have h4 : n k ≤ n ν := H.freq.strictMono.monotone (not_lt.1 hkν)
      have h5 : c a n k x ≤ c a n ν x := by rw [hν]; exact H.c_le_mu hx k
      rw [c_shift a n ν x z, c_shift a n k x z] at h3
      have h6 : 0 < x - z := by linarith [h2.2]
      refine absurd h3 (not_lt.2 ?_)
      have := c_nonneg a n ν x
      gcongr
    · rw [hc, hc, e]; gcongr
  · intro u y hu hy hyp k
    have hG' : θ + h * u ∈ G := not_not.1 hu
    have h1 := hpos y hy
    have h2 : x + h * y < τ := by
      refine lt_of_le_of_lt ?_ hxτ
      nlinarith
    have h3 := hlow _ hG' _ h1 h2
    rw [Z, le_div_iff₀ (H.mu_pos h1)] at h3
    rw [hF, hc, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ, ← mul_div_assoc]
    gcongr
    exact le_trans (by gcongr; exact H.c_le_mu h1 k) h3
  · have := hlow θ hθ x hx (lt_of_le_of_lt (by nlinarith) hxτ)
    rw [hF, mul_zero, add_zero, add_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hμ]
    exact this
  · rw [hF, mul_zero, add_zero, add_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hμ]
    exact hZ
  · exact (hG.preimage (by fun_prop : Measurable fun u : ℝ => θ + h * u)).compl
  · intro ρ hρ hρp
    have h1 := hden (h * ρ) (by positivity) (lt_of_le_of_lt (by nlinarith) hxr)
    have hfin : volume (Metric.closedBall θ (h * ρ) \ G) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
    have h2 : volume ((fun u => h * u) ⁻¹' ((fun t => θ + t) ⁻¹'
        (Metric.closedBall θ (h * ρ) \ G)))
        = ENNReal.ofReal h⁻¹ * volume (Metric.closedBall θ (h * ρ) \ G) := by
      rw [Real.volume_preimage_mul_left hh0.ne', measure_preimage_add,
        abs_of_pos (inv_pos.2 hh0)]
    have h3 : {u | θ + h * u ∉ G} ∩ Set.Ioc (-ρ) ρ ⊆ (fun u => h * u) ⁻¹' ((fun t => θ + t) ⁻¹'
        (Metric.closedBall θ (h * ρ) \ G)) := fun u hu => by
      refine ⟨?_, hu.1⟩
      rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh0]
      gcongr
      exact abs_le.2 ⟨hu.2.1.le, hu.2.2⟩
    have h4 := measureReal_mono (μ := volume) h3
      (by rw [h2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    refine h4.trans ?_
    rw [measureReal_def, h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.2 hh0).le,
      ← measureReal_def]
    calc _ ≤ h⁻¹ * (2 * (h * ρ) / p ^ 2) := by gcongr
      _ = _ := by field_simp

/-- A measurable set has a density point in every set that meets it in a set of positive outer
measure. -/
lemma exists_density {G A : Set ℝ} (hG : MeasurableSet G) (h : volume (A ∩ G) ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) : ∃ θ ∈ A ∩ G, ∃ r₀, 0 < r₀ ∧ ∀ r, 0 < r → r < r₀ →
      volume.real (Metric.closedBall θ r \ G) ≤ 2 * r * κ := by
  have hae := (ae_restrict_iff' hG).1
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) G 1)
  obtain ⟨θ, hθ, hd⟩ : ∃ θ ∈ A ∩ G, Tendsto (fun r => volume (G ∩ Metric.closedBall θ r)
      / volume (Metric.closedBall θ r)) (𝓝[>] 0) (𝓝 1) := by
    by_contra hc
    push Not at hc
    refine h (measure_mono_null (fun θ hθ => ?_) (ae_iff.1 hae))
    intro h1
    refine hc θ hθ (h1 hθ.2 (fun _ => θ) id tendsto_id ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [one_mul]; exact Metric.mem_closedBall_self (le_of_lt hr)
  have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hd
  have h2 := h1.eventually_const_lt (show 1 - κ < (1 : ENNReal).toReal by simpa using hκ)
  obtain ⟨r₀, hr₀, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨θ, hθ, r₀, hr₀, fun r hr hr' => ?_⟩
  have h4 : 1 - κ < _ := h3 ⟨hr, hr'⟩
  simp only [Function.comp, ENNReal.toReal_div, ← measureReal_def] at h4
  have h5 : volume.real (Metric.closedBall θ r) = 2 * r := by
    rw [measureReal_def, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  have h6 := measureReal_inter_add_sdiff (μ := volume) (s := Metric.closedBall θ r) hG
    measure_closedBall_lt_top.ne
  rw [h5, lt_div_iff₀ (by positivity), Set.inter_comm] at h4
  rw [h5] at h6
  linarith

/-- The theorem in logarithmic coordinates: for almost every `θ` the ratio takes arbitrarily small
values at arbitrarily small levels. -/
theorem ae_frequently_small (hq : 1 < q) (H : Core q n a) :
    ∀ᵐ θ : ℝ, ∀ ε > 0, ∃ᶠ x in 𝓝[>] 0, Z a n x θ < ε := by
  rw [ae_iff]
  by_contra hne
  let ell : ℝ → ℝ := fun θ => liminf (fun x => Z a n x θ) (𝓝[>] 0)
  set S : Set ℝ := {θ | ¬ ∀ ε > 0, ∃ᶠ x in 𝓝[>] 0, Z a n x θ < ε}
    ∩ {θ | ¬ Tendsto (fun x => Z a n x θ) (𝓝[>] 0) atTop} with hS
  have hS0 : volume S ≠ 0 := by
    intro h
    refine hne ?_
    have h1 := ae_iff.1 (ae_not_tendsto hq H)
    refine measure_mono_null (fun θ hθ => ?_) (measure_union_null h h1)
    by_cases h2 : ¬ Tendsto (fun x => Z a n x θ) (𝓝[>] 0) atTop
    · exact Or.inl ⟨hθ, h2⟩
    · exact Or.inr h2
  have hbdd : ∀ θ, (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) fun x => Z a n x θ := fun θ =>
    ⟨0, by
      rw [eventually_map]
      filter_upwards [self_mem_nhdsWithin] with x hx using Z_nonneg H hx θ⟩
  have hcob : ∀ θ ∈ S, (𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≥ ·) fun x => Z a n x θ := by
    intro θ hθ
    have h1 := hθ.2
    simp only [Set.mem_ofPred_eq, tendsto_atTop, not_forall] at h1
    obtain ⟨M, hM⟩ := h1
    exact IsCoboundedUnder.of_frequently_le (a := M)
      ((not_eventually.1 hM).mono fun x hx => (not_le.1 hx).le)
  have hell : ∀ θ ∈ S, 0 < ell θ := by
    intro θ hθ
    have h1 := hθ.1
    simp only [Set.mem_ofPred_eq, not_forall] at h1
    obtain ⟨ε, hε, h2⟩ := h1
    refine lt_of_lt_of_le hε (le_liminf_of_le (hcob θ hθ) ?_)
    exact (not_frequently.1 h2).mono fun x hx => not_lt.1 hx
  -- the value `ℓ`
  obtain ⟨ℓ, hℓ, hU⟩ : ∃ ℓ, 0 < ℓ ∧ ∀ U ∈ 𝓝 ℓ, volume (S ∩ ell ⁻¹' U) ≠ 0 := by
    by_contra hc
    push Not at hc
    choose! U hU1 hU2 using hc
    obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := Set.Ioi (0 : ℝ))
      (f := U) fun x hx => mem_nhdsWithin_of_mem_nhds (hU1 x hx)
    refine hS0 (measure_mono_null (fun θ hθ => ?_)
      ((measure_biUnion_null_iff htc).2 fun x hx => hU2 x (hts hx)))
    obtain ⟨x, hx, hx2⟩ := Set.mem_iUnion₂.1 (hcov (hell θ hθ))
    exact Set.mem_iUnion₂.2 ⟨x, hx, hθ, hx2⟩
  -- the rescaled series
  have hex : ∀ m, ∃ b l ν B Y, Resc q ℓ (pm m) b l ν B Y := by
    intro m
    have hp := three_le_pm m
    have hp0 : 0 < pm m := by linarith
    have hη : 0 < ℓ / pm m := by positivity
    have e : ∀ s : ℝ, (1 + s / pm m) * ℓ = ℓ + s * (ℓ / pm m) := fun s => by ring
    have e1 : (1 - 2 / pm m) * ℓ = ℓ - 2 * (ℓ / pm m) := by ring
    set A := S ∩ ell ⁻¹' Metric.ball ℓ (ℓ / pm m) with hA
    have hA0 : volume A ≠ 0 := hU _ (Metric.ball_mem_nhds _ hη)
    let G : ℕ → Set ℝ := fun j =>
      ⋂ x ∈ Set.Ioo (0 : ℝ) (1 / (j + 1)), {θ | (1 - 2 / pm m) * ℓ ≤ Z a n x θ}
    have hGc : ∀ j, IsClosed (G j) := fun j =>
      isClosed_biInter fun x hx => isClosed_le continuous_const (H.continuous_Z hx.1)
    have hcover : A ⊆ ⋃ j, A ∩ G j := by
      intro θ hθ
      have h1 : |ell θ - ℓ| < ℓ / pm m := hθ.2
      have h2 : (1 - 2 / pm m) * ℓ < ell θ := by rw [e1]; linarith [(abs_lt.1 h1).1]
      have h3 := eventually_lt_of_lt_liminf h2 (hbdd θ)
      obtain ⟨δ, hδ, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
      exact Set.mem_iUnion.2 ⟨j, hθ, Set.mem_iInter₂.2 fun x hx => by
        have h5 : (1 - 2 / pm m) * ℓ < Z a n x θ := h4 ⟨hx.1, hx.2.trans hj⟩
        exact h5.le⟩
    obtain ⟨j, hj⟩ : ∃ j, volume (A ∩ G j) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hA0 (measure_mono_null hcover (measure_iUnion_null hc))
    obtain ⟨θ, hθ, r₀, hr₀, hden⟩ := exists_density (hGc j).measurableSet hj
      (show 0 < 1 / pm m ^ 2 by positivity)
    have h1 : |ell θ - ℓ| < ℓ / pm m := hθ.1.2
    have h2 : ell θ < (1 + 2 / pm m) * ℓ := by rw [e]; linarith [(abs_lt.1 h1).2]
    have h3 := frequently_lt_of_liminf_lt (hcob θ hθ.1.1) h2
    have hτ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨x, hx1, hx2, hx3⟩ := (h3.and_eventually (Ioo_mem_nhdsGT
      (show 0 < min (r₀ / pm m) (1 / ((j : ℝ) + 1) / (pm m + 1)) by positivity))).exists
    have h4 := hx3.trans_le (min_le_left _ _)
    have h5 := hx3.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h4 h5
    exact exists_resc H hℓ hp (hGc j).measurableSet hθ.2
      (fun θ' hθ' x hx hx' => Set.mem_iInter₂.1 hθ' x ⟨hx, hx'⟩)
      (fun r hr hr' => (hden r hr hr').trans_eq (by ring)) hx2 (by linarith) (by linarith) hx1.le
  choose b l ν B Y hR using hex
  exact no_resc hℓ hR

end HadamardGapLowerGrowth
