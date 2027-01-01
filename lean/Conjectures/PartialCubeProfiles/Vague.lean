import Conjectures.PartialCubeProfiles.Ident
import Conjectures.PartialCubeProfiles.BoxLaw
import Conjectures.PartialCubeProfiles.Growth

/-! # Limits of occupation and pattern statistics

Vague convergence of the occupation measures, together with the local law for cells, identifies the limits of
all pattern statistics. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- Vague convergence of occupation measures gives convergence on bounded sets with negligible boundary. -/
lemma occ_set {ι : Type*} {L : Filter ι} {r : ι → ℝ} {x : ι → Site d} {ω : ι → Steps d} {N : ι → ℕ}
    (hr : ∀ᶠ i in L, 0 < r i)
    {m : Measure (Eu d)} [IsLocallyFiniteMeasure m]
    (hv : ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => occT (r i) (x i) (ω i) (N i) g) L (𝓝 (∫ y, g y ∂m)))
    {S : Set (Eu d)} (hS : Bornology.IsBounded S) (hf : m (frontier S) = 0) :
    Tendsto (fun i => occT (r i) (x i) (ω i) (N i) (indicator S 1)) L (𝓝 (m.real S)) := by
  have hc : IsCompact (closure S) := hS.isCompact_closure
  have hcm : m (closure S) = m S := measure_closure_of_null_frontier hf
  have him : m (interior S) = m S := measure_interior_of_null_frontier hf
  have hfin : m S ≠ ∞ := by rw [← hcm]; exact hc.measure_lt_top.ne
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with h0 | h0
    · filter_upwards [hr] with i hi
      exact h0.trans_le (occT_nonneg hi _ _ _ fun y => indicator_nonneg (fun _ _ => zero_le_one) _)
    have h1 : ENNReal.ofReal a < m (interior S) := by
      rw [him]; exact (ENNReal.ofReal_lt_iff_lt_toReal h0 hfin).2 ha
    obtain ⟨K, hKS, hK, hKa⟩ := isOpen_interior.exists_lt_isCompact h1
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_continuous_one_zero_of_isCompact hK isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.2 hKS)
    have h2 : a < ∫ y, g y ∂m := by
      refine ((ENNReal.ofReal_lt_iff_lt_toReal h0 hK.measure_lt_top.ne).1 hKa).trans_le ?_
      calc _ = ∫ y, indicator K 1 y ∂m := by rw [integral_indicator_one hK.measurableSet]; rfl
        _ ≤ _ := by
          refine integral_mono ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
            (g.continuous.integrable_of_hasCompactSupport g3) fun y => ?_
          by_cases hy : y ∈ K
          · rw [indicator_of_mem hy, g1 hy]
          · rw [indicator_of_notMem hy]; exact (g4 y).1
    filter_upwards [hr, (hv g g.continuous g3).eventually_const_lt h2] with i hi h3
    refine h3.trans_le (occT_mono hi _ _ _ fun y => ?_)
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]; exact (g4 y).2
    · rw [indicator_of_notMem hy, g2 (fun h => hy (interior_subset h))]; rfl
  · have h1 : m (closure S) < ENNReal.ofReal a := by
      rw [hcm]; exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 ha
    obtain ⟨U, hSU, hU, hUa⟩ := (closure S).exists_isOpen_lt_of_lt _ h1
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_continuous_one_zero_of_isCompact hc hU.isClosed_compl
      (disjoint_compl_right_iff_subset.2 hSU)
    have h2 : ∫ y, g y ∂m < a := by
      refine lt_of_le_of_lt ?_ ((ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hUa)).1 hUa)
      calc _ ≤ ∫ y, indicator U 1 y ∂m := by
            refine integral_mono (g.continuous.integrable_of_hasCompactSupport g3)
              ((integrable_indicator_iff hU.measurableSet).2 (integrableOn_const (ne_top_of_lt hUa))) fun y => ?_
            by_cases hy : y ∈ U
            · rw [indicator_of_mem hy]; exact (g4 y).2
            · rw [indicator_of_notMem hy, g2 hy]; rfl
        _ = _ := by rw [integral_indicator_one hU.measurableSet]; rfl
    filter_upwards [hr, (hv g g.continuous g3).eventually_lt_const h2] with i hi h3
    refine lt_of_le_of_lt (occT_mono hi _ _ _ fun y => ?_) h3
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, g1 (subset_closure hy)]
    · rw [indicator_of_notMem hy]; exact (g4 y).1

/-- A cell of sites is a cell of points. -/
lemma cell_Box {r δ : ℝ} (hr : 0 < r) (z β : Site d) : r⁻¹ • emb z ∈ Box δ β ↔
    (∀ i, (β i : ℝ) * (δ * r) ≤ z i ∧ (z i : ℝ) < ((β i : ℝ) + 1) * (δ * r)) := by
  simp only [Box, mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  have e : (r⁻¹ • emb z) i = z i / r := by simp [emb]; ring
  rw [e, le_div_iff₀ hr, div_lt_iff₀ hr, mul_assoc, mul_assoc]

lemma mem_cell_Box {r δ : ℝ} (hr : 0 < r) (z β : Site d) : z ∈ cell (δ * r) β ↔ r⁻¹ • emb z ∈ Box δ β := by
  rw [cell_Box hr, cell, Fintype.mem_piFinset]
  exact forall_congr' fun i => by rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]

lemma vis_occ {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (x : Site d) (ω : Steps d) (N : ℕ) (β : Site d) :
    vis (δ * r) x ω N β / r ^ d = occT r x ω N (indicator (Box δ β) 1) := by
  unfold vis occT
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : r⁻¹ • emb (x + pos ω t) ∈ Box δ β
  · rw [indicator_of_mem h, ite_eq_left ((mem_cell (by positivity)).1 ((mem_cell_Box hr _ _).2 h))]; rfl
  · rw [indicator_of_notMem h, ite_eq_right fun h' => h ((mem_cell_Box hr _ _).1 ((mem_cell (by positivity)).2 h'))]

lemma cnt_lim {ι : Type*} {L : Filter ι} {r : ι → ℝ} (hr : Tendsto r L atTop) {δ : ℝ} (hδ : 0 < δ) (β : Site d) :
    Tendsto (fun i => cnt (δ * r i) β / r i ^ d) L (𝓝 (δ ^ d)) := by
  have h0 : Tendsto (fun i => 1 / r i) L (𝓝 0) := by
    simp only [one_div]; exact hr.inv_tendsto_atTop
  have h1 : Tendsto (fun i => (δ - 1 / r i) ^ d) L (𝓝 (δ ^ d)) := by simpa using (tendsto_const_nhds.sub h0).pow d
  have h2 : Tendsto (fun i => (δ + 1 / r i) ^ d) L (𝓝 (δ ^ d)) := by simpa using (tendsto_const_nhds.add h0).pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  all_goals
    filter_upwards [hr.eventually_gt_atTop 0, (hr.const_mul_atTop hδ).eventually_ge_atTop 1] with i hi hi1
  · rw [le_div_iff₀ (by positivity), ← mul_pow]
    refine le_trans (le_of_eq ?_) (cnt_ge hi1 β); congr 1; field_simp
  · rw [div_le_iff₀ (by positivity), ← mul_pow]
    refine (cnt_le hi1 β).trans (le_of_eq ?_); congr 1; field_simp

/-- The pattern statistic: the anchors weighted by one minus the product of the factors. -/
noncomputable def trT (w : Site d → ℝ) (r : ℝ) (x : Site d) (ω : Steps d) (N : ℕ) (φ : Eu d → ℝ) : ℝ :=
  (∑' z : Site d, φ (r⁻¹ • emb z) * (1 - prodW w x ω N z)) / r ^ d

lemma trT_cells {w : Site d → ℝ} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (x : Site d) (ω : Steps d) (N : ℕ) {φ : Eu d → ℝ}
    {B : Finset (Site d)} (hB : ∀ y, φ y ≠ 0 → bxE δ y ∈ B) :
    trT w r x ω N φ = (∑ β ∈ B, ∑ z ∈ cell (δ * r) β, φ (r⁻¹ • emb z) * (1 - prodW w x ω N z)) / r ^ d := by
  rw [trT, sum_cells (by positivity) B fun _ z => φ (r⁻¹ • emb z) * (1 - prodW w x ω N z), tsum_eq_sum]
  intro z hz
  rw [mem_reg (by positivity)] at hz
  by_contra h
  refine hz ?_
  have h1 := hB _ (left_ne_zero_of_mul h)
  have h2 := (mem_Box hδ).2 (rfl : bxE δ (r⁻¹ • emb z) = _)
  rw [← mem_cell_Box hr] at h2
  rwa [(mem_cell (by positivity)).1 h2]

lemma corner_mem {δ : ℝ} (hδ : 0 < δ) (β : Site d) : δ • emb β ∈ Box δ β := fun i => by
  have e : (δ • emb β) i = β i * δ := by simp [emb]; ring
  rw [e]; constructor <;> linarith

/-- **Identification of the pattern limits.** -/
theorem IsPat.ident [NeZero d] {w : Site d → ℝ} {K : Finset (Site d)} (hw : IsPat w K) {ι : Type*} {L : Filter ι}
    {r : ι → ℝ} {x : ι → Site d} {ω : ι → Steps d} {N : ι → ℕ} (hr : Tendsto r L atTop) {f : Eu d → ℝ}
    (hfm : Measurable f) (hf0 : ∀ y, 0 ≤ f y) (hf : ∀ R, IntegrableOn f (Metric.ball 0 R))
    (hv : ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => occT (r i) (x i) (ω i) (N i) g) L (𝓝 (∫ y, g y * f y)))
    (hdisc : ∀ H lam : ℝ, 0 < H → 0 < lam → ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ i in L,
      disc w K (δ * r i) (gridB d δ H) (x i) (ω i) (N i) ≤ lam * r i ^ d)
    {φ : Eu d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun i => trT w (r i) (x i) (ω i) (N i) φ) L
      (𝓝 (∫ y, φ y * (1 - Real.exp (-(capW w K * f y))))) := by
  set c := capW w K with hcdef
  have hc0 : 0 ≤ c := hw.capW_nonneg
  obtain ⟨M, hM0, hM⟩ := bdd_of_supp hφ hc
  obtain ⟨H₀, hH₀⟩ := hc.isCompact.isBounded.subset_ball 0
  set H := max H₀ 0 + 1 with hH
  have hH1 : 1 ≤ H := by rw [hH]; linarith [le_max_right H₀ 0]
  have hφ0 : ∀ y, φ y ≠ 0 → ‖y‖ ≤ max H₀ 0 := fun y hy =>
    (le_of_lt (by simpa using hH₀ (subset_tsupport _ hy))).trans (le_max_left _ _)
  set R := d * (H + 1) + 1 with hR
  set V := volume.real (Metric.ball (0 : Eu d) R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  -- the densities as measures
  set m : Measure (Eu d) := volume.withDensity fun y => ENNReal.ofReal (f y) with hm
  have hmb : ∀ R, m (Metric.ball 0 R) < ∞ := fun R => by
    rw [hm, withDensity_apply _ Metric.isOpen_ball.measurableSet, ← hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)]
    exact (hf R).2
  have : IsLocallyFiniteMeasure m := ⟨fun y => ⟨Metric.ball 0 (‖y‖ + 1), Metric.isOpen_ball.mem_nhds (by simp), hmb _⟩⟩
  have hmi : ∀ g : Eu d → ℝ, ∫ y, g y ∂m = ∫ y, g y * f y := fun g => by
    rw [hm, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y => by
      beta_reduce; rw [ENNReal.toReal_ofReal (hf0 y), smul_eq_mul, mul_comm])
  have hv2 : ∀ g : Eu d → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun i => occT (r i) (x i) (ω i) (N i) g) L (𝓝 (∫ y, g y ∂m)) := fun g h1 h2 => by
    rw [hmi]; exact hv g h1 h2
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set η := ε / (8 * (V + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηV : η * (V + 1) = ε / 8 := by rw [hη]; field_simp
  set lam := ε / (8 * (M + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamM : M * lam ≤ ε / 8 := by
    rw [hlam, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨δ₁, hδ₁, hu⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hφ) η hη0
  have hg := (gerr_lim hf (by linarith : 0 ≤ H)).eventually_lt_const (show 0 < ε / (8 * (M * c + 1)) by positivity)
  obtain ⟨δ, hδd1, ⟨⟨hgδ, hδpos⟩, hδle⟩⟩ := ((hdisc H lam (by linarith) hlam0).and_eventually
    ((hg.and self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show 0 < min 1 (δ₁ / (d + 1)) by positivity))))).exists
  have hδ : 0 < δ := hδpos
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hδ3 : d * δ < δ₁ := by
    have := hδle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hosc : ∀ (β : Site d) (y y' : Eu d), y ∈ Box δ β → y' ∈ Box δ β → |φ y - φ y'| ≤ η := fun β y y' h1 h2 => by
    have := hu (a := y) (b := y') (by
      rw [dist_eq_norm]; exact (norm_le_of_coord hδ.le (Box_diam h2 h1)).trans_lt hδ3)
    rw [Real.dist_eq] at this; exact this.le
  have hsub : gridU d δ H ⊆ Metric.ball 0 R := gridU_sub hδ hδ1 (by linarith)
  set B := gridB d δ H with hB
  have hBB : ∀ y, φ y ≠ 0 → bxE δ y ∈ B := fun y hy => bxE_mem_gridB hδ hδ1 (hφ0 y hy)
  let b : Site d → ℝ := fun β => φ (δ • emb β)
  have hδd : 0 < δ ^ d := by positivity
  -- the limits over the cells
  have l1 : ∀ β, Tendsto (fun i => vis (δ * r i) (x i) (ω i) (N i) β / r i ^ d) L (𝓝 (av δ f β * δ ^ d)) := fun β => by
    have hnull : m (frontier (Box δ β)) = 0 :=
      withDensity_absolutelyContinuous _ _ ((Box_convex δ β).addHaar_frontier volume)
    have hbd : Bornology.IsBounded (Box (d := d) δ β) := by
      refine (Metric.isBounded_ball (x := δ • emb β) (r := d * δ + 1)).subset fun y hy => ?_
      rw [mem_ball_iff_norm]
      exact (norm_le_of_coord hδ.le (Box_diam (corner_mem hδ β) hy)).trans_lt (by linarith)
    have h1 := occ_set (hr.eventually_gt_atTop 0) hv2 hbd hnull
    have e : m.real (Box δ β) = av δ f β * δ ^ d := by
      rw [av, div_mul_cancel₀ _ hδd.ne', Measure.real, hm, withDensity_apply _ (Box_meas δ β),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfm.aestronglyMeasurable]
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [hr.eventually_gt_atTop 0] with i hi
    exact (vis_occ hi hδ _ _ _ _).symm
  have l2 : Tendsto (fun i => ∑ β ∈ B, b β * (cnt (δ * r i) β / r i ^ d *
      (1 - Real.exp (-(c * (vis (δ * r i) (x i) (ω i) (N i) β / cnt (δ * r i) β)))))) L
      (𝓝 (∑ β ∈ B, b β * (δ ^ d * (1 - Real.exp (-(c * av δ f β)))))) := by
    refine tendsto_finsetSum _ fun β _ => (((cnt_lim hr hδ β).mul (tendsto_const_nhds.sub
      ((Real.continuous_exp.tendsto _).comp (Tendsto.neg (Tendsto.const_mul c ?_))))).const_mul _)
    have h1 := (l1 β).div (cnt_lim hr hδ β) hδd.ne'
    rw [mul_div_assoc, div_self hδd.ne', mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hr.eventually_gt_atTop 0] with i hi
    exact div_div_div_cancel_right₀ (by positivity) _ _
  have hvolU : ∑ β ∈ B, δ ^ d ≤ V := by
    have h1 := grid_sum (μ := volume) (δ := δ) (H := H) (f := fun _ => (1 : ℝ)) hδ
      (integrableOn_const ((measure_mono hsub).trans_lt measure_ball_lt_top).ne)
    simp only [setIntegral_const, smul_eq_mul, mul_one, Box_real hδ] at h1
    rw [h1]; exact measureReal_mono hsub measure_ball_lt_top.ne
  have l3 : ∀ᶠ i in L, ∑ β ∈ B, cnt (δ * r i) β / r i ^ d < V + 1 :=
    (tendsto_finsetSum B fun β _ => cnt_lim hr hδ β).eventually_lt_const (by linarith)
  -- the comparison with the integral
  have l4 : |(∑ β ∈ B, b β * (δ ^ d * (1 - Real.exp (-(c * av δ f β))))) -
      ∫ y, φ y * (1 - Real.exp (-(c * f y)))| ≤ ε / 4 := by
    have hExp : ∀ t, 0 ≤ t → 0 ≤ 1 - Real.exp (-(c * t)) ∧ 1 - Real.exp (-(c * t)) ≤ 1 := fun t ht =>
      ⟨by have := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc0 ht)); linarith, by linarith [Real.exp_pos (-(c * t))]⟩
    have hF : Continuous fun t : ℝ => 1 - Real.exp (-(c * t)) := by fun_prop
    have hi1 : IntegrableOn (fun y => φ y * (1 - Real.exp (-(c * f y)))) (gridU d δ H) :=
      ((hφ.integrable_of_hasCompactSupport hc).mul_bdd (c := 1) (hF.measurable.comp hfm).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Function.comp, Real.norm_eq_abs, abs_of_nonneg (hExp _ (hf0 y)).1]; exact (hExp _ (hf0 y)).2)).integrableOn
    have e : ∫ y, φ y * (1 - Real.exp (-(c * f y))) =
        ∑ β ∈ B, ∫ y in Box δ β, φ y * (1 - Real.exp (-(c * f y))) := by
      rw [grid_sum hδ hi1, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro y hy
      by_contra h
      exact hy (Box_sub (hBB y (left_ne_zero_of_mul h)) ((mem_Box hδ).2 rfl))
    rw [e, ← Finset.sum_sub_distrib]
    have key : ∀ β ∈ B, |b β * (δ ^ d * (1 - Real.exp (-(c * av δ f β)))) -
        ∫ y in Box δ β, φ y * (1 - Real.exp (-(c * f y)))| ≤ η * δ ^ d + M * c * ∫ y in Box δ β, |f y - av δ f β| := by
      intro β hβ
      have ic : ∀ c : ℝ, IntegrableOn (fun _ => c) (Box (d := d) δ β) := fun c => integrableOn_const (Box_fin hδ β)
      have hfi : IntegrableOn f (Box δ β) := (hf R).mono_set ((Box_sub hβ).trans hsub)
      have hav : 0 ≤ av δ f β := div_nonneg (integral_nonneg fun y => hf0 y) hδd.le
      have e1 : b β * (δ ^ d * (1 - Real.exp (-(c * av δ f β)))) =
          ∫ y in Box δ β, b β * (1 - Real.exp (-(c * av δ f β))) := by
        rw [setIntegral_const, Box_real hδ, smul_eq_mul]; ring
      rw [e1, ← integral_sub (ic _) (hi1.mono_set (Box_sub hβ)), ← integral_const_mul]
      have e2 : η * δ ^ d = ∫ y in Box (d := d) δ β, η := by rw [setIntegral_const, Box_real hδ, smul_eq_mul, mul_comm]
      have i2 : IntegrableOn (fun y => M * c * |f y - av δ f β|) (Box δ β) := (hfi.sub (ic _)).abs.const_mul _
      rw [e2, ← integral_add (ic _) i2, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((ic η).add i2) ((ae_restrict_iff' (Box_meas δ β)).2 (ae_of_all _ fun y hy => ?_))
      rw [Real.norm_eq_abs, show b β * (1 - Real.exp (-(c * av δ f β))) - φ y * (1 - Real.exp (-(c * f y))) =
        (b β - φ y) * (1 - Real.exp (-(c * av δ f β))) + φ y * (Real.exp (-(c * f y)) - Real.exp (-(c * av δ f β))) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (hExp _ hav).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hExp _ hav).2).trans (hosc β _ _ (corner_mem hδ β) hy)
      · rw [abs_mul, mul_assoc]
        refine mul_le_mul (hM y) ?_ (abs_nonneg _) hM0
        refine (abs_exp_neg_sub (mul_nonneg hc0 (hf0 y)) (mul_nonneg hc0 hav)).trans (le_of_eq ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : η * ∑ β ∈ B, δ ^ d ≤ ε / 8 := by rw [← hηV]; exact mul_le_mul_of_nonneg_left (by linarith) hη0.le
    have h2 : M * c * gerr δ H f ≤ ε / 8 := by
      have h3 : 0 ≤ M * c := mul_nonneg hM0 hc0
      refine (mul_le_mul_of_nonneg_left hgδ.le h3).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact (add_le_add h1 h2).trans (by linarith)
  have l5 := Metric.tendsto_nhds.1 l2 (ε / 8) (by positivity)
  filter_upwards [hr.eventually_gt_atTop 0, hδd1, l3, l5, (hr.const_mul_atTop hδ).eventually_ge_atTop 2]
    with i hi h1 h2 h3 h4
  have hrd : 0 < r i ^ d := by positivity
  set s := δ * r i with hs
  have hs0 : 0 < s := by positivity
  rw [Real.dist_eq] at h3 ⊢
  have h5 : |trT w (r i) (x i) (ω i) (N i) φ - ∑ β ∈ B, b β * (cnt s β / r i ^ d *
      (1 - Real.exp (-(c * (vis s (x i) (ω i) (N i) β / cnt s β)))))| ≤ η * (V + 1) + M * lam := by
    rw [trT_cells hi hδ _ _ _ hBB, Finset.sum_div, ← Finset.sum_sub_distrib]
    have key : ∀ β ∈ B, |(∑ z ∈ cell s β, φ ((r i)⁻¹ • emb z) * (1 - prodW w (x i) (ω i) (N i) z)) / r i ^ d -
        b β * (cnt s β / r i ^ d * (1 - Real.exp (-(c * (vis s (x i) (ω i) (N i) β / cnt s β)))))| ≤
        η * (cnt s β / r i ^ d) + M * (|∑ z ∈ cell s β, prodW w (x i) (ω i) (N i) z -
          cnt s β * Real.exp (-(c * (vis s (x i) (ω i) (N i) β / cnt s β)))| / r i ^ d) := by
      intro β _
      set E := Real.exp (-(c * (vis s (x i) (ω i) (N i) β / cnt s β)))
      set p := prodW w (x i) (ω i) (N i)
      have e : (∑ z ∈ cell s β, φ ((r i)⁻¹ • emb z) * (1 - p z)) / r i ^ d - b β * (cnt s β / r i ^ d * (1 - E)) =
          ((∑ z ∈ cell s β, (φ ((r i)⁻¹ • emb z) - b β) * (1 - p z)) - b β * (∑ z ∈ cell s β, p z - cnt s β * E)) /
            r i ^ d := by
        have e1 : ∑ z ∈ cell s β, (φ ((r i)⁻¹ • emb z) - b β) * (1 - p z) =
            (∑ z ∈ cell s β, φ ((r i)⁻¹ • emb z) * (1 - p z)) - b β * (cnt s β - ∑ z ∈ cell s β, p z) := by
          simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [cnt]
        rw [e1]; field_simp; ring
      rw [e, abs_div, abs_of_pos hrd, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_)) hrd.le
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => η) fun z hz => ?_).trans ?_)
        · have h6 := hw.prodW_nonneg (x i) (ω i) (N i) z
          have h7 := hw.prodW_le_one (x i) (ω i) (N i) z
          rw [abs_mul, abs_of_nonneg (by simp only [p]; linarith : 0 ≤ 1 - p z)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (by simp only [p]; linarith)).trans
            (hosc β _ _ ((mem_cell_Box hi _ _).1 hz) (corner_mem hδ β))
        · simp [cnt, mul_comm]
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left h2.le hη0.le) (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [← Finset.sum_div, div_le_iff₀ hrd]; exact h1
  rw [hηV] at h5
  have h6 := abs_le.1 h5; have h7 := abs_le.1 l4; have h8 := abs_lt.1 h3
  rw [abs_lt]; constructor <;> linarith

end PartialCubeProfiles
