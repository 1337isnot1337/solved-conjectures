import Conjectures.BugeaudCantorSelfNormal.Chernoff
import Conjectures.BugeaudCantorSelfNormal.Reduce

/-!
# Counting words with a frequency bias

The number of admissible words of length `m` in which a fixed word has a frequency differing from
its Rényi–Parry probability by at least `δ` is at most `b ^ ((1 - η) m)` for large `m`.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

variable {b : ℝ}

/-- The Rényi–Parry probability of a cylinder. -/
noncomputable def freq (b : ℝ) (w : List ℕ) : ℝ := (parry b).real (cyl b w)

lemma indicator_cyl_mem (b : ℝ) (w : List ℕ) (x : ℝ) :
    (cyl b w).indicator (1 : ℝ → ℝ) x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : x ∈ cyl b w <;> simp [h]

lemma freq_mem (hb : 1 < b) (w : List ℕ) : freq b w ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_parry hb
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

lemma measurable_indicator_cyl (hb : 1 < b) (w : List ℕ) :
    Measurable ((cyl b w).indicator (1 : ℝ → ℝ)) :=
  measurable_one.indicator (measurableSet_cyl hb w)

lemma birkhoffSum_affine (T : ℝ → ℝ) (g : ℝ → ℝ) (σ p d : ℝ) (n : ℕ) (x : ℝ) :
    birkhoffSum T (fun y => σ * (g y - p) - d) n x = σ * (birkhoffSum T g n x - n * p) - n * d := by
  simp only [birkhoffSum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

/-- One-sided exponential bound. -/
lemma leb_bias_side (hb : 1 < b) {w : List ℕ} (hw : w ≠ []) {δ : ℝ} (hδ : 0 < δ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      uI {y | δ * n ≤ σ * (birkhoffSum (greedy b) ((cyl b w).indicator (1 : ℝ → ℝ)) n y
        - n * freq b w)} ≤ ENNReal.ofReal (C * Real.exp (-θ * n)) := by
  have hP := isProbabilityMeasure_parry hb
  set g := (cyl b w).indicator (1 : ℝ → ℝ) with hg
  have hgm : Measurable g := measurable_indicator_cyl hb w
  have hg01 := indicator_cyl_mem b w
  have hp := freq_mem hb w
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set h : ℝ → ℝ := fun y => σ * (g y - freq b w) - δ / 2 with hh
  have hhm : Measurable h := ((hgm.sub_const _).const_mul _).sub_const _
  have hH : ∀ x, |h x| ≤ 1 + δ / 2 := by
    intro x
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_pos (by linarith)).le)
    rw [abs_mul, hσ1, one_mul, abs_le]
    have := hg01 x
    exact ⟨by linarith [this.1, hp.2], by linarith [this.2, hp.1]⟩
  have hint : ∫ x, h x ∂(parry b) < 0 := by
    have hgi : Integrable g (parry b) := Integrable.of_bound hgm.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg01 x).1]; exact (hg01 x).2)
    have h1 : ∫ x, g x ∂(parry b) = freq b w := integral_indicator_one (measurableSet_cyl hb w)
    have h2 : Integrable (fun y => σ * (g y - freq b w)) (parry b) :=
      (hgi.sub (integrable_const _)).const_mul _
    simp only [hh]
    rw [integral_sub h2 (integrable_const _),
      integral_const_mul, integral_sub hgi (integrable_const _), h1]
    simp; linarith
  have hK : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, digs b n x = digs b n y →
      birkhoffSum (greedy b) h n x ≤ birkhoffSum (greedy b) h n y + w.length := by
    intro n x hx y hy hxy
    simp only [hh, birkhoffSum_affine]
    have h1 := occ_le_birkhoffSum (b := b) hw n hx
    have h2 := birkhoffSum_le_occ (b := b) hw n hx
    have h3 := occ_le_birkhoffSum (b := b) hw n hy
    have h4 := birkhoffSum_le_occ (b := b) hw n hy
    rw [hxy] at h1 h2
    rcases hσ with rfl | rfl <;> simp only [hg] <;> linarith
  obtain ⟨θ, hθ, C, hC, hch⟩ := chernoff hb hhm hH hK hint
  refine ⟨θ * (δ / 2), by positivity, C, hC, fun n => ?_⟩
  have hm1 : Measurable fun x => ENNReal.ofReal (Real.exp (θ * birkhoffSum (greedy b) h n x)) :=
    (((measurable_birkhoffSum_greedy b hhm n).const_mul θ).exp).ennreal_ofReal
  have h1 := mul_meas_ge_le_lintegral (μ := uI) hm1
    (ENNReal.ofReal (Real.exp (θ * (δ / 2) * n)))
  have h2 : {y | δ * n ≤ σ * (birkhoffSum (greedy b) g n y - n * freq b w)}
      ⊆ {x | ENNReal.ofReal (Real.exp (θ * (δ / 2) * n))
        ≤ ENNReal.ofReal (Real.exp (θ * birkhoffSum (greedy b) h n x))} := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [mem_ofPred_eq] at hy
    simp only [hh, birkhoffSum_affine]
    rw [mul_assoc]
    gcongr
    linarith
  have h3 := (mul_le_mul_right (measure_mono (μ := uI) h2) _).trans (h1.trans (hch n))
  have h4 : ENNReal.ofReal (Real.exp (-(θ * (δ / 2)) * n))
      * ENNReal.ofReal (Real.exp (θ * (δ / 2) * n)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]; simp
  calc _ = ENNReal.ofReal (Real.exp (-(θ * (δ / 2)) * n))
        * (ENNReal.ofReal (Real.exp (θ * (δ / 2) * n)) *
          uI {y | δ * n ≤ σ * (birkhoffSum (greedy b) g n y - n * freq b w)}) := by
        rw [← mul_assoc, h4, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(θ * (δ / 2)) * n)) * ENNReal.ofReal C := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- **An exponential estimate for Lebesgue measure.** -/
theorem leb_bias (hb : 1 < b) {w : List ℕ} (hw : w ≠ []) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      uI {y | δ * n ≤ |birkhoffSum (greedy b) ((cyl b w).indicator (1 : ℝ → ℝ)) n y
        - n * freq b w|} ≤ ENNReal.ofReal (C * Real.exp (-θ * n)) := by
  obtain ⟨θ, hθ, C, hC, h⟩ := leb_bias_side hb hw hδ (Or.inl rfl)
  obtain ⟨θ', hθ', C', hC', h'⟩ := leb_bias_side hb hw hδ (Or.inr rfl)
  refine ⟨min θ θ', lt_min hθ hθ', C + C', by positivity, fun n => ?_⟩
  refine (measure_mono (t := {y | δ * n ≤ 1 * (birkhoffSum (greedy b)
    ((cyl b w).indicator (1 : ℝ → ℝ)) n y - n * freq b w)} ∪ {y | δ * n ≤ -1 * (birkhoffSum
    (greedy b) ((cyl b w).indicator (1 : ℝ → ℝ)) n y - n * freq b w)}) fun y hy => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (h n) (h' n)).trans ?_))
  · simp only [mem_ofPred_eq, mem_union, one_mul, neg_mul] at hy ⊢
    exact le_abs.1 hy
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_) <;> gcongr
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- The full words of length `m` with bias at least `δ`. -/
noncomputable def biased (b : ℝ) (w : List ℕ) (δ : ℝ) (m : ℕ) : Finset ℝ :=
  (full b m).filter fun v => δ * m ≤ |(occ w (digs b m v) : ℝ) - m * freq b w|

lemma sum_full_le (hb : 1 < b) {m : ℕ} {V : Finset ℝ} (hV : V ⊆ full b m) {A : Set ℝ}
    (hA : ∀ v ∈ V, ∀ z ∈ Ico (0 : ℝ) 1, br b m v z ∈ A) :
    ENNReal.ofReal (V.card * (b⁻¹) ^ m) ≤ uI A := by
  have hb0 : 0 < b := by linarith
  have hin : 0 < (b⁻¹) ^ m := by positivity
  have hsep : (V : Set ℝ).PairwiseDisjoint fun v => Ico v (v + (b⁻¹) ^ m) := by
    intro v hv v' hv' hne
    have h1 := (mem_full_iff hb).1 (hV hv)
    have h2 := (mem_full_iff hb).1 (hV hv')
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [full_separated hb h1 h2 h, hx.2, hx'.1]
    · linarith [full_separated hb h2 h1 h, hx'.2, hx.1]
  have h1 : (⋃ v ∈ V, Ico v (v + (b⁻¹) ^ m)) ⊆ A ∩ Ico 0 1 := by
    refine Set.iUnion₂_subset fun v hv x hx => ?_
    have hz : (x - v) / (b⁻¹) ^ m ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hx.1]) hin.le, by rw [div_lt_one hin]; linarith [hx.2]⟩
    have hxe : br b m v ((x - v) / (b⁻¹) ^ m) = x := by unfold br; field_simp; ring
    have h2 := hA v hv _ hz
    have h3 := br_mem hb ((mem_full_iff hb).1 (hV hv)) hz
    rw [hxe] at h2 h3
    exact ⟨h2, h3⟩
  calc _ = volume (⋃ v ∈ V, Ico v (v + (b⁻¹) ^ m)) := by
        rw [measure_biUnion_finset hsep fun v _ => measurableSet_Ico]
        simp only [Real.volume_Ico, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ volume (A ∩ Ico 0 1) := measure_mono h1
    _ ≤ uI A := Measure.le_restrict_apply _ _

/-- **Counting lemma for full words.** -/
theorem card_biased_le (hb : 1 < b) {w : List ℕ} (hw : w ≠ []) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ᶠ m : ℕ in atTop,
      ((biased b w δ m).card : ℝ) ≤ b ^ ((1 - η) * m) := by
  have hb0 : 0 < b := by linarith
  have hl := Real.log_pos hb
  obtain ⟨θ, hθ, C, hC, h⟩ := leb_bias hb hw (half_pos hδ)
  set η := min (θ / (2 * Real.log b)) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  refine ⟨η, hη0, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have h1 : Tendsto (fun m : ℕ => C * Real.exp (-(θ / 2) * m)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => Real.exp (-(θ / 2) * m)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith))
    simpa using h2.const_mul C
  obtain ⟨m0, hm0⟩ := exists_nat_ge (2 * w.length / δ)
  filter_upwards [h1.eventually (gt_mem_nhds one_pos), eventually_ge_atTop m0] with m hm1 hm2
  have hm3 : (w.length : ℝ) ≤ δ / 2 * m := by
    have : 2 * w.length / δ ≤ m := hm0.trans (by exact_mod_cast hm2)
    rw [div_le_iff₀ hδ] at this; linarith
  have h3 := (sum_full_le hb (V := biased b w δ m) (Finset.filter_subset _ _) (A := {y | δ / 2 * m ≤
    |birkhoffSum (greedy b) ((cyl b w).indicator (1 : ℝ → ℝ)) m y - m * freq b w|})
    fun v hv z hz => ?_).trans (h m)
  · rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have hbm : 0 < b ^ m := by positivity
    have h4 : ((biased b w δ m).card : ℝ) ≤ C * Real.exp (-θ * m) * b ^ m := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hbm] at h3
      exact h3
    refine h4.trans ?_
    have h5 : b ^ ((1 - η) * m) = Real.exp (-(η * Real.log b * m)) * b ^ m := by
      rw [Real.rpow_def_of_pos hb0, ← Real.rpow_natCast, Real.rpow_def_of_pos hb0, ← Real.exp_add]
      congr 1; ring
    rw [h5]
    gcongr
    have h6 : η * Real.log b ≤ θ / 2 := by
      calc _ ≤ θ / (2 * Real.log b) * Real.log b := by gcongr; exact min_le_left _ _
        _ = _ := by field_simp
    calc _ = (C * Real.exp (-(θ / 2) * m)) * Real.exp (-(θ / 2) * m) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 * Real.exp (-(θ / 2) * m) := by gcongr
      _ ≤ _ := by
          rw [one_mul, Real.exp_le_exp]
          have : η * Real.log b * m ≤ θ / 2 * m := by gcongr
          linarith
  · obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
    have hf := (mem_full_iff hb).1 hv1
    have hx := br_mem hb hf hz
    have h4 := occ_le_birkhoffSum (b := b) hw m hx
    have h5 := birkhoffSum_le_occ (b := b) hw m hx
    rw [digs_br hb hf hz] at h4 h5
    simp only [mem_ofPred_eq]
    set X := birkhoffSum (greedy b) ((cyl b w).indicator (1 : ℝ → ℝ)) m (br b m v z)
    have h6 : |(occ w (digs b m v) : ℝ) - m * freq b w| ≤ |X - m * freq b w| + w.length := by
      have h7 : (occ w (digs b m v) : ℝ) - m * freq b w
          = (X - m * freq b w) + (occ w (digs b m v) - X) := by ring
      rw [h7]
      refine (abs_add_le _ _).trans ?_
      gcongr
      rw [abs_le]; exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) w.length]⟩
    linarith

/-- A point whose first `m` digits are biased reduces to a biased full word. -/
theorem exists_biased (hb : 1 < b) {w : List ℕ} {δ : ℝ} {m : ℕ}
    (hm : (w.length : ℝ) ≤ δ / 2 * m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : δ * m ≤ |(occ w (digs b m x) : ℝ) - m * freq b w|) :
    ∃ v ∈ biased b w (δ / 2) m, ∃ s ∈ drops b m, val b (digs b m x) = v + s := by
  obtain ⟨v, hv, hs, -, j, hj⟩ := exists_reduce hb m hx
  refine ⟨v, Finset.mem_filter.2 ⟨hv, ?_⟩, hs⟩
  have h1 := occ_le_of_differ (w := w) (by simp) j hj
  have h2 := occ_le_of_differ (w := w) (by simp) j fun i hi => (hj i hi).symm
  have h1' : (occ w (digs b m x) : ℝ) ≤ occ w (digs b m v) + w.length := by exact_mod_cast h1
  have h2' : (occ w (digs b m v) : ℝ) ≤ occ w (digs b m x) + w.length := by exact_mod_cast h2
  have h3 : |(occ w (digs b m x) : ℝ) - occ w (digs b m v)| ≤ w.length :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have h4 := abs_sub_le (occ w (digs b m x) : ℝ) (occ w (digs b m v)) (m * freq b w)
  linarith

/-- **Counting lemma.** For every `δ > 0` there is `η ∈ (0, 1)` such that for all large `m` at
most `b ^ ((1 - η) m)` words of length `m` realized on `[0, 1)` contain `w` with a frequency
differing from its Rényi–Parry probability by at least `δ`. -/
theorem counting_lemma (hb : 1 < b) {w : List ℕ} (hw : w ≠ []) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ᶠ m : ℕ in atTop,
      ({v : List ℕ | (∃ x ∈ Ico (0 : ℝ) 1, digs b m x = v) ∧
        δ ≤ |(occ w v : ℝ) / m - freq b w|}.ncard : ℝ) ≤ b ^ ((1 - η) * m) := by
  classical
  have hb0 : 0 < b := by linarith
  have hl := Real.log_pos hb
  obtain ⟨η, hη0, hη1, h⟩ := card_biased_le hb hw (half_pos hδ)
  refine ⟨η / 2, by positivity, by linarith, ?_⟩
  obtain ⟨m0, hm0⟩ := exists_nat_ge (2 * w.length / δ)
  have h1 : ∀ᶠ m : ℕ in atTop, ((m : ℝ) + 1) * Real.exp (-(η / 2 * Real.log b) * m) < 1 := by
    set a := Real.exp (-(η / 2 * Real.log b)) with ha
    have ha1 : a < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
    have h2 := tendsto_self_mul_const_pow_of_lt_one (r := a) (by positivity) ha1
    have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := a) (by positivity) ha1
    have h4 := h2.add h3
    rw [add_zero] at h4
    filter_upwards [h4.eventually (gt_mem_nhds one_pos)] with m hm
    have h5 : Real.exp (-(η / 2 * Real.log b) * m) = a ^ m := by
      rw [ha, ← Real.exp_nat_mul]; congr 1; ring
    rw [h5]; linarith
  filter_upwards [h, h1, eventually_ge_atTop m0, eventually_ge_atTop 1] with m hm hm1 hm2 hm4
  have hm3 : (w.length : ℝ) ≤ δ / 2 * m := by
    have : 2 * w.length / δ ≤ m := hm0.trans (by exact_mod_cast hm2)
    rw [div_le_iff₀ hδ] at this; linarith
  have hm5 : (0 : ℝ) < m := by exact_mod_cast hm4
  set W := {v : List ℕ | (∃ x ∈ Ico (0 : ℝ) 1, digs b m x = v) ∧
    δ ≤ |(occ w v : ℝ) / m - freq b w|} with hW
  have h2 : W.ncard ≤ (biased b w (δ / 2) m).card * (m + 1) := by
    have h3 : val b '' W ⊆ ((biased b w (δ / 2) m ×ˢ drops b m).image fun q => q.1 + q.2 :
        Finset ℝ) := by
      rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, hv⟩, rfl⟩
      obtain ⟨v, hv, s, hs, e⟩ := exists_biased hb hm3 ⟨hx.1, hx.2.le⟩ (by
        have h4 : (occ w (digs b m x) : ℝ) - m * freq b w
            = m * ((occ w (digs b m x) : ℝ) / m - freq b w) := by field_simp
        rw [h4, abs_mul, abs_of_pos hm5, mul_comm]; gcongr)
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(v, s), Finset.mem_product.2 ⟨hv, hs⟩, e.symm⟩)
    have h4 : InjOn (val b) W := by
      rintro _ ⟨⟨x, hx, rfl⟩, -⟩ _ ⟨⟨y, hy, rfl⟩, -⟩ hxy
      rw [← digs_val hb m ⟨hx.1, hx.2.le⟩, hxy, digs_val hb m ⟨hy.1, hy.2.le⟩]
    rw [← h4.ncard_image]
    refine (ncard_le_ncard h3 (Finset.finite_toSet _)).trans ?_
    rw [ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ (card_drops b m)
  have h5 : b ^ ((1 - η) * m) = Real.exp (-(η / 2 * Real.log b) * m) * b ^ ((1 - η / 2) * m) := by
    rw [Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hb0, ← Real.exp_add]
    congr 1; ring
  have h6 : (W.ncard : ℝ) ≤ (biased b w (δ / 2) m).card * ((m : ℝ) + 1) := by exact_mod_cast h2
  calc _ ≤ _ := h6
    _ ≤ b ^ ((1 - η) * m) * ((m : ℝ) + 1) := by gcongr
    _ = (((m : ℝ) + 1) * Real.exp (-(η / 2 * Real.log b) * m)) * b ^ ((1 - η / 2) * m) := by
        rw [h5]; ring
    _ ≤ 1 * b ^ ((1 - η / 2) * m) := by gcongr
    _ = _ := one_mul _

end BugeaudCantorSelfNormal
