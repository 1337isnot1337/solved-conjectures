import Conjectures.NormalityBeyondPisot.GreedyCount

/-!
# The remainder of a uniform point and the reverse branches

The joint law of the `m`-th remainder of a uniform point and of the length of the image of its
cylinder is a finite sum with renewal coefficients, and converges in total variation. The Parry
density satisfies the identity of the reverse branches.
-/

open MeasureTheory Filter Topology Set Real
open PisotRajchmanNormality BugeaudCantorSelfNormal
open scoped ENNReal

namespace NormalityBeyondPisot

variable {b : ℝ}

/-- The length of the image of the depth-`m` cylinder of `y` under the `m`-th iterate. -/
noncomputable def imageLength (b : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  volume.real ((greedy b)^[m] '' cyl b (digs b m y))

/-- The probability `u_m` that a word boundary occurs at time `m`: there are `(full b m).card` full
cylinders of depth `m`, each of length `b ^ (-m)`. -/
noncomputable def boundary (b : ℝ) (m : ℕ) : ℝ := (b⁻¹) ^ m * (full b m).card

lemma measurable_imageLength (b : ℝ) (m : ℕ) : Measurable (imageLength b m) := fun B _ =>
  measurableSet_digs b m {w | volume.real ((greedy b)^[m] '' cyl b w) ∈ B}

/-- One of the terms of the joint law. -/
noncomputable def piece (b : ℝ) (l : ℕ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ico 0 ((greedy b)^[l] 1))).map fun v => (v, (greedy b)^[l] 1)

instance (l : ℕ) : IsFiniteMeasure (piece b l) := by unfold piece; infer_instance

lemma piece_apply (l : ℕ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    piece b l A = volume {v ∈ Ico 0 ((greedy b)^[l] 1) | (v, (greedy b)^[l] 1) ∈ A} := by
  have h : Measurable fun v : ℝ => (v, (greedy b)^[l] 1) := measurable_id.prodMk measurable_const
  rw [piece, Measure.map_apply h hA, Measure.restrict_apply (h hA), inter_comm]; rfl

lemma piece_real_le (l : ℕ) (A : Set (ℝ × ℝ)) : (piece b l).real A ≤ 1 := by
  have h : Measurable fun v : ℝ => (v, (greedy b)^[l] 1) := measurable_id.prodMk measurable_const
  refine (measureReal_mono (subset_univ A)).trans ?_
  rw [piece, map_measureReal_apply h MeasurableSet.univ, preimage_univ, measureReal_restrict_apply_univ,
    Real.volume_real_Ico, sub_zero]
  exact max_le (iterate_greedy_mem b one_mem l).2 zero_le_one

variable (hb : 1 < b)
include hb

lemma At.imageLength_eq {n l : ℕ} {p u : ℝ} (h : At b n l p u) (hu : u ∈ Ico (0 : ℝ) 1) :
    imageLength b n u = (greedy b)^[l] 1 := by
  rw [imageLength, h.image hb hu, Real.volume_real_Ico, sub_zero,
    max_eq_left (iterate_greedy_mem b one_mem l).1]

/-- **The joint law of the remainder and the image length.** -/
theorem joint_law (m : ℕ) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (fun y => ((greedy b)^[m] y, imageLength b m y))
      = ∑ l ∈ Finset.range (m + 1), ENNReal.ofReal (boundary b (m - l) * (b⁻¹) ^ l) • piece b l := by
  classical
  have hb0 : 0 < b := by linarith
  have hF : Measurable fun y => ((greedy b)^[m] y, imageLength b m y) :=
    (measurable_iterate_greedy m).prodMk (measurable_imageLength b m)
  ext A hA
  rw [Measure.map_apply hF hA, Measure.restrict_apply (hF hA), Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, piece_apply _ hA]
  set I := (Finset.range (m + 1)).sigma fun l => full b (m - l) with hI
  set Q : ℕ → Set ℝ := fun l => {v ∈ Ico 0 ((greedy b)^[l] 1) | (v, (greedy b)^[l] 1) ∈ A} with hQ
  have hQm : ∀ l, MeasurableSet (Q l) := fun l =>
    measurableSet_Ico.inter ((measurable_id.prodMk measurable_const) hA)
  set c : (Σ _ : ℕ, ℝ) → ℝ := fun q =>
    q.2 + (b⁻¹) ^ (m - q.1) * (1 - (b⁻¹) ^ q.1 * (greedy b)^[q.1] 1) with hc
  set E : (Σ _ : ℕ, ℝ) → Set ℝ := fun q => (fun y => (y - c q) * b ^ m) ⁻¹' Q q.1 with hE
  have hbm : (b⁻¹) ^ m * b ^ m = 1 := by rw [← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow]
  have hrep : ∀ q ∈ I, ∀ y, (y - c q) * b ^ m ∈ Q q.1 →
      y ∈ Ico (0 : ℝ) 1 ∧ (greedy b)^[m] y = (y - c q) * b ^ m ∧ At b m q.1 q.2 y := by
    rintro ⟨l, p⟩ hq y hy
    rw [hI, Finset.mem_sigma, Finset.mem_range] at hq
    have hl : l ≤ m := Nat.lt_succ_iff.1 hq.1
    obtain ⟨k1, -, k3, k4⟩ := point_at hb hl hq.2 hy.1
    have e : p + (b⁻¹) ^ (m - l) * (1 - (b⁻¹) ^ l * ((greedy b)^[l] 1 - (y - c ⟨l, p⟩) * b ^ m)) = y := by
      have h1 := pow_split (b := b) hl
      simp only [hc]
      linear_combination (y - (p + (b⁻¹) ^ (m - l) * (1 - (b⁻¹) ^ l * (greedy b)^[l] 1))) * hbm
        + (y - (p + (b⁻¹) ^ (m - l) * (1 - (b⁻¹) ^ l * (greedy b)^[l] 1))) * b ^ m * h1
    rw [e] at k1 k3 k4
    exact ⟨k1, k3, k4⟩
  have hset : (fun y => ((greedy b)^[m] y, imageLength b m y)) ⁻¹' A ∩ Ico (0 : ℝ) 1
      = ⋃ q ∈ I, E q := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, exists_prop, hE]
    constructor
    · rintro ⟨hyA, hy⟩
      obtain ⟨l, p, h⟩ := exists_at hb m hy
      refine ⟨⟨l, p⟩, ?_, ?_⟩
      · rw [hI, Finset.mem_sigma, Finset.mem_range]; exact ⟨Nat.lt_succ_of_le h.1, h.2.1⟩
      have e : (y - c ⟨l, p⟩) * b ^ m = (greedy b)^[m] y := by
        have h1 := pow_split (b := b) h.1
        have h2 := h.2.2.2
        simp only [hc]
        linear_combination b ^ m * h2 + (greedy b)^[m] y * hbm + (greedy b)^[m] y * b ^ m * h1
      rw [e]
      rw [h.imageLength_eq hb hy] at hyA
      exact ⟨⟨(iterate_greedy_mem b ⟨hy.1, hy.2.le⟩ m).1, h.2.2.1⟩, hyA⟩
    · rintro ⟨q, hq, hy⟩
      obtain ⟨h1, h2, h3⟩ := hrep q hq y hy
      refine ⟨?_, h1⟩
      rw [h3.imageLength_eq hb h1, h2]; exact hy.2
  have hdisj : (I : Set (Σ _ : ℕ, ℝ)).PairwiseDisjoint E := by
    intro q hq q' hq' hne
    refine disjoint_left.2 fun y hy hy' => hne ?_
    obtain ⟨h1, -, h3⟩ := hrep q hq y hy
    obtain ⟨-, -, h3'⟩ := hrep q' hq' y hy'
    obtain ⟨e1, e2⟩ := h3.unique hb h3' h1
    rcases q with ⟨l, p⟩; rcases q' with ⟨l', p'⟩
    simp only at e1 e2; subst e1; subst e2; rfl
  have hEv : ∀ q, volume (E q) = ENNReal.ofReal ((b⁻¹) ^ m) * volume (Q q.1) := fun q => by
    have e : E q = (fun y => y + -c q) ⁻¹' ((fun x => x * b ^ m) ⁻¹' Q q.1) := by
      ext y; simp only [hE, mem_preimage, sub_eq_add_neg]
    rw [e, measure_preimage_add_right, Real.volume_preimage_mul_right (by positivity),
      ← inv_pow, abs_of_pos (by positivity)]
  have hEm : ∀ q ∈ I, MeasurableSet (E q) := fun q _ =>
    ((measurable_id.sub_const _).mul_const _) (hQm q.1)
  rw [hset, measure_biUnion_finset hdisj hEm, hI, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  simp only [hEv, Finset.sum_const, nsmul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [boundary, ← pow_split hl]; ring

lemma boundary_nonneg (m : ℕ) : 0 ≤ boundary b m := by
  have hb0 : 0 < b := by linarith
  rw [boundary]; positivity

lemma boundary_le_one (m : ℕ) : boundary b m ≤ 1 := by
  have hb0 : 0 < b := by linarith
  have hr : 0 < (b⁻¹) ^ m := by positivity
  have hD : 0 ≤ 1 - (b⁻¹) ^ m := sub_nonneg.2 (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb.le))
  have h := card_separated (F := full b m) (c := 0) hr hD
    (fun u hu v hv huv => full_separated hb ((mem_full_iff hb).1 hu) ((mem_full_iff hb).1 hv) huv)
    fun u hu => ⟨((mem_full_iff hb).1 hu).nonneg, by linarith [((mem_full_iff hb).1 hu).right_le]⟩
  have h2 := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_add, mul_div_cancel₀ _ hr.ne'] at h2
  rw [boundary]; linarith

omit hb in
lemma fullCount_zero {u : ℝ} (hu : u < 1) : fullCount b 0 u = 0 := by
  classical
  rw [fullCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv
  rw [full, Finset.mem_singleton] at hv
  rw [hv]; simp [hu]

lemma renewal_boundary : Renewal b (fun n u => (b⁻¹) ^ n * fullCount b n u) 1 where
  step n u hu := by
    simp only [fullCount_succ hb n hu, pow_succ]; ring
  bound n u _ := by
    classical
    have hb0 : 0 < b := by linarith
    have h1 : (fullCount b n u : ℝ) ≤ (full b n).card := by
      rw [fullCount]; exact_mod_cast Finset.card_filter_le _ _
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (boundary_le_one hb n)

omit hb in
lemma boundary_zero : boundary b 0 = 1 := by simp [boundary, full]

/-- **The renewal recursion.** Here `wt b 1 j = b ^ (-(j + 1)) d_{j + 1}` is the probability of a
return word of length `j + 1`. -/
theorem boundary_succ (m : ℕ) :
    boundary b (m + 1) = ∑ j ∈ Finset.range (m + 1), wt b 1 j * boundary b (m - j) := by
  have h := (renewal_boundary hb).expand (m + 1) 1 one_mem
  rw [fullCount_zero (orbit_one_lt (b := b) (Nat.le_add_left 1 m))] at h
  simpa only [fullCount_one hb, Nat.cast_zero, mul_zero, add_zero, Nat.add_sub_cancel, boundary] using h

/-- **The renewal theorem for the word boundaries**, `u_m → 1 / D`. -/
theorem tendsto_boundary : Tendsto (boundary b) atTop (𝓝 (1 / mass b)) := by
  have h := (renewal_boundary hb).limit hb one_mem
  have e : ∑' j : ℕ, (b⁻¹) ^ j * ((b⁻¹) ^ 0 * (fullCount b 0 ((greedy b)^[j] 1) : ℝ)) = 1 := by
    rw [tsum_eq_single 0]
    · have : fullCount b 0 1 = 1 := by rw [fullCount_one hb]; rfl
      simp [this]
    · intro j hj
      rw [fullCount_zero (orbit_one_lt (b := b) (Nat.one_le_iff_ne_zero.2 hj))]; simp
  rw [e, one_mul] at h
  refine h.congr fun n => ?_
  rw [boundary, fullCount_one hb]

/-- The limit law of the remainder and the image length. -/
noncomputable def jointLimit (b : ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum fun l => ENNReal.ofReal (1 / mass b * (b⁻¹) ^ l) • piece b l

lemma mass_pos : 0 < mass b := by linarith [one_le_mass hb]

lemma jointLimit_apply {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    jointLimit b A = ENNReal.ofReal (∑' l, 1 / mass b * (b⁻¹) ^ l * (piece b l).real A) := by
  have hb0 : 0 < b := by linarith
  have hD := mass_pos hb
  have hs : Summable fun l => 1 / mass b * (b⁻¹) ^ l * (piece b l).real A := by
    refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
      ((summable_pow_inv hb).mul_left (1 / mass b))
    exact mul_le_of_le_one_right (by positivity) (piece_real_le l A)
  rw [jointLimit, Measure.sum_apply _ hA, ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hs]
  refine tsum_congr fun l => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / mass b * (b⁻¹) ^ l),
    ofReal_measureReal]

lemma jointLimit_real {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    (jointLimit b).real A = ∑' l, 1 / mass b * (b⁻¹) ^ l * (piece b l).real A := by
  have hb0 : 0 < b := by linarith
  have hD := mass_pos hb
  rw [measureReal_def, jointLimit_apply hb hA, ENNReal.toReal_ofReal (tsum_nonneg fun l => by positivity)]

/-- **Convergence in total variation** of the joint law. -/
theorem joint_law_tendsto : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m, ∀ A, MeasurableSet A →
    |((volume.restrict (Ico (0 : ℝ) 1)).map
        (fun y => ((greedy b)^[m] y, imageLength b m y))).real A - (jointLimit b).real A| ≤ ε m := by
  have hb0 : 0 < b := by linarith
  have hD := mass_pos hb
  set u : ℕ → ℕ → ℝ := fun m l => if l ≤ m then boundary b (m - l) else 0 with hu
  have hu0 : ∀ m l, 0 ≤ u m l ∧ u m l ≤ 1 := fun m l => by
    simp only [hu]; split_ifs
    · exact ⟨boundary_nonneg hb _, boundary_le_one hb _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hbd : ∀ m l, |u m l - 1 / mass b| ≤ 1 + 1 / mass b := fun m l => by
    have h1 := hu0 m l; have : 0 < 1 / mass b := by positivity
    rw [abs_le]; constructor <;> linarith
  have hsum := (summable_pow_inv hb).mul_right (1 + 1 / mass b)
  have hs1 : ∀ m, Summable fun l => (b⁻¹) ^ l * |u m l - 1 / mass b| := fun m =>
    Summable.of_nonneg_of_le (fun l => by positivity)
      (fun l => mul_le_mul_of_nonneg_left (hbd m l) (by positivity)) hsum
  refine ⟨fun m => ∑' l, (b⁻¹) ^ l * |u m l - 1 / mass b|, ?_, fun m A hA => ?_⟩
  · have h0 : (0 : ℝ) = ∑' l : ℕ, (b⁻¹) ^ l * 0 := by simp
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence hsum (fun l => ?_)
      (Eventually.of_forall fun m l => ?_)
    · refine Tendsto.const_mul _ ?_
      have h1 : Tendsto (fun m => u m l) atTop (𝓝 (1 / mass b)) := by
        refine ((tendsto_boundary hb).comp (tendsto_sub_atTop_nat l)).congr' ?_
        filter_upwards [eventually_ge_atTop l] with m hm
        simp [hu, hm]
      simpa using (h1.sub_const (1 / mass b)).abs
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hbd m l) (by positivity)
  · have e1 : ((volume.restrict (Ico (0 : ℝ) 1)).map
        (fun y => ((greedy b)^[m] y, imageLength b m y))).real A
        = ∑' l, u m l * (b⁻¹) ^ l * (piece b l).real A := by
      rw [joint_law hb, tsum_eq_sum (s := Finset.range (m + 1)), measureReal_def,
        Measure.finsetSum_apply, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun l hl => ?_
        have hl : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        have := boundary_nonneg hb (m - l)
        rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        simp [hu, hl, measureReal_def]
      · intro l _
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      · intro l hl
        have : ¬ l ≤ m := fun h => hl (Finset.mem_range.2 (Nat.lt_succ_of_le h))
        simp [hu, this]
    have hsa : ∀ {f : ℕ → ℝ} {C : ℝ}, (∀ l, 0 ≤ f l ∧ f l ≤ C) →
        Summable fun l => f l * (b⁻¹) ^ l * (piece b l).real A := fun {f C} hf => by
      refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_) ((summable_pow_inv hb).mul_left C)
      · have := (hf l).1; positivity
      · refine (mul_le_of_le_one_right (by have := (hf l).1; positivity) (piece_real_le l A)).trans ?_
        exact mul_le_mul_of_nonneg_right (hf l).2 (by positivity)
    have hs2 := hsa (hu0 m)
    have hs3 := hsa (f := fun _ => 1 / mass b) (C := 1 / mass b) fun _ => ⟨by positivity, le_rfl⟩
    rw [e1, jointLimit_real hb hA, ← hs2.tsum_sub hs3, ← Real.norm_eq_abs]
    have hterm : ∀ l, ‖u m l * (b⁻¹) ^ l * (piece b l).real A
        - 1 / mass b * (b⁻¹) ^ l * (piece b l).real A‖ ≤ (b⁻¹) ^ l * |u m l - 1 / mass b| := fun l => by
      rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity : 0 ≤ (b⁻¹) ^ l), Real.norm_of_nonneg measureReal_nonneg,
        mul_comm |_|]
      exact mul_le_of_le_one_right (by positivity) (piece_real_le l A)
    exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hs1 m))).trans
      (Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hs1 m))
        (hs1 m))

lemma isProbabilityMeasure_jointLimit : IsProbabilityMeasure (jointLimit b) := by
  have hD := mass_pos hb
  constructor
  rw [jointLimit_apply hb MeasurableSet.univ]
  have : ∀ l, 1 / mass b * (b⁻¹) ^ l * (piece b l).real univ
      = 1 / mass b * ((b⁻¹) ^ l * (greedy b)^[l] 1) := fun l => by
    have h : Measurable fun v : ℝ => (v, (greedy b)^[l] 1) := measurable_id.prodMk measurable_const
    rw [piece, map_measureReal_apply h MeasurableSet.univ, preimage_univ,
      measureReal_restrict_apply_univ, Real.volume_real_Ico, sub_zero,
      max_eq_left (iterate_greedy_mem b one_mem l).1, mul_assoc]
  simp only [this]
  rw [tsum_mul_left, ← mass, one_div, inv_mul_cancel₀ hD.ne', ENNReal.ofReal_one]

omit hb in
/-- In the limit law `0 < v < s ≤ 1` almost surely. -/
theorem jointLimit_ae : ∀ᵐ q ∂(jointLimit b), 0 < q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 := by
  rw [jointLimit, Measure.ae_sum_iff]
  · intro l
    refine Measure.ae_smul_measure ?_ _
    have h : Measurable fun v : ℝ => (v, (greedy b)^[l] 1) := measurable_id.prodMk measurable_const
    rw [piece, ae_map_iff h.aemeasurable]
    · have h0 : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 0 := by simp [ae_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae h0] with v hv hv0
      exact ⟨lt_of_le_of_ne hv.1 hv0.symm, hv.2, (iterate_greedy_mem b one_mem l).2⟩
    · measurability

/-! ### Reverse branches -/

/-- **The identity of the reverse branches**, for every `v` in `[0, 1)`. -/
theorem parryDensity_branch {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    ∑ j ∈ Finset.range (⌊b⌋₊ + 1), (if (j : ℝ) + v < b then parryDensity b (b⁻¹ * (j + v)) else 0)
      = b * parryDensity b v := by
  classical
  have hb0 : 0 < b := by linarith
  have hsm : ∀ x : ℝ, Summable fun l : ℕ =>
      (b⁻¹) ^ l * (Ico 0 ((greedy b)^[l] 1)).indicator (1 : ℝ → ℝ) x := fun x =>
    summable_mass hb fun j => indicator_abs_le _ x
  have hx0 : ∀ j : ℕ, 0 ≤ b⁻¹ * ((j : ℝ) + v) := fun j => by have := hv.1; positivity
  have hdrop : ∀ j : ℕ, (if (j : ℝ) + v < b then parryDensity b (b⁻¹ * (j + v)) else 0)
      = parryDensity b (b⁻¹ * (j + v)) := fun j => by
    split_ifs with h
    · rfl
    · symm
      refine (tsum_congr fun l => ?_).trans tsum_zero
      rw [indicator_of_notMem, mul_zero]
      intro h1
      have h2 := h1.2.trans_le (iterate_greedy_mem b one_mem l).2
      rw [inv_mul_lt_iff₀ hb0, mul_one] at h2
      exact h h2
  have hcount : ∀ l : ℕ, ∑ j ∈ Finset.range (⌊b⌋₊ + 1),
      (Ico 0 ((greedy b)^[l] 1)).indicator (1 : ℝ → ℝ) (b⁻¹ * (j + v))
      = ⌊b * (greedy b)^[l] 1⌋₊ + (Ico 0 ((greedy b)^[l + 1] 1)).indicator (1 : ℝ → ℝ) v := fun l => by
    set s := (greedy b)^[l] 1 with hs
    have hsI := iterate_greedy_mem b one_mem l
    set d := ⌊b * s⌋₊ with hd
    have hfl : (d : ℝ) + greedy b s = b * s := nfloor_add_greedy hb0.le hsI.1
    have hdb : d ≤ ⌊b⌋₊ := Nat.floor_mono (by nlinarith [hsI.2])
    have hind : ∀ j : ℕ, (Ico 0 s).indicator (1 : ℝ → ℝ) (b⁻¹ * (j + v))
        = if (j : ℝ) + v < b * s then 1 else 0 := fun j => by
      rw [indicator_apply]
      refine if_congr ?_ rfl rfl
      rw [mem_Ico, inv_mul_lt_iff₀ hb0]
      exact ⟨fun h => h.2, fun h => ⟨hx0 j, h⟩⟩
    simp only [hind]
    have hsplit : ∀ j : ℕ, (if (j : ℝ) + v < b * s then (1 : ℝ) else 0)
        = (if j < d then 1 else 0) + if j = d then (if v < greedy b s then 1 else 0) else 0 := fun j => by
      rcases lt_trichotomy j d with h | h | h
      · have : (j : ℝ) + 1 ≤ d := by exact_mod_cast h
        have h1 : (j : ℝ) + v < b * s := by linarith [hv.2, greedy_nonneg b s]
        simp [h, h1, h.ne]
      · subst h
        have : ((d : ℝ) + v < b * s) ↔ v < greedy b s := by
          constructor <;> intro <;> linarith
        simp [this]
      · have : (d : ℝ) + 1 ≤ j := by exact_mod_cast h
        have h1 : ¬ (j : ℝ) + v < b * s := by linarith [hv.1, greedy_lt_one b s]
        simp [h1, h.ne', not_lt.2 h.le]
    simp only [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)),
      Finset.sum_boole, Function.iterate_succ_apply', ← hs]
    congr 1
    · congr 1
      rw [show (Finset.range (⌊b⌋₊ + 1)).filter (fun j => j < d) = Finset.range d by
        ext j; simp; omega, Finset.card_range]
    · rw [indicator_apply]
      exact if_congr ⟨fun h => ⟨hv.1, h⟩, fun h => h.2⟩ rfl rfl
  have hwt : ∀ l : ℕ, (b⁻¹) ^ l * (⌊b * (greedy b)^[l] 1⌋₊ : ℝ) = b * wt b 1 l := fun l => by
    have h0 : 0 ≤ b * (greedy b)^[l] 1 := mul_nonneg hb0.le (iterate_greedy_mem b one_mem l).1
    rw [wt, ← natCast_floor_eq_intCast_floor h0, pow_succ]; field_simp
  have h1 : HasSum (fun l : ℕ => (b⁻¹) ^ l * (⌊b * (greedy b)^[l] 1⌋₊ : ℝ)) b := by
    simp only [hwt]
    simpa using (hasSum_wt hb one_mem).mul_left b
  have h2 : HasSum (fun l : ℕ => (b⁻¹) ^ l * (Ico 0 ((greedy b)^[l + 1] 1)).indicator (1 : ℝ → ℝ) v)
      (b * parryDensity b v - b) := by
    have h3 := ((hasSum_nat_add_iff' 1).2 (hsm v).hasSum).mul_left b
    have e0 : (Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) v = 1 := by simp [hv.1, hv.2]
    rw [Finset.sum_range_one, pow_zero, one_mul, Function.iterate_zero, id, e0, mul_sub, mul_one] at h3
    convert h3 using 2 with l
    · rw [pow_succ]; field_simp
    · rfl
  rw [Finset.sum_congr rfl fun j _ => hdrop j]
  simp only [parryDensity]
  rw [← Summable.tsum_finsetSum fun j _ => hsm _]
  have h3 : ∀ l : ℕ, ∑ j ∈ Finset.range (⌊b⌋₊ + 1), (b⁻¹) ^ l *
      (Ico 0 ((greedy b)^[l] 1)).indicator (1 : ℝ → ℝ) (b⁻¹ * (j + v))
      = (b⁻¹) ^ l * (⌊b * (greedy b)^[l] 1⌋₊ : ℝ)
        + (b⁻¹) ^ l * (Ico 0 ((greedy b)^[l + 1] 1)).indicator (1 : ℝ → ℝ) v := fun l => by
    rw [← Finset.mul_sum, hcount, mul_add]
  simp only [h3]
  rw [(h1.add h2).tsum_eq]; simp only [parryDensity]; ring

end NormalityBeyondPisot
