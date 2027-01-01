import Conjectures.PartialCubeProfiles.Conv

/-! # Limits of the statistics of all intervals -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- The expected number of visits to a ball. -/
lemma ball_count (hd : 3 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ρ : ℝ in atTop, ∀ m : ℕ,
    ∑ i ∈ Finset.range m, Pr {ω : Steps d | ‖emb (pos ω i)‖ ≤ ρ} ≤ C * ρ ^ 2 := by
  have hg : (0 : ℝ) < gC := by norm_num [gC]
  have hexp : Real.exp (-1) < 1 := (Real.exp_lt_exp.2 (by norm_num : (-1 : ℝ) < 0)).trans_eq Real.exp_zero
  refine ⟨4 * gC * 2 * (1 - Real.exp (-1))⁻¹, by
    have : 0 < 1 - Real.exp (-1) := by linarith
    positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 20000, eventually_ge_atTop (d : ℝ)] with ρ h1 h2 m
  have h0 : 0 < ρ := by linarith
  set u := 4 * gC * ρ ^ 2 with hu
  have hu0 : 0 < u := by positivity
  let S : Steps d → ℝ := fun ω => ∑ i ∈ Finset.range m, {ω : Steps d | ‖emb (pos ω i)‖ ≤ ρ}.indicator (fun _ => (1 : ℝ)) ω
  have hdep : ∀ i, Dep i fun ω : Steps d => ‖emb (pos ω i)‖ ≤ ρ := fun i => (dep_pos le_rfl).comp fun y => ‖emb y‖ ≤ ρ
  have hms : ∀ i, MeasurableSet {ω : Steps d | ‖emb (pos ω i)‖ ≤ ρ} := fun i => (hdep i).measurableSet
  have hS : ∑ i ∈ Finset.range m, Pr {ω : Steps d | ‖emb (pos ω i)‖ ≤ ρ} = ∫ ω, S ω ∂(W d) := by
    rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (hms i)]
    exact Finset.sum_congr rfl fun i _ => Pr_eq_integral (hms i)
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ => measurable_const.indicator (hms i)
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hSJ : ∀ ω, S ω ≤ m := fun ω => by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => indicator_le_self' (fun _ _ => zero_le_one) ω).trans (by simp)
  obtain ⟨J, hJ⟩ := exists_nat_ge (m / u)
  have h3 : ∀ ω, S ω ≤ u * ∑ j ∈ Finset.range J, {ω | (j : ℝ) * u < S ω}.indicator (fun _ => (1 : ℝ)) ω := fun ω => by
    have hq : ⌈S ω / u⌉₊ ≤ J := Nat.ceil_le.2 ((div_le_div_of_nonneg_right (hSJ ω) hu0.le).trans hJ)
    have h4 : (⌈S ω / u⌉₊ : ℝ) ≤ ∑ j ∈ Finset.range J, {ω | (j : ℝ) * u < S ω}.indicator (fun _ => (1 : ℝ)) ω := by
      calc (⌈S ω / u⌉₊ : ℝ) = ∑ j ∈ Finset.range ⌈S ω / u⌉₊, {ω | (j : ℝ) * u < S ω}.indicator (fun _ => (1 : ℝ)) ω := by
            have e : ∀ j ∈ Finset.range ⌈S ω / u⌉₊, {ω | (j : ℝ) * u < S ω}.indicator (fun _ => (1 : ℝ)) ω = 1 := fun j hj =>
              indicator_of_mem (show ω ∈ {ω | (j : ℝ) * u < S ω} from (lt_div_iff₀ hu0).1 (Nat.lt_ceil.1 (Finset.mem_range.1 hj))) _
            rw [Finset.sum_congr rfl e]; simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hq) fun j _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
    have h5 := (Nat.le_ceil (S ω / u)).trans h4
    rw [div_le_iff₀ hu0] at h5; linarith
  have hmj : ∀ j : ℕ, MeasurableSet {ω | (j : ℝ) * u < S ω} := fun j => measurableSet_lt measurable_const hSm
  have h6 : ∀ j : ℕ, Pr {ω | (j : ℝ) * u < S ω} ≤ 2 * Real.exp (-1) ^ j := fun j => by
    have h7 := growth_prob hd h1 h2 0 0 (A := j / ρ ^ (d - 2)) (by positivity) (R := 2) (by norm_num)
    rw [div_mul_cancel₀ _ (by positivity)] at h7
    rw [← Real.exp_nat_mul, mul_neg_one]
    refine le_trans (Pr_mono ?_) h7
    intro ω hω
    refine ⟨m, ?_⟩
    have h8 : S ω ≤ ∑ i ∈ Finset.range m, indicator (Metric.ball (0 : Eu d) 2) 1 (ρ⁻¹ • emb (0 + pos ω i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : ‖emb (pos ω i)‖ ≤ ρ
      · rw [indicator_of_mem (show ω ∈ {ω : Steps d | ‖emb (pos ω i)‖ ≤ ρ} from hi), indicator_of_mem]
        · rfl
        · rw [mem_ball_zero_iff, norm_smul, zero_add, norm_inv, Real.norm_eq_abs, abs_of_pos h0, inv_mul_lt_iff₀ h0]; linarith
      · rw [indicator_of_notMem (show ω ∉ {ω : Steps d | ‖emb (pos ω i)‖ ≤ ρ} from hi)]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [occT, lt_div_iff₀ (by positivity)]
    refine lt_of_eq_of_lt ?_ (lt_of_lt_of_le hω h8)
    rw [hu, show ρ ^ d = ρ ^ 2 * ρ ^ (d - 2) by rw [← pow_add]; congr 1; omega]; field_simp; norm_num
  rw [hS]
  calc _ ≤ ∫ ω, u * ∑ j ∈ Finset.range J, {ω | (j : ℝ) * u < S ω}.indicator (fun _ => (1 : ℝ)) ω ∂(W d) :=
        integral_mono (integrable_finsetSum _ fun i _ => (integrable_const _).indicator (hms i))
          ((integrable_finsetSum _ fun j _ => (integrable_const _).indicator (hmj j)).const_mul _) h3
    _ = u * ∑ j ∈ Finset.range J, Pr {ω | (j : ℝ) * u < S ω} := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (integrable_const _).indicator (hmj j)]
        congr 1; exact Finset.sum_congr rfl fun j _ => (Pr_eq_integral (hmj j)).symm
    _ ≤ u * (2 * (1 - Real.exp (-1))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => h6 j).trans ?_) hu0.le
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hexp]
        exact (summable_geometric_of_lt_one (Real.exp_pos _).le hexp).sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by rw [hu]; ring

omit [NeZero d] in
lemma mass_le {b : ℝ≥0∞} {r : ℝ} (hr : 0 < r) {N : ℕ} (h : (N : ℝ≥0∞) ≤ b * ENNReal.ofReal (r ^ d)) : ENNReal.ofReal (N / r ^ d) ≤ b := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  exact ENNReal.div_le_of_le_mul h

/-- **All limits of the statistics are profiles of energy at most one.** -/
theorem upper_all (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ (ι : Type) (L : Ultrafilter ι) (n : ι → ℕ) (z : ι → Site d) (i N : ι → ℕ) (b : ℝ≥0∞),
    Tendsto n L atTop → (∀ᶠ a in L, i a + N a ≤ n a) → (∀ᶠ a in L, (N a : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d (n a) ^ d)) →
      ∃ h, Prof h (2 * d) b ∧ Tendsto (fun a => gam (rad d (n a)) (z a) ω (i a) (N a)) L (𝓝 (prof h)) := by
  have h1 := upper hd zero_le_one (C₀ := 2) (fun k => 2 ^ (k + 1)) (fun _ => univ) (Eventually.of_forall fun k => by
    simp only [mem_univ, ofPred_true, one_mul, exp_scale]
    have : Pr (univ : Set (Steps d)) = 1 := by simp [Pr]
    simp [this, pow_succ, mul_comm])
  filter_upwards [h1] with ω hω ι L n z i N b hn hi hN
  obtain ⟨h, hp, hl⟩ := hω ι L (fun a => Nat.log 2 (n a)) (fun a => rad d (n a)) z i N b (log2_tendsto.comp hn) ((rad_ratio hd).comp hn)
    (by
      filter_upwards [hi] with a ha
      have := Nat.lt_pow_succ_log_self one_lt_two (n a)
      simp only [Nat.succ_eq_add_one] at this; omega)
    (fun H => Eventually.of_forall fun _ _ _ _ => trivial)
    (by filter_upwards [hN, (rad_tendsto hd).comp hn |>.eventually_gt_atTop 0] with a h1 h2 using mass_le h2 h1)
  exact ⟨h, by simpa using hp, hl⟩

/-- **Limits with centres in a smaller ball have smaller energy.** -/
theorem upper_ball (hd : 3 ≤ d) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1 / 2) : ∀ᵐ ω ∂(W d), ∀ (ι : Type) (L : Ultrafilter ι) (n : ι → ℕ)
    (z : ι → Site d) (i N : ι → ℕ) (b : ℝ≥0∞),
    Tendsto n L atTop → (∀ᶠ a in L, i a + N a ≤ n a) → (∀ᶠ a in L, (N a : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d (n a) ^ d)) →
    (∀ᶠ a in L, ‖emb (z a)‖ ≤ (n a : ℝ) ^ β) →
      ∃ h, Prof h (2 * d * (2 * β)) b ∧ Tendsto (fun a => gam (rad d (n a)) (z a) ω (i a) (N a)) L (𝓝 (prof h)) := by
  obtain ⟨C, hC, hcount⟩ := ball_count (d := d) hd
  let ρ : ℕ → ℝ := fun k => 4 * Real.exp (β * (k * Real.log 2))
  have hρ : Tendsto ρ atTop atTop := (Real.tendsto_exp_atTop.comp (s_tendsto.const_mul_atTop hβ)).const_mul_atTop (by norm_num)
  have h1 := upper hd (τ := 2 * β) (by positivity) (C₀ := 16 * C) (fun k => 2 ^ (k + 1)) (fun k => {x | ‖emb x‖ ≤ ρ k}) (by
    filter_upwards [hρ.eventually hcount] with k hk
    refine (hk _).trans (le_of_eq ?_)
    simp only [ρ]
    rw [mul_pow, ← Real.exp_nat_mul, show (((2 : ℕ) : ℝ) * (β * (k * Real.log 2))) = 2 * β * (k * Real.log 2) by push_cast; ring]; ring)
  filter_upwards [h1] with ω hω ι L n z i N b hn hi hN hz
  have hnk := log2_tendsto.comp hn
  refine hω ι L (fun a => Nat.log 2 (n a)) (fun a => rad d (n a)) z i N b hnk ((rad_ratio hd).comp hn)
    (by
      filter_upwards [hi] with a ha
      have := Nat.lt_pow_succ_log_self one_lt_two (n a)
      simp only [Nat.succ_eq_add_one] at this; omega)
    (fun H => ?_)
    (by filter_upwards [hN, (rad_tendsto hd).comp hn |>.eventually_gt_atTop 0] with a h1 h2 using mass_le h2 h1)
  have h2 : ∀ᶠ k : ℕ in atTop, |H| * ((k + 1) * Real.log 2) ≤ 2 * Real.exp (β * (k * Real.log 2)) := by
    have h3 : Tendsto (fun s : ℝ => |H| * (2 / β) * ((β * s) ^ 1 * Real.exp (-(β * s)))) atTop (𝓝 (|H| * (2 / β) * 0)) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hβ)).const_mul _
    rw [mul_zero] at h3
    filter_upwards [s_tendsto.eventually (h3.eventually_le_const zero_lt_two), eventually_ge_atTop 1] with k h4 h5
    have h6 : (1 : ℝ) ≤ k := by exact_mod_cast h5
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    set s := (k : ℝ) * Real.log 2
    have h7 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (β * s)).le
    have e : |H| * (2 / β) * ((β * s) ^ 1 * Real.exp (-(β * s))) * Real.exp (β * s) = |H| * (2 * s) := by
      rw [mul_assoc, mul_assoc ((β * s) ^ 1), ← Real.exp_add, neg_add_cancel, Real.exp_zero]; field_simp
    rw [e] at h7
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) h7
    simp only [s]; nlinarith
  filter_upwards [hnk.eventually h2, hz, hn.eventually_ge_atTop 3, hn.eventually_gt_atTop 0] with a a1 a2 a3 a4 j _ hj
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set k := Nat.log 2 (n a)
  change |H| * (((k : ℕ) + 1 : ℝ) * Real.log 2) ≤ 2 * Real.exp (β * ((k : ℕ) * Real.log 2)) at a1
  have b0 : (n a : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (n a)).le
  have b1 : Real.log (n a) ≤ (k + 1) * Real.log 2 := by
    have := Real.log_le_log (by exact_mod_cast a4) b0
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
  have b2 : rad d (n a) ≤ (k + 1) * Real.log 2 := by
    refine (scl_le hd ?_).trans b1
    rw [Real.le_log_iff_exp_le (by exact_mod_cast a4)]
    have : (3 : ℝ) ≤ n a := by exact_mod_cast a3
    linarith [Real.exp_one_lt_d9]
  have b3 : (n a : ℝ) ^ β ≤ 2 * Real.exp (β * (k * Real.log 2)) := by
    have hβ2 : Real.exp (β * Real.log 2) ≤ 2 := by
      calc _ ≤ Real.exp (1 * Real.log 2) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hl.le)
        _ = 2 := by rw [one_mul, Real.exp_log (by norm_num)]
    calc (n a : ℝ) ^ β ≤ (2 ^ (k + 1) : ℝ) ^ β := Real.rpow_le_rpow (Nat.cast_nonneg _) b0 hβ.le
      _ = Real.exp (β * Real.log 2) * Real.exp (β * (k * Real.log 2)) := by
          rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hβ2 (Real.exp_pos _).le
  have hr0 : 0 ≤ rad d (n a) := scl_nonneg (Real.log_natCast_nonneg _)
  change ‖emb (pos ω j)‖ ≤ 4 * Real.exp (β * (k * Real.log 2))
  calc ‖emb (pos ω j)‖ = ‖emb (pos ω j - z a) + emb (z a)‖ := by rw [← emb_add, sub_add_cancel]
    _ ≤ H * rad d (n a) + (n a : ℝ) ^ β := (norm_add_le _ _).trans (add_le_add hj a2)
    _ ≤ |H| * ((k + 1) * Real.log 2) + 2 * Real.exp (β * (k * Real.log 2)) :=
        add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self H) hr0).trans (mul_le_mul_of_nonneg_left b2 (abs_nonneg _))) b3
    _ ≤ _ := by linarith

end PartialCubeProfiles
