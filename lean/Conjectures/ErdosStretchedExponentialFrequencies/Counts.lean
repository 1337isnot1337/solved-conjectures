import Conjectures.ErdosStretchedExponentialFrequencies.Moments

/-!
# Growth and four-term conditions at every frequency cutoff

The growth bound for dyadic blocks and the estimate for signed four-term relations with distinct
magnitudes, stated for the set of tail frequencies below a cutoff. These are the hypotheses of
Murai's theorem that the written proof verifies. The proof of the limit in this development uses
the same counts directly.
-/

open Finset Filter Topology

namespace ErdosStretchedExponentialFrequencies

/-- The indices `k ≥ k₀` with `m k < R`; see `mem_tailBelow`. -/
noncomputable def tailBelow (k₀ : ℕ) (m : ℕ → ℤ) (R : ℝ) : Finset ℕ :=
  {k ∈ Ico k₀ (k₀ + ⌈R⌉₊) | (m k : ℝ) < R}

section

variable {α c₀ : ℝ} {k₀ : ℕ} {m : ℕ → ℤ}

lemma TailGap.index_lt (h : TailGap α c₀ k₀ m) (i : ℕ) : (i : ℤ) < m (k₀ + i) := by
  induction i with
  | zero => exact_mod_cast (h k₀ le_rfl).1
  | succ i ih =>
    have := (h (k₀ + i) (by omega)).2.1
    rw [← add_assoc]
    push_cast
    omega

lemma mem_tailBelow (h : TailGap α c₀ k₀ m) {R : ℝ} {k : ℕ} :
    k ∈ tailBelow k₀ m R ↔ k₀ ≤ k ∧ (m k : ℝ) < R := by
  simp only [tailBelow, mem_filter, mem_Ico]
  refine ⟨fun hk => ⟨hk.1.1, hk.2⟩, fun hk => ⟨⟨hk.1, ?_⟩, hk.2⟩⟩
  have h1 := h.index_lt (k - k₀)
  rw [Nat.add_sub_cancel' hk.1] at h1
  have h2 : ((k - k₀ : ℕ) : ℝ) < m k := by exact_mod_cast h1
  have h3 : ((k - k₀ : ℕ) : ℝ) < ⌈R⌉₊ := h2.trans (hk.2.trans_le (Nat.le_ceil R))
  have h4 : k - k₀ < ⌈R⌉₊ := by exact_mod_cast h3
  omega

/-- Indices below the cutoff are at most the number of such indices plus `k₀ - 1`. -/
lemma le_of_mem_tailBelow (h : TailGap α c₀ k₀ m) {R : ℝ} {k : ℕ} (hk : k ∈ tailBelow k₀ m R) :
    k + 1 ≤ (tailBelow k₀ m R).card + k₀ := by
  obtain ⟨h1, h2⟩ := (mem_tailBelow h).1 hk
  have hsub : Icc k₀ k ⊆ tailBelow k₀ m R := by
    intro i hi
    obtain ⟨h3, h4⟩ := mem_Icc.1 hi
    refine (mem_tailBelow h).2 ⟨h3, lt_of_le_of_lt ?_ h2⟩
    exact_mod_cast h.strictMonoOn.monotoneOn h3 h1 h4
  have := card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

/-- Any interval `[T, 3T]` contains at most `1 + c₀⁻¹ N ^ (1 - b) log 3` tail frequencies with
index up to `N`, where `b = min α 1`. -/
theorem interval_count (h : TailGap α c₀ k₀ m) (hc₀ : 0 < c₀) (hk₀ : 1 ≤ k₀) {N : ℕ} (hN : 1 ≤ N)
    (T : ℝ) (I : Finset ℕ)
    (hI : ∀ k ∈ I, k₀ ≤ k ∧ k ≤ N ∧ T ≤ m k ∧ (m k : ℝ) ≤ 3 * T) :
    (I.card : ℝ) ≤ 1 + c₀⁻¹ * (N : ℝ) ^ (1 - min α 1) * Real.log 3 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hX : 0 ≤ c₀⁻¹ * (N : ℝ) ^ (1 - min α 1) * Real.log 3 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    positivity
  rcases I.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero]; linarith
  set i := I.min' hne
  set j := I.max' hne
  obtain ⟨i1, i2, i3, i4⟩ := hI i (I.min'_mem hne)
  obtain ⟨j1, j2, j3, j4⟩ := hI j (I.max'_mem hne)
  have hij : i ≤ j := I.min'_le_max' hne
  have hsub : I ⊆ Icc i j := fun k hk => mem_Icc.2 ⟨I.min'_le k hk, I.le_max' k hk⟩
  have hcard : (I.card : ℝ) ≤ (j : ℝ) - i + 1 := by
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : I.card + i ≤ j + 1 := by omega
    have h3 : (I.card : ℝ) + i ≤ j + 1 := by exact_mod_cast h2
    linarith
  have g := h.log_gap hc₀ hk₀ i1 hij j2
  have p1 := h.pos i1
  have p2 := h.pos j1
  have h7 : Real.log (m j) - Real.log (m i) ≤ Real.log 3 := by
    rw [← Real.log_div p2.ne' p1.ne']
    refine Real.log_le_log (div_pos p2 p1) ?_
    rw [div_le_iff₀ p1]; linarith
  have e : (N : ℝ) ^ (1 - min α 1) = ((N : ℝ) ^ (min α 1 - 1))⁻¹ := by
    rw [← Real.rpow_neg hN0.le]; ring_nf
  have h0 : 0 < (N : ℝ) ^ (min α 1 - 1) := Real.rpow_pos_of_pos hN0 _
  have h8 : (j : ℝ) - i ≤ c₀⁻¹ * (N : ℝ) ^ (1 - min α 1) * Real.log 3 := by
    rw [e, ← mul_inv, ← div_eq_inv_mul, le_div_iff₀ (mul_pos hc₀ h0)]
    linarith
  linarith

/-- **Growth.** The dyadic block `[2 ^ (j - 1), 2 ^ j)` contains `O(|E(2 ^ j)| ^ (1 - b))` tail
frequencies, where `E(R)` is the set of tail frequencies below `R`; here `j` is written `j + 1`. -/
theorem dyadic_growth (h : TailGap α c₀ k₀ m) (hc₀ : 0 < c₀) (hk₀ : 1 ≤ k₀) :
    ∃ K : ℝ, ∀ j : ℕ,
      (#{k ∈ tailBelow k₀ m (2 ^ (j + 1)) | (2 : ℝ) ^ j ≤ m k} : ℝ) ≤
        K * ((tailBelow k₀ m (2 ^ (j + 1))).card : ℝ) ^ (1 - min α 1) := by
  have hb1 : 0 ≤ 1 - min α 1 := by linarith [min_le_right α 1]
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hk0 : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  refine ⟨1 + c₀⁻¹ * (k₀ : ℝ) ^ (1 - min α 1) * Real.log 3, fun j => ?_⟩
  set E := tailBelow k₀ m (2 ^ (j + 1))
  rcases E.eq_empty_or_nonempty with he | hne
  · rw [he]
    simp only [filter_empty, card_empty, Nat.cast_zero]
    positivity
  have hc1 : 1 ≤ E.card := card_pos.2 hne
  have hc1' : (1 : ℝ) ≤ E.card := by exact_mod_cast hc1
  have h1 := interval_count h hc₀ hk₀ (N := k₀ * E.card) (Nat.mul_pos hk₀ hc1) (2 ^ j)
    {k ∈ E | (2 : ℝ) ^ j ≤ m k} (fun k hk => by
      obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
      obtain ⟨hk3, hk4⟩ := (mem_tailBelow h).1 hk1
      have hk5 := le_of_mem_tailBelow h hk1
      refine ⟨hk3, ?_, hk2, ?_⟩
      · change k + 1 ≤ E.card + k₀ at hk5
        nlinarith
      · rw [pow_succ] at hk4
        have : (0 : ℝ) < 2 ^ j := by positivity
        linarith)
  rw [Nat.cast_mul, Real.mul_rpow hk0.le (by linarith)] at h1
  have h2 : 1 ≤ (E.card : ℝ) ^ (1 - min α 1) := Real.one_le_rpow hc1' hb1
  calc _ ≤ _ := h1
    _ ≤ (E.card : ℝ) ^ (1 - min α 1) + c₀⁻¹ * ((k₀ : ℝ) ^ (1 - min α 1) *
        (E.card : ℝ) ^ (1 - min α 1)) * Real.log 3 := by linarith
    _ = _ := by ring

end

/-- **Signed relations.** Ordered signed quadruples with sum zero and pairwise distinct absolute
values from the tail frequencies below `R` number `o(|E(R)| ^ 2)` as `R → ∞`. -/
theorem signed_relations_littleO {a α A C c₀ : ℝ} (ha : 0 < a) (hα : 0 < α) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hc₀ : 0 < c₀) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {m : ℕ → ℤ} (hm : Approx a α A C m)
    (h : TailGap α c₀ k₀ m) :
    (fun R : ℝ => ((distinctRelSet m (tailBelow k₀ m R)).card : ℝ)) =o[atTop]
      fun R : ℝ => ((tailBelow k₀ m R).card : ℝ) ^ 2 := by
  set b := min α 1 with hb
  have hb0 : 0 < b := lt_min hα one_pos
  obtain ⟨K, hK0, hK⟩ := relations_count ha hα hA hC hc₀ hk₀ (ε := b / 2) (by positivity)
  have hk0 : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  set n : ℝ → ℝ := fun R => ((tailBelow k₀ m R).card : ℝ)
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨i, hi⟩ := exists_nat_ge M
    filter_upwards [eventually_gt_atTop (m (k₀ + i) : ℝ)] with R hR
    have h1 := le_of_mem_tailBelow h ((mem_tailBelow h).2 ⟨Nat.le_add_right k₀ i, hR⟩)
    have h2 : i ≤ (tailBelow k₀ m R).card := by omega
    exact hi.trans (Nat.cast_le.2 h2)
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  have hlim : Tendsto (fun R => K * (k₀ : ℝ) ^ (2 - b + b / 2) * n R ^ (-(b / 2))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by positivity : 0 < b / 2)).comp hn).const_mul
      (K * (k₀ : ℝ) ^ (2 - b + b / 2))
    simpa using this
  filter_upwards [hlim.eventually_lt_const hδ, hn.eventually_ge_atTop 1] with R h1 h2
  set E := tailBelow k₀ m R
  have hc1 : 1 ≤ E.card := Nat.one_le_cast.1 h2
  have h3 := (hK m hm h (k₀ * E.card) (Nat.mul_pos hk₀ hc1) E (fun k hk => by
    refine ⟨((mem_tailBelow h).1 hk).1, ?_⟩
    have hk5 := le_of_mem_tailBelow h hk
    change k + 1 ≤ E.card + k₀ at hk5
    nlinarith)).1
  have hn0 : 0 < n R := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  rw [Nat.cast_mul, Real.mul_rpow hk0.le (Nat.cast_nonneg _)] at h3
  have e : n R ^ (2 - b + b / 2) = n R ^ (-(b / 2)) * n R ^ 2 := by
    rw [show 2 - b + b / 2 = -(b / 2) + 2 by ring, Real.rpow_add hn0]
    norm_cast
  calc _ ≤ _ := h3
    _ = K * (k₀ : ℝ) ^ (2 - b + b / 2) * n R ^ (-(b / 2)) * n R ^ 2 := by
        change K * ((k₀ : ℝ) ^ (2 - b + b / 2) * n R ^ (2 - b + b / 2)) = _
        rw [e]; ring
    _ ≤ δ * n R ^ 2 := by gcongr

end ErdosStretchedExponentialFrequencies
