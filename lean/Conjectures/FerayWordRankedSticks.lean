import Conjectures.FerayWordRankedTransfer

/-! The ranked stick approximation used for the word's second cycle limit.
The integer remainder is bounded above by its continuous counterpart. This
gives a uniform upper error over *all* pieces. A finite witness suffices
for a lower bound on any fixed rank, even when lengths coincide. -/

namespace FerayConjugatePowerWord.Mixture

open Filter
open scoped Classical Topology
noncomputable section

/-- Draw an integer in `1,…,r` if the remainder is nonempty, and zero otherwise. -/
def cutSize (r : ℕ) (x : ℝ) := min r (⌊x * r⌋₊ + 1)

/-- Remaining number of letters after exposing `k` cycles. -/
def remainingLetters (N : ℕ) (u : ℕ → ℝ) : ℕ → ℕ
  | 0 => N
  | k + 1 => remainingLetters N u k - cutSize (remainingLetters N u k) (u k)

def cyclePart (N : ℕ) (u : ℕ → ℝ) (k : ℕ) :=
  cutSize (remainingLetters N u k) (u k)

def gridWeights (n : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  (cyclePart (n + 1) u k : ℝ) / (n + 1)

/-- The zero-based order statistic from the posted stick definition. -/
def rankAt (w : ℕ → ℝ) (k : ℕ) :=
  sSup {a : ℝ | 0 ≤ a ∧ ∃ I : Finset ℕ, I.card = k+1 ∧ ∀ i ∈ I, a ≤ w i}

theorem remainingLetters_le (N : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    remainingLetters N u k ≤ N - k := by
  induction k with
  | zero => simp [remainingLetters]
  | succ k ih =>
    rw [remainingLetters, cutSize]
    omega

private theorem cutSize_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    x * r ≤ cutSize r x ∧ (cutSize r x : ℝ) ≤ x * r + 1 := by
  have h : 0 ≤ x * r := mul_nonneg hx.1 (Nat.cast_nonneg _)
  unfold cutSize
  push_cast
  exact ⟨le_min (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2)
    (Nat.lt_floor_add_one _).le, (min_le_right _ _).trans
      (add_le_add_left (Nat.floor_le h) _)⟩

private theorem remainder_bounds (N : ℕ) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    let t := (N : ℝ) * ∏ i ∈ Finset.range k, (1 - u i)
    t - k ≤ remainingLetters N u k ∧ (remainingLetters N u k : ℝ) ≤ t := by
  induction k with
  | zero => simp [remainingLetters]
  | succ k ih =>
    obtain ⟨hl, hr⟩ := ih
    have hle : cutSize (remainingLetters N u k) (u k) ≤ remainingLetters N u k :=
      min_le_left _ _
    have hfactor : 0 ≤ 1 - u k := sub_nonneg.mpr (hu k).2
    obtain ⟨ha, hb⟩ := cutSize_bounds (hu k) (remainingLetters N u k)
    simp only [remainingLetters, Nat.cast_sub hle, Nat.cast_succ, Finset.prod_range_succ]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hl hfactor, mul_nonneg (Nat.cast_nonneg k) (hu k).1]
    · linarith [mul_le_mul_of_nonneg_right hr hfactor]

/-- Upper rounding costs at most one grid spacing at *every* index.
For the lower bound only the preceding `k` roundings can accumulate. -/
theorem gridWeights_bounds (n : ℕ) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    stickWeights u k - k / ((n : ℝ)+1) ≤ gridWeights n u k ∧
      gridWeights n u k ≤ stickWeights u k + 1 / ((n : ℝ)+1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨hl, hr⟩ := remainder_bounds (n + 1) hu k
  rw [Nat.cast_succ] at hl hr
  obtain ⟨ha, hb⟩ := cutSize_bounds (hu k) (remainingLetters (n + 1) u k)
  unfold stickWeights gridWeights cyclePart
  rw [le_div_iff₀ hn, div_le_iff₀ hn, sub_mul, add_mul, div_mul_cancel₀ _ hn.ne',
    div_mul_cancel₀ _ hn.ne']
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl (hu k).1,
      mul_le_of_le_one_right (Nat.cast_nonneg k) (hu k).2]
  · linarith [mul_le_mul_of_nonneg_left hr (hu k).1]

private def levels (w : ℕ → ℝ) (k : ℕ) :=
  {a : ℝ | 0 ≤ a ∧ ∃ I : Finset ℕ, I.card = k+1 ∧ ∀ i ∈ I, a ≤ w i}

private theorem levels_zero {w : ℕ → ℝ} (h : ∀ i, 0 ≤ w i) (k : ℕ) : 0 ∈ levels w k :=
  ⟨le_rfl, Finset.range (k+1), Finset.card_range _, fun i _ => h i⟩

private theorem levels_bounded {w : ℕ → ℝ} {M : ℝ} (h : ∀ i, w i ≤ M) (k : ℕ) :
    BddAbove (levels w k) := by
  refine ⟨M, ?_⟩
  rintro a ⟨_, I, hI, hi⟩
  obtain ⟨i, hmem⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  exact (hi i hmem).trans (h i)

private theorem rankAt_upper {w v : ℕ → ℝ} {δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i, w i ≤ v i + δ) (k : ℕ) : rankAt w k ≤ rankAt v k + δ := by
  have hb := levels_bounded (fun i => (hv i).2) k
  refine csSup_le (s := levels w k) ⟨0, levels_zero hw k⟩ ?_
  rintro a ⟨_, I, hc, ha⟩
  rw [← sub_le_iff_le_add]
  by_cases hp : 0 ≤ a - δ
  · exact le_csSup hb ⟨hp, I, hc, fun i hi => sub_le_iff_le_add.mpr ((ha i hi).trans (h i))⟩
  · exact (le_of_not_ge hp).trans (le_csSup hb (levels_zero (fun i => (hv i).1) _))

/-- The integer coupling converges in the product topology for every
sequence in the unit interval. No distinctness of the sticks is required. -/
theorem tendsto_grid_ranks {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => rankAt (gridWeights n u)) atTop (𝓝 (rankedSticks u)) := by
  have hv (i : ℕ) : stickWeights u i ∈ Set.Icc (0 : ℝ) 1 := by
    have hp (j : ℕ) (_ : j ∈ Finset.range i) : 0 ≤ 1 - u j := sub_nonneg.mpr (hu j).2
    have hprod (m : ℕ) : ∏ j ∈ Finset.range m, (1 - u j) ≤ 1 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ]
        exact (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hu m).2)).trans
          (by simpa using (hu m).1)
    exact ⟨mul_nonneg (hu i).1 (Finset.prod_nonneg hp),
      (mul_le_of_le_one_right (hu i).1 (hprod i)).trans (hu i).2⟩
  have hw (n i : ℕ) : 0 ≤ gridWeights n u i := by unfold gridWeights; positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1)
  have herr (a : ℝ) : Tendsto (fun n : ℕ => a / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  rw [tendsto_pi_nhds]
  intro k
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b, ⟨hb, I, hI, hi⟩, hab⟩ :=
      exists_lt_of_lt_csSup (s := levels (stickWeights u) k)
        ⟨0, levels_zero (fun i => (hv i).1) k⟩ ha
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    have he : ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, c ≤ gridWeights n u i := by
      apply (Finset.eventually_all I).mpr
      intro i h
      filter_upwards [(herr (i : ℝ)).eventually_lt_const (sub_pos.mpr hcb)] with n hn
      exact le_trans (by linarith [hi i h] : c ≤ stickWeights u i - i / ((n : ℝ) + 1))
        (gridWeights_bounds n hu i).1
    filter_upwards [he] with n hn
    have bound (i : ℕ) : gridWeights n u i ≤ 1 + 1 / ((n : ℝ) + 1) :=
      (gridWeights_bounds n hu i).2.trans (add_le_add_left (hv i).2 _)
    apply lt_of_lt_of_le hac
    by_cases hc : 0 ≤ c
    · exact le_csSup (levels_bounded bound k) ⟨hc, I, hI, hn⟩
    · exact (le_of_not_ge hc).trans (le_csSup (levels_bounded bound k) (levels_zero (hw n) k))
  · intro b hb
    filter_upwards [(herr 1).eventually_lt_const (sub_pos.mpr hb)] with n hn
    refine lt_of_le_of_lt (rankAt_upper (hw n) hv
      (fun i => (gridWeights_bounds n hu i).2) k) ?_
    rw [add_comm]
    exact lt_sub_iff_add_lt.mp hn

end
end FerayConjugatePowerWord.Mixture
