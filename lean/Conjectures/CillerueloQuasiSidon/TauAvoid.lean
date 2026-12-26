import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Choosing the numbers `τ` at a transition (joins.md, "Choosing shifts")

At a change of stage the older summand sends one number `τ ∈ [1/4, 1/2]`, which must avoid
closed intervals around the values already chosen for conflicting earlier inputs.

* `exists_avoid`: a closed interval `[a, b]` is not covered by finitely many closed intervals
  (with nonnegative radii) of total length less than `b - a`.
* `exists_tau`: inputs numbered `0, …, n-1`, a conflict relation and nonnegative radii. If, for
  every input, the earlier conflicting inputs have radii of total less than `1/8` (total length
  less than `1/4`), there are values `τ i ∈ [1/4, 1/2]` with `|τ i - τ j| > ρ j` for every input `i` and
  every earlier conflicting input `j`.
* `avoid_budget`: the total length to be avoided in joins.md,
  `2·10^{-8} ∑_{⌈W/2⌉ ≤ m < W} 100 (4^m / 2^W + W) 2^{-m}`, is less than `1/4`, for every `W`.

The bound on the number of conflicting inputs comes from the random choice of shifts in joins.md
(`exists_shifts`, in `RandomShifts`); `TauChoice` proves the choice of `τ` with that bound as a
hypothesis.
-/

open MeasureTheory Set Finset

namespace CillerueloQuasiSidon

/-- A closed interval is not covered by finitely many closed intervals with nonnegative radii and
smaller total length. -/
theorem exists_avoid {ι : Type*} (s : Finset ι) (c ρ : ι → ℝ) {a b : ℝ}
    (hρ : ∀ k ∈ s, 0 ≤ ρ k) (h : ∑ k ∈ s, 2 * ρ k < b - a) :
    ∃ t ∈ Icc a b, ∀ k ∈ s, ρ k < |t - c k| := by
  by_contra hcon
  push Not at hcon
  have hsub : Icc a b ⊆ ⋃ k ∈ s, Icc (c k - ρ k) (c k + ρ k) := by
    intro t ht
    obtain ⟨k, hk, hle⟩ := hcon t ht
    rw [Set.mem_iUnion₂]
    refine ⟨k, hk, ?_⟩
    rw [abs_le] at hle
    constructor <;> linarith [hle.1, hle.2]
  have hm := (measure_mono (μ := volume) hsub).trans
    (measure_biUnion_finset_le s fun k => Icc (c k - ρ k) (c k + ρ k))
  simp only [Real.volume_Icc] at hm
  have e : ∀ k ∈ s, c k + ρ k - (c k - ρ k) = 2 * ρ k := fun k _ => by ring
  rw [Finset.sum_congr rfl fun k hk => by rw [e k hk],
    ← ENNReal.ofReal_sum_of_nonneg (fun k hk => by linarith [hρ k hk]),
    ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k hk => by linarith [hρ k hk])] at hm
  linarith

/-- **Greedy choice of `τ`.** Inputs `0, …, n-1` are processed in increasing order. If the earlier
inputs conflicting with any given input have radii of total less than `1/8`, there are values
`τ i ∈ [1/4, 1/2]` such that `|τ i - τ j| > ρ j` whenever `j < i < n` and `j` conflicts with
`i`. -/
theorem exists_tau (n : ℕ) (conf : ℕ → ℕ → Prop) [DecidableRel conf] (ρ : ℕ → ℝ)
    (hρ : ∀ j, 0 ≤ ρ j)
    (hsum : ∀ i < n, ∑ j ∈ (range i).filter (conf i), ρ j < 1 / 8) :
    ∃ τ : ℕ → ℝ, (∀ i < n, 1 / 4 ≤ τ i ∧ τ i ≤ 1 / 2) ∧
      ∀ i < n, ∀ j < i, conf i j → ρ j < |τ i - τ j| := by
  induction n with
  | zero => exact ⟨fun _ => 1 / 4, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨τ, hb, hc⟩ := ih (fun i hi => hsum i (by omega))
    have h2 : ∑ j ∈ (range n).filter (conf n), 2 * ρ j < 1 / 2 - 1 / 4 := by
      rw [← Finset.mul_sum]; linarith [hsum n (by omega)]
    obtain ⟨t, ht, hta⟩ := exists_avoid ((range n).filter (conf n)) τ ρ (fun j _ => hρ j) h2
    refine ⟨Function.update τ n t, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Function.update_of_ne (by omega)]; exact hb i h
      · rw [Function.update_self]; exact ht
    · rw [Function.update_of_ne (show j ≠ n by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Function.update_of_ne (by omega)]; exact hc i h j hj hij
      · rw [Function.update_self]
        exact hta j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hij⟩)

lemma geom_tail (h W : ℕ) : ∑ m ∈ Ico h W, (1 / 2 : ℝ) ^ m ≤ 2 * (1 / 2) ^ h := by
  induction W with
  | zero => simp
  | succ W ih =>
    rcases le_or_gt h W with hw | hw
    · rw [Finset.sum_Ico_succ_top hw]
      -- closed form
      have hc : ∀ W, h ≤ W → ∑ m ∈ Ico h W, (1 / 2 : ℝ) ^ m = 2 * (1 / 2) ^ h - 2 * (1 / 2) ^ W := by
        intro W hW
        induction W, hW using Nat.le_induction with
        | base => simp
        | succ W hW ihW => rw [Finset.sum_Ico_succ_top hW, ihW, pow_succ]; ring
      rw [hc W hw]
      have : (0 : ℝ) ≤ (1 / 2) ^ W := by positivity
      linarith
    · rw [Finset.Ico_eq_empty (by omega)]; simp

/-- **The budget of joins.md.** For every `W`, with `K = 2^W`,
`2·10^{-8} ∑_{⌈W/2⌉ ≤ m < W} 100 (4^m / K + W) 2^{-m} < 1/4`. Here `⌈W/2⌉ = (W + 1) / 2`. -/
theorem avoid_budget (W : ℕ) :
    2 / 10 ^ 8 * ∑ m ∈ Ico ((W + 1) / 2) W,
      100 * ((4 : ℝ) ^ m / 2 ^ W + W) * (1 / 2) ^ m < 1 / 4 := by
  set h := (W + 1) / 2
  have e : ∀ m, 100 * ((4 : ℝ) ^ m / 2 ^ W + W) * (1 / 2) ^ m =
      100 * ((2 : ℝ) ^ m / 2 ^ W) + 100 * W * (1 / 2) ^ m := by
    intro m
    have : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    rw [this, one_div_pow]; field_simp
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ m ∈ Ico h W, (2 : ℝ) ^ m / 2 ^ W ≤ 1 := by
    rw [← Finset.sum_div, div_le_one (by positivity)]
    calc ∑ m ∈ Ico h W, (2 : ℝ) ^ m ≤ ∑ m ∈ range W, (2 : ℝ) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
            simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega)
            (fun _ _ _ => by positivity)
      _ ≤ 2 ^ W := by
          have := geom_sum_mul_add (1 : ℝ) W
          norm_num at this; linarith
  have h2 : (W : ℝ) * ∑ m ∈ Ico h W, (1 / 2 : ℝ) ^ m ≤ 4 := by
    have hg := geom_tail h W
    have hW : (W : ℝ) ≤ 2 * h := by
      have : W ≤ 2 * h := by omega
      exact_mod_cast this
    have hh : (h : ℝ) * (1 / 2) ^ h ≤ 1 := by
      rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
      exact_mod_cast (Nat.lt_two_pow_self).le
    have h0 : (0 : ℝ) ≤ ∑ m ∈ Ico h W, (1 / 2 : ℝ) ^ m := Finset.sum_nonneg fun _ _ => by positivity
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    calc (W : ℝ) * ∑ m ∈ Ico h W, (1 / 2 : ℝ) ^ m ≤ (2 * h) * (2 * (1 / 2) ^ h) :=
          mul_le_mul hW hg h0 (by positivity)
      _ = 4 * (h * (1 / 2) ^ h) := by ring
      _ ≤ 4 := by linarith
  have h0 : (0 : ℝ) ≤ ∑ m ∈ Ico h W, (2 : ℝ) ^ m / 2 ^ W := Finset.sum_nonneg fun _ _ => by positivity
  nlinarith

end CillerueloQuasiSidon
