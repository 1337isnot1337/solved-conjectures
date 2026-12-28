import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison sequences

This file contains the inequality of Karamata type for square roots, the basic comparison sequence
and the tent functions. `Scales.lean` combines them into a comparison sequence that gains a constant
on every scale `4 ^ j`.

The written proof uses a smooth comparison function. Here the comparison sequence is
`1 / ((l + 1) * (l + 2))` plus the differences of one tent function for every scale.
Indices start at `0`.
-/

namespace OneCrossSetPairs

open Finset

/-- Summation by parts: nonpositive tails and nonnegative nondecreasing multipliers. -/
lemma sum_mul_nonpos (N : ℕ) (c d : ℕ → ℝ) (hc0 : ∀ l < N, 0 ≤ c l)
    (hc : ∀ l, l + 1 < N → c l ≤ c (l + 1)) (hd : ∀ k ≤ N, ∑ l ∈ Ico k N, d l ≤ 0) :
    ∑ l ∈ range N, c l * d l ≤ 0 := by
  have key : ∀ j k, k + j = N → 0 < j →
      ∑ l ∈ Ico k N, c l * d l ≤ c k * ∑ l ∈ Ico k N, d l := by
    intro j
    induction j with
    | zero => intro k _ h; omega
    | succ j ih =>
      intro k hk _
      have hkN : k < N := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hkN, Finset.sum_eq_sum_Ico_succ_bot hkN, mul_add]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have : k + 1 = N := by omega
        simp [this]
      · have h1 := ih (k + 1) (by omega) hj
        have h2 := mul_le_mul_of_nonpos_right (hc k (by omega)) (hd (k + 1) (by omega))
        linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [Finset.range_eq_Ico]
    exact (key N 0 (by omega) hN).trans
      (mul_nonpos_of_nonneg_of_nonpos (hc0 0 hN) (hd 0 (by omega)))

/-- An inequality of Karamata type for the square root. Only `w` has to be nonincreasing. -/
lemma sum_sqrt_le (N M : ℕ) (hMN : M ≤ N) (w u : ℕ → ℝ) (hw : ∀ l < N, 0 < w l)
    (hanti : ∀ l, l + 1 < N → w (l + 1) ≤ w l) (hu : ∀ l, 0 ≤ u l)
    (h : ∀ k < M, ∑ l ∈ Ico k M, u l ≤ ∑ l ∈ Ico k N, w l) :
    ∑ l ∈ range M, √(u l) ≤ ∑ l ∈ range N, √(w l) := by
  let v : ℕ → ℝ := fun l => if l < M then u l else 0
  have hv : ∀ k, ∑ l ∈ Ico k N, v l = ∑ l ∈ Ico k M, u l := by
    intro k
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [mem_filter, mem_Ico]
    omega
  have hvs : ∑ l ∈ range N, √(v l) = ∑ l ∈ range M, √(u l) := by
    have : ∀ l, √(v l) = if l < M then √(u l) else 0 := by
      intro l
      simp only [v]
      split_ifs <;> simp
    simp only [this]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [mem_filter, mem_range]
    omega
  have hpos : ∀ l < N, 0 < √(w l) := fun l hl => Real.sqrt_pos.2 (hw l hl)
  have h1 := sum_mul_nonpos N (fun l => 1 / (2 * √(w l))) (fun l => v l - w l)
    (fun l hl => by have := hpos l hl; positivity)
    (fun l hl => by
      have := hpos (l + 1) hl
      have h2 := Real.sqrt_le_sqrt (hanti l hl)
      gcongr)
    (fun k _ => by
      rw [Finset.sum_sub_distrib, hv]
      rcases lt_or_ge k M with hk | hk
      · linarith [h k hk]
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, zero_sub, neg_nonpos]
        exact Finset.sum_nonneg fun l hl => (hw l (Finset.mem_Ico.1 hl).2).le)
  have h2 : ∑ l ∈ range N, (√(v l) - √(w l)) ≤
      ∑ l ∈ range N, 1 / (2 * √(w l)) * (v l - w l) := by
    refine Finset.sum_le_sum fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    have h3 := hpos l hl
    have h4 : 0 ≤ v l := by
      simp only [v]
      split_ifs
      · exact hu l
      · exact le_rfl
    have h5 := Real.sq_sqrt h4
    have h6 := Real.sq_sqrt (hw l hl).le
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(v l) - √(w l))]
  rw [Finset.sum_sub_distrib, hvs] at h2
  linarith

/-- The basic comparison sequence. -/
noncomputable def base (l : ℕ) : ℝ := 1 / (((l : ℝ) + 1) * (l + 2))

lemma base_pos (l : ℕ) : 0 < base l := by unfold base; positivity

lemma base_eq (l : ℕ) : base l = 1 / ((l : ℝ) + 1) - 1 / (((l + 1 : ℕ) : ℝ) + 1) := by
  unfold base
  push_cast
  field_simp
  ring

lemma sum_Ico_telescope (h : ℕ → ℝ) {k M : ℕ} (hk : k ≤ M) :
    ∑ l ∈ Ico k M, (h l - h (l + 1)) = h k - h M := by
  have := Finset.sum_Ico_sub h hk
  have h2 : ∑ l ∈ Ico k M, (h l - h (l + 1)) = -∑ l ∈ Ico k M, (h (l + 1) - h l) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, this]
  ring

lemma sum_base {k M : ℕ} (hk : k ≤ M) :
    ∑ l ∈ Ico k M, base l = 1 / ((k : ℝ) + 1) - 1 / ((M : ℝ) + 1) := by
  simp only [base_eq]
  exact sum_Ico_telescope (fun l => 1 / ((l : ℝ) + 1)) hk

/-- The tent of height `s * n` with centre `a + n` and half width `n`. -/
noncomputable def tent (s : ℝ) (a n l : ℕ) : ℝ :=
  s * max 0 ((n : ℝ) - |(l : ℝ) - (a + n)|)

lemma tent_le {s : ℝ} (hs : 0 ≤ s) (a n l : ℕ) : tent s a n l ≤ s * n :=
  mul_le_mul_of_nonneg_left
    (max_le (Nat.cast_nonneg n) (by linarith [abs_nonneg ((l : ℝ) - (a + n))])) hs

lemma tent_left {s : ℝ} {a n l : ℕ} (h : l ≤ a) : tent s a n l = 0 := by
  have h' : (l : ℝ) ≤ a := by exact_mod_cast h
  unfold tent
  rw [max_eq_left, mul_zero]
  linarith [neg_abs_le ((l : ℝ) - (a + n))]

lemma tent_right {s : ℝ} {a n l : ℕ} (h : a + 2 * n ≤ l) : tent s a n l = 0 := by
  have h' : (a : ℝ) + 2 * n ≤ l := by exact_mod_cast h
  unfold tent
  rw [max_eq_left, mul_zero]
  linarith [le_abs_self ((l : ℝ) - (a + n))]

lemma tent_up {s : ℝ} {a n j : ℕ} (h : j ≤ n) : tent s a n (a + j) = s * j := by
  have h' : (j : ℝ) ≤ n := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold tent
  push_cast
  rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  ring

lemma tent_down {s : ℝ} {a n j : ℕ} (h : j ≤ n) : tent s a n (a + n + j) = s * (n - j) := by
  have h' : (j : ℝ) ≤ n := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold tent
  push_cast
  rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  ring

/-- The change of the comparison sequence that the tent causes. -/
noncomputable def bump (s : ℝ) (a n l : ℕ) : ℝ := tent s a n l - tent s a n (l + 1)

lemma bump_outside {s : ℝ} {a n l : ℕ} (h : l < a ∨ a + 2 * n ≤ l) : bump s a n l = 0 := by
  unfold bump
  rcases h with h | h
  · rw [tent_left (by omega), tent_left (by omega), sub_zero]
  · rw [tent_right h, tent_right (by omega), sub_zero]

lemma bump_up {s : ℝ} {a n j : ℕ} (h : j < n) : bump s a n (a + j) = -s := by
  unfold bump
  rw [add_assoc, tent_up h.le, tent_up h]
  push_cast
  ring

lemma bump_down {s : ℝ} {a n j : ℕ} (h : j < n) : bump s a n (a + n + j) = s := by
  unfold bump
  rw [add_assoc (a + n), tent_down h.le, tent_down h]
  push_cast
  ring

/-- `root l` is the reciprocal of the square root of `base l`. -/
noncomputable def root (l : ℕ) : ℝ := √(((l : ℝ) + 1) * (l + 2))

lemma root_pos (l : ℕ) : 0 < root l := Real.sqrt_pos.2 (by positivity)

lemma root_sq (l : ℕ) : root l ^ 2 = ((l : ℝ) + 1) * (l + 2) := Real.sq_sqrt (by positivity)

lemma root_le (l : ℕ) : root l ≤ l + 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [root_sq]
  nlinarith

lemma root_le' (l : ℕ) : root l ≤ l + 3 / 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [root_sq]
  nlinarith

lemma root_add (l n : ℕ) : root l + n ≤ root (l + n) := by
  apply le_of_sq_le_sq _ (root_pos _).le
  have h1 := root_le' l
  have h2 := root_sq l
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [root_sq]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

lemma sqrt_base (l : ℕ) : √(base l) = 1 / root l := by
  unfold base root
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one]

/-- A second order lower bound for the square root near `base l`. -/
lemma sqrt_base_add (l : ℕ) (p : ℝ) (hp : 0 ≤ base l + p) :
    √(base l) + p * root l / 2 - p ^ 2 * root l ^ 3 / 2 ≤ √(base l + p) := by
  have hr := root_pos l
  have hb : base l = 1 / root l ^ 2 := by rw [root_sq]; rfl
  rw [sqrt_base]
  have hy : -1 ≤ p * root l ^ 2 := by
    rw [hb] at hp
    have : 0 ≤ (1 / root l ^ 2 + p) * root l ^ 2 := by positivity
    have e : (1 / root l ^ 2 + p) * root l ^ 2 = 1 + p * root l ^ 2 := by field_simp
    linarith
  set y := p * root l ^ 2 with hydef
  have e1 : 1 / root l + p * root l / 2 - p ^ 2 * root l ^ 3 / 2 =
      (1 + y / 2 - y ^ 2 / 2) / root l := by
    rw [hydef]; field_simp
  have e2 : base l + p = (1 + y) / root l ^ 2 := by rw [hb, hydef]; field_simp
  rw [e1, e2, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hr.le]
  gcongr
  by_cases hneg : 1 + y / 2 - y ^ 2 / 2 ≤ 0
  · exact hneg.trans (Real.sqrt_nonneg _)
  · apply Real.le_sqrt_of_sq_le
    push Not at hneg
    have h1 : 0 ≤ 1 + y := by linarith
    have h2 : y ≤ 2 := by nlinarith
    -- `1 + y - (1 + y/2 - y²/2)² = y² (1 + y) (3 - y) / 4`
    have e : 1 + y - (1 + y / 2 - y ^ 2 / 2) ^ 2 = y ^ 2 * ((1 + y) * (3 - y)) / 4 := by ring
    have h3 : 0 ≤ y ^ 2 * ((1 + y) * (3 - y)) / 4 := by
      have : 0 ≤ (1 + y) * (3 - y) := mul_nonneg h1 (by linarith)
      positivity
    linarith

end OneCrossSetPairs
