import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Erdős 288: reciprocal sums of intervals and a `p`-adic obstruction

`recipSum a b` is the sum of `1/j` over the integer interval `[a, b]`.  The basic
obstruction used throughout the written application is: if a prime `p` divides one
denominator `j₀` to a strictly larger power than every other denominator, and `p` does
not divide the weight of `j₀`, then the weighted reciprocal sum is not an integer.
-/

namespace Erdos288HarmonicIntervals

open Finset

/-- The reciprocal sum `∑_{j=a}^{b} 1/j` of the interval `[a, b]` (empty if `b < a`). -/
def recipSum (a b : ℕ) : ℚ := ∑ j ∈ Icc a b, (1 / (j : ℚ))

/-- The reciprocal sum of an interval is a difference of harmonic numbers. -/
theorem recipSum_eq_harmonic_sub {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    recipSum a b = harmonic b - harmonic (a - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, b + 1 = a + n := ⟨b + 1 - a, by omega⟩
  induction n generalizing b with
  | zero =>
    have : b = a - 1 := by omega
    subst this
    simp [recipSum, Finset.Icc_eq_empty_of_lt (show a - 1 < a by omega)]
  | succ n ih =>
    have hb : b = (b - 1) + 1 := by omega
    have h1 := ih (b := b - 1) (by omega) (by omega)
    have hIcc : Icc a b = insert b (Icc a (b - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : b ∉ Icc a (b - 1) := by simp only [mem_Icc]; omega
    rw [recipSum, hIcc, sum_insert hnot, ← recipSum, h1]
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel, harmonic_succ]
    push_cast
    ring

section padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- The valuation of a summand `w / j` is at least `-v_p(j)`. -/
theorem padicValRat_term_ge (w : ℕ) {j : ℕ} (hw : w ≠ 0) (hj : j ≠ 0) :
    -(padicValNat p j : ℤ) ≤ padicValRat p ((w : ℚ) / j) := by
  rw [padicValRat.div (by exact_mod_cast hw) (by exact_mod_cast hj), padicValRat.of_nat,
    padicValRat.of_nat]
  have : (0 : ℤ) ≤ padicValNat p w := by positivity
  linarith

/-- If all denominators in `T` have valuation `< f`, the weighted sum is zero or has
valuation `> -f`. -/
theorem sum_zero_or_val_gt (f : ℕ) (w : ℕ → ℕ) (T : Finset ℕ) (hT0 : ∀ j ∈ T, j ≠ 0)
    (hT : ∀ j ∈ T, w j ≠ 0 → padicValNat p j < f) :
    (∑ j ∈ T, (w j : ℚ) / j) = 0 ∨ -(f : ℤ) < padicValRat p (∑ j ∈ T, (w j : ℚ) / j) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    rw [sum_insert hx]
    have ih := ih (fun j hj => hT0 j (mem_insert_of_mem hj))
      (fun j hj => hT j (mem_insert_of_mem hj))
    have hx0 := hT0 x (mem_insert_self x T)
    by_cases hw : w x = 0
    · simpa [hw] using ih
    have hxf := hT x (mem_insert_self x T) hw
    have hterm : -(f : ℤ) < padicValRat p ((w x : ℚ) / x) := by
      have := padicValRat_term_ge (p := p) (w x) hw hx0
      have : (padicValNat p x : ℤ) < f := by exact_mod_cast hxf
      linarith
    by_cases hsum : (w x : ℚ) / x + ∑ j ∈ T, (w j : ℚ) / j = 0
    · exact Or.inl hsum
    right
    rcases ih with h | h
    · rw [h, add_zero]; exact hterm
    · exact lt_of_lt_of_le (lt_min hterm h) (padicValRat.min_le_padicValRat_add hsum)

/-- **`p`-adic obstruction.**  Let `S` be a finite set of positive integers with weights
`w`.  Suppose `j₀ ∈ S`, `v_p(j₀) ≥ 1`, `p ∤ w j₀`, and every other `j ∈ S` has
`v_p(j) < v_p(j₀)` or weight zero.  Then `∑_{j ∈ S} w j / j` is not an integer. -/
theorem weighted_sum_not_int (w : ℕ → ℕ) (S : Finset ℕ) (hS0 : ∀ j ∈ S, j ≠ 0) {j₀ : ℕ}
    (hj₀ : j₀ ∈ S) (hv : 1 ≤ padicValNat p j₀) (hw : ¬ p ∣ w j₀)
    (hother : ∀ j ∈ S, j ≠ j₀ → w j ≠ 0 → padicValNat p j < padicValNat p j₀) (m : ℤ) :
    (∑ j ∈ S, (w j : ℚ) / j) ≠ m := by
  intro hm
  set f := padicValNat p j₀
  have hj0 : j₀ ≠ 0 := hS0 j₀ hj₀
  have hw0 : w j₀ ≠ 0 := by rintro h; exact hw (h ▸ dvd_zero p)
  have hval0 : padicValRat p ((w j₀ : ℚ) / j₀) = -(f : ℤ) := by
    rw [padicValRat.div (by exact_mod_cast hw0) (by exact_mod_cast hj0), padicValRat.of_nat,
      padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hw]
    simp [f]
  rw [← add_sum_erase S _ hj₀] at hm
  have hrest := sum_zero_or_val_gt (p := p) f w (S.erase j₀)
    (fun j hj => hS0 j (mem_of_mem_erase hj))
    (fun j hj => hother j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
  have hlt : padicValRat p (m : ℚ) < 0 := by
    have hf : (0 : ℤ) < f := by exact_mod_cast hv
    have hne0 : (w j₀ : ℚ) / j₀ ≠ 0 := by positivity
    rcases hrest with h | h
    · rw [← hm, h, add_zero, hval0]; linarith
    · have hsum0 : (w j₀ : ℚ) / j₀ + ∑ j ∈ S.erase j₀, (w j : ℚ) / j ≠ 0 := by
        have h1 : (0 : ℚ) < (w j₀ : ℚ) / j₀ := by
          have : (0 : ℚ) < w j₀ := by exact_mod_cast Nat.pos_of_ne_zero hw0
          have : (0 : ℚ) < j₀ := by exact_mod_cast Nat.pos_of_ne_zero hj0
          positivity
        have h2 : (0 : ℚ) ≤ ∑ j ∈ S.erase j₀, (w j : ℚ) / j :=
          sum_nonneg fun j _ => by positivity
        linarith
      by_cases hr0 : ∑ j ∈ S.erase j₀, (w j : ℚ) / j = 0
      · rw [← hm, hr0, add_zero, hval0]; linarith
      rw [← hm, padicValRat.add_eq_of_lt hsum0 hne0 hr0 (by rw [hval0]; exact h), hval0]
      linarith
  rw [padicValRat.of_int] at hlt
  have : (0 : ℤ) ≤ padicValInt p m := by positivity
  linarith

/-- Prime version of the obstruction: `p` divides `j₀`, not its weight, and no other
denominator of nonzero weight. -/
theorem weighted_sum_not_int_of_prime (w : ℕ → ℕ) (S : Finset ℕ) (hS0 : ∀ j ∈ S, j ≠ 0)
    {j₀ : ℕ} (hj₀ : j₀ ∈ S) (hdvd : p ∣ j₀) (hw : ¬ p ∣ w j₀)
    (hother : ∀ j ∈ S, j ≠ j₀ → w j ≠ 0 → ¬ p ∣ j) (m : ℤ) :
    (∑ j ∈ S, (w j : ℚ) / j) ≠ m := by
  have hv : 1 ≤ padicValNat p j₀ := one_le_padicValNat_of_dvd (hS0 j₀ hj₀) hdvd
  refine weighted_sum_not_int w S hS0 hj₀ hv hw (fun j hj hne hwj => ?_) m
  rw [padicValNat.eq_zero_of_not_dvd (hother j hj hne hwj)]
  omega

end padic

/-- Multiplicity of `j` in the pair of intervals `[a,b]`, `[c,d]` (0, 1 or 2). -/
def wt (a b c d j : ℕ) : ℕ :=
  (if j ∈ Icc a b then 1 else 0) + (if j ∈ Icc c d then 1 else 0)

/-- The total of a pair of intervals as a weighted reciprocal sum over any superset. -/
theorem total_eq_weighted {a b c d : ℕ} (S : Finset ℕ) (h1 : Icc a b ⊆ S) (h2 : Icc c d ⊆ S) :
    recipSum a b + recipSum c d = ∑ j ∈ S, (wt a b c d j : ℚ) / j := by
  have e : ∀ (T : Finset ℕ), T ⊆ S →
      ∑ j ∈ T, (1 / (j : ℚ)) = ∑ j ∈ S, (if j ∈ T then (1 : ℚ) else 0) / j := by
    intro T hT
    rw [← sum_subset hT (f := fun j => (if j ∈ T then (1 : ℚ) else 0) / j)
      (fun x _ hx => by simp [hx])]
    exact sum_congr rfl fun x hx => by simp [hx]
  rw [recipSum, recipSum, e _ h1, e _ h2, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [wt]
  push_cast
  split_ifs <;> ring

end Erdos288HarmonicIntervals
