import Conjectures.BrownCameronStability.Model
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Deterministic estimates: exact ratios of consecutive means and the overlap-term bounds. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset

namespace BrownCameronStability

lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  rw [Nat.choose_two_right]
  have : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
  omega

lemma choose_two_pred (h : ℕ) (hh : 1 ≤ h) : (h - 1).choose 2 + (h - 1) = h.choose 2 := by
  have h1 := two_mul_choose_two h
  have h2 := two_mul_choose_two (h - 1)
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2 ⊢
  have : (m + 1) * m = m * (m - 1) + 2 * m := by
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  omega

/-- `binom(n,h-1) (n-h+1) = binom(n,h) h`. -/
lemma choose_pred_mul (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) :
    n.choose (h - 1) * (n - h + 1) = n.choose h * h := by
  have := Nat.choose_succ_right_eq n (h - 1)
  rw [Nat.sub_add_cancel hh] at this
  rw [this]; congr 1; omega

/-- Exact ratio of consecutive means. -/
lemma mu_ratio (n h : ℕ) (q : ℝ) (hh : 1 ≤ h) (hn : h ≤ n) :
    mu n (h - 1) q * q ^ (h - 1) * ((n : ℝ) - h + 1) = mu n h q * h := by
  unfold mu
  have h1 : ((n.choose (h - 1) : ℕ) : ℝ) * ((n : ℝ) - h + 1) = (n.choose h : ℝ) * h := by
    have := choose_pred_mul n h hh hn
    have h2 : ((n - h + 1 : ℕ) : ℝ) = (n : ℝ) - h + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hn]; simp
    rw [← h2]; exact_mod_cast this
  rw [← choose_two_pred h hh, pow_add]
  linear_combination q ^ (h - 1).choose 2 * q ^ (h - 1) * h1

/-- Removing a vertex: `μ_k(n) (n-k) = μ_k(n-1) n`. -/
lemma mu_pred_n (n k : ℕ) (q : ℝ) (hk : k < n) :
    mu n k q * ((n : ℝ) - k) = mu (n - 1) k q * n := by
  unfold mu
  have := Nat.choose_mul_succ_eq (n - 1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at this
  have h2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hk.le]
  have h3 : ((n.choose k * (n - k) : ℕ) : ℝ) = (((n - 1).choose k * n : ℕ) : ℝ) := by
    rw [this]
  push_cast at h3
  rw [h2] at h3
  linear_combination q ^ k.choose 2 * h3

/-- `binom(n,h-i) (n-h+1)^i ≤ binom(n,h) h^i`. -/
lemma choose_sub_mul_le (n h : ℕ) (hn : h ≤ n) :
    ∀ i, i ≤ h → n.choose (h - i) * (n - h + 1) ^ i ≤ n.choose h * h ^ i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    set m := h - i with hm
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := by omega
    have hsub : h - (i + 1) = m - 1 := by omega
    rw [hsub, pow_succ, ← mul_assoc]
    have key := choose_pred_mul n m hm1 hmn
    calc n.choose (m - 1) * (n - h + 1) ^ i * (n - h + 1)
        = (n.choose (m - 1) * (n - h + 1)) * (n - h + 1) ^ i := by ring
      _ ≤ (n.choose (m - 1) * (n - m + 1)) * (n - h + 1) ^ i := by
          gcongr; omega
      _ = (n.choose m * m) * (n - h + 1) ^ i := by rw [key]
      _ ≤ (n.choose m * h) * (n - h + 1) ^ i := by gcongr; omega
      _ = h * (n.choose m * (n - h + 1) ^ i) := by ring
      _ ≤ h * (n.choose h * h ^ i) := by gcongr
      _ = n.choose h * h ^ (i + 1) := by ring

variable {ρ : ℝ}

/-- Small overlaps. -/
lemma term_small (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (n h i : ℕ) (hi2 : 2 ≤ i) (hih : i ≤ h)
    (hhn : h ≤ n) (hsmall : 2 * (i - 1) ≤ h) :
    (n.choose h : ℝ) * (h.choose i : ℝ) * (n.choose (h - i) : ℝ) *
      (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) ≤
    mu n h (ρ ^ 4) ^ 2 * ((h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1))) ^ i := by
  have hnh : (0 : ℝ) < (n : ℝ) - h + 1 := by
    have : (h : ℝ) ≤ n := by exact_mod_cast hhn
    linarith
  have hpos : 0 < (ρ ^ h * ((n : ℝ) - h + 1)) ^ i := by positivity
  rw [div_pow, mul_div_assoc', le_div_iff₀ hpos]
  -- exponent comparison
  have hci : i.choose 2 ≤ h.choose 2 := Nat.choose_le_choose 2 hih
  have hexp : 8 * h.choose 2 ≤ 4 * (2 * h.choose 2 - i.choose 2) + i * h := by
    have h1 := two_mul_choose_two i
    have h2 : i * (2 * (i - 1)) ≤ i * h := Nat.mul_le_mul_left i hsmall
    have h3 : i * (2 * (i - 1)) = 2 * (i * (i - 1)) := by ring
    omega
  have hq : (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) * (ρ ^ h) ^ i ≤ (ρ ^ 4) ^ (2 * h.choose 2) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hρ0.le hρ1 (by rw [mul_comm h i]; linarith)
  -- binomial comparisons
  have hb1 : (h.choose i : ℝ) ≤ (h : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow h i
  have hb2 : (n.choose (h - i) : ℝ) * ((n : ℝ) - h + 1) ^ i ≤ (n.choose h : ℝ) * (h : ℝ) ^ i := by
    have := choose_sub_mul_le n h hhn i hih
    have hc : ((n - h + 1 : ℕ) : ℝ) = (n : ℝ) - h + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hhn]; simp
    rw [← hc]; exact_mod_cast this
  unfold mu
  have e1 : (↑(n.choose h) * ↑(h.choose i) * ↑(n.choose (h - i)) * (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2)) *
      (ρ ^ h * ((n : ℝ) - h + 1)) ^ i =
      (n.choose h : ℝ) * (h.choose i : ℝ) * ((n.choose (h - i) : ℝ) * ((n : ℝ) - h + 1) ^ i) *
      ((ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) * (ρ ^ h) ^ i) := by rw [mul_pow]; ring
  have e2 : ((n.choose h : ℝ) * (ρ ^ 4) ^ h.choose 2) ^ 2 * ((h : ℝ) ^ 2) ^ i =
      (n.choose h : ℝ) * (h : ℝ) ^ i * ((n.choose h : ℝ) * (h : ℝ) ^ i) * (ρ ^ 4) ^ (2 * h.choose 2) := by
    rw [pow_mul (ρ ^ 4) 2, ← pow_mul (h : ℝ) 2 i, mul_comm 2 i, pow_mul]; ring
  rw [e1, e2]
  have hnn : 0 ≤ (n.choose h : ℝ) := by positivity
  have hcn : 0 ≤ (n.choose (h - i) : ℝ) * ((n : ℝ) - h + 1) ^ i := by positivity
  have hqn : 0 ≤ (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) * (ρ ^ h) ^ i := by positivity
  calc (n.choose h : ℝ) * (h.choose i : ℝ) * ((n.choose (h - i) : ℝ) * ((n : ℝ) - h + 1) ^ i) *
      ((ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) * (ρ ^ h) ^ i)
      ≤ (n.choose h : ℝ) * (h : ℝ) ^ i * ((n.choose h : ℝ) * (h : ℝ) ^ i) *
        (ρ ^ 4) ^ (2 * h.choose 2) := by
        apply mul_le_mul _ hq hqn (by positivity)
        apply mul_le_mul _ hb2 hcn (by positivity)
        exact mul_le_mul_of_nonneg_left hb1 hnn

/-- Large overlaps (`i = h - t`, `2t ≤ h`). -/
lemma term_large (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (n h t : ℕ) (hth : 2 * t ≤ h) :
    (n.choose h : ℝ) * (h.choose (h - t) : ℝ) * (n.choose (h - (h - t)) : ℝ) *
      (ρ ^ 4) ^ (2 * h.choose 2 - (h - t).choose 2) ≤
    mu n h (ρ ^ 4) * ((h : ℝ) * n * ρ ^ (3 * h - 2)) ^ t := by
  have hht : h - (h - t) = t := by omega
  rw [hht, Nat.choose_symm (by omega)]
  have hci : (h - t).choose 2 ≤ h.choose 2 := Nat.choose_le_choose 2 (by omega)
  have hsplit : 2 * h.choose 2 - (h - t).choose 2 = h.choose 2 + (h.choose 2 - (h - t).choose 2) := by
    omega
  rw [hsplit, pow_add]
  have hexp : (3 * h - 2) * t ≤ 4 * (h.choose 2 - (h - t).choose 2) := by
    have h1 := two_mul_choose_two h
    have h2 := two_mul_choose_two (h - t)
    zify [hci, (show 2 ≤ 3 * h ∨ True from Or.inr trivial)] at h1 h2 ⊢
    rcases Nat.eq_zero_or_pos h with hh | hh
    · subst hh; simp at hth; subst hth; simp
    · have ht1 : t ≤ h := by omega
      push_cast [Nat.sub_le_iff_le_add, Nat.cast_sub (show 2 ≤ 3 * h by omega),
        Nat.cast_sub (show 1 ≤ h by omega), Nat.cast_sub ht1] at h1 h2 ⊢
      rcases Nat.eq_zero_or_pos (h - t) with h0 | h0
      · omega
      · push_cast [Nat.cast_sub (show 1 ≤ h - t by omega), Nat.cast_sub ht1] at h2
        have hth' : (2 * t : ℤ) ≤ h := by exact_mod_cast hth
        nlinarith
  have hq : (ρ ^ 4) ^ (h.choose 2 - (h - t).choose 2) ≤ (ρ ^ (3 * h - 2)) ^ t := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one hρ0.le hρ1 (by linarith [hexp])
  have hb1 : (h.choose t : ℝ) ≤ (h : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow h t
  have hb2 : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
  unfold mu
  rw [mul_pow, mul_pow]
  have : (n.choose h : ℝ) * (h.choose t : ℝ) * (n.choose t : ℝ) *
      ((ρ ^ 4) ^ h.choose 2 * (ρ ^ 4) ^ (h.choose 2 - (h - t).choose 2)) =
      ((n.choose h : ℝ) * (ρ ^ 4) ^ h.choose 2) * ((h.choose t : ℝ) * (n.choose t : ℝ) *
        (ρ ^ 4) ^ (h.choose 2 - (h - t).choose 2)) := by ring
  rw [this]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul _ hq (by positivity) (by positivity)
  exact mul_le_mul hb1 hb2 (by positivity) (by positivity)

/-- Simplified overlap bound. -/
theorem D_le_simple (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (n h : ℕ) (hhn : h ≤ n) {A B : ℝ}
    (hA : (h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1)) ≤ A) (hA1 : A ≤ 1)
    (hB : (h : ℝ) * n * ρ ^ (3 * h - 2) ≤ B) (hB1 : B ≤ 1) :
    D (1 - ρ ^ 4) n h ≤ h * (mu n h (ρ ^ 4) ^ 2 * A ^ 2 + mu n h (ρ ^ 4) * B) := by
  have hq0 : (0 : ℝ) ≤ 1 - ρ ^ 4 := by
    have : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ0.le hρ1
    linarith
  have hq1 : 1 - ρ ^ 4 ≤ 1 := by have : 0 ≤ ρ ^ 4 := by positivity
                                 linarith
  have hD := D_le hq0 hq1 h (n := n)
  rw [sub_sub_cancel] at hD
  have hnh : (0 : ℝ) < (n : ℝ) - h + 1 := by
    have : (h : ℝ) ≤ n := by exact_mod_cast hhn
    linarith
  have ha0 : 0 ≤ (h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1)) := by positivity
  have hA0 : 0 ≤ A := ha0.trans hA
  have hb0 : 0 ≤ (h : ℝ) * n * ρ ^ (3 * h - 2) := by positivity
  have hB0 : 0 ≤ B := hb0.trans hB
  have hmu0 : 0 ≤ mu n h (ρ ^ 4) := by unfold mu; positivity
  refine le_trans hD ?_
  have hterm : ∀ i ∈ Finset.Icc 2 (h - 1), (n.choose h : ℝ) * (h.choose i : ℝ) *
      (n.choose (h - i) : ℝ) * (ρ ^ 4) ^ (2 * h.choose 2 - i.choose 2) ≤
      mu n h (ρ ^ 4) ^ 2 * A ^ 2 + mu n h (ρ ^ 4) * B := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hs : 2 * (i - 1) ≤ h
    · have h1 := term_small hρ0 hρ1 n h i hi.1 (by omega) hhn hs
      have h2 : ((h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1))) ^ i ≤ A ^ 2 := by
        calc ((h : ℝ) ^ 2 / (ρ ^ h * ((n : ℝ) - h + 1))) ^ i ≤ A ^ i :=
              pow_le_pow_left₀ ha0 hA i
          _ ≤ A ^ 2 := pow_le_pow_of_le_one hA0 hA1 hi.1
      have h3 : 0 ≤ mu n h (ρ ^ 4) * B := mul_nonneg hmu0 hB0
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (mu n h (ρ ^ 4)))]
    · set t := h - i with ht
      have hi' : i = h - t := by omega
      have hth : 2 * t ≤ h := by omega
      have ht1 : 1 ≤ t := by omega
      have h1 := term_large hρ0 hρ1 n h t hth
      rw [← hi'] at h1
      have h2 : ((h : ℝ) * n * ρ ^ (3 * h - 2)) ^ t ≤ B := by
        calc ((h : ℝ) * n * ρ ^ (3 * h - 2)) ^ t ≤ B ^ t := pow_le_pow_left₀ hb0 hB t
          _ ≤ B ^ 1 := pow_le_pow_of_le_one hB0 hB1 ht1
          _ = B := pow_one B
      have h3 : 0 ≤ mu n h (ρ ^ 4) ^ 2 * A ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 hmu0]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : h - 1 + 1 - 2 ≤ h := by omega
  exact_mod_cast this

end BrownCameronStability
