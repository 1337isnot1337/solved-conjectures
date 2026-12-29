import Conjectures.BbkNonnegativeNumerators.Rounding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt

/-!
# The criterion for `a ≥ 81`

Section 5 of the written proof: the estimates of the first proof (the proof of Conjecture 5.2) imply
the hypotheses of Proposition 3 for `a ≥ 81`.
-/

namespace BbkNonnegativeNumerators

open Finset Real

/-- The residue `c = ∏ M_j / ∏ x_j` of `P a b` at `q = 1`. -/
noncomputable def mainResidue (a b : ℕ) : ℝ :=
  (∏ j ∈ Ico 1 a, (2 * b + 1 + 2 * j : ℝ)) / ∏ j ∈ Icc 1 a, (2 * j + 1 : ℝ)

/-- What Section 5 uses from the first proof, for one pair `(a, b)`: the coefficients `y(m)` are
nonnegative up to `N = (a - 1) (b - 1)`, the lower bound (8.1) holds for `y(N - t)`, `t ≤ 2`, and
Lemma 8.1 bounds the sum `Φ` of the absolute values of all residues at `ζ ≠ 1`. -/
structure FirstProofEstimates (a b : ℕ) : Prop where
  nonneg : ∀ m ≤ (a - 1) * (b - 1), 0 ≤ y a b m
  centre : ∀ t ≤ 2, 0.65 * mainResidue a b / ((a ^ 2 + 4 * a) * √a) ≤ y a b ((a - 1) * (b - 1) - t)
  residues : (∑ d ∈ Delta a, Phi a b d) / mainResidue a b ≤ (2 * a + 1) ^ 2 / (0.7 * 4 ^ a) *
    (2 * a / 3 * exp (2 * a / 3 + 2) + 14.9 / a * exp (0.9694 * a))

theorem card_Delta (a : ℕ) : (Delta a).card = a := by
  rw [Delta, card_image_of_injective _ double_injective, Nat.card_Icc, Nat.add_sub_cancel]

theorem tau_le (a : ℕ) : tau a ≤ a ^ 2 := by
  rw [tau, pow_two]
  refine (sum_le_card_nsmul _ _ a fun d _ => ?_).trans ?_
  · exact (card_filter_le _ _).trans (card_Delta a).le
  · exact Nat.mul_le_mul_right a ((card_le_card (erase_subset _ _)).trans (card_Delta a).le)

theorem mainResidue_ge {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    2 ^ (a - 1) / (2 * a + 1) ≤ mainResidue a b := by
  have h0 : (0 : ℝ) < ∏ j ∈ Ico 1 a, (2 * j + 1 : ℝ) := prod_pos fun j _ => by positivity
  rw [mainResidue, ← Ico_add_one_right_eq_Icc, prod_Ico_succ_top ha, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ h0, ← Nat.card_Ico, ← prod_const, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
  have h1 : (j : ℝ) + 1 ≤ b := by exact_mod_cast (mem_Ico.1 hj).2.trans_le hab
  linarith

theorem pow_six_le {a : ℕ} (ha : 81 ≤ a) : 12 * (a : ℝ) ^ 6 ≤ (3 / 2) ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (81 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) ^ 6 ≤ (82 / 81 * n) ^ 6 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 6
    rw [mul_pow] at h1
    rw [pow_succ (3 / 2 : ℝ), Nat.cast_succ]
    have h2 : (82 / 81 : ℝ) ^ 6 ≤ 3 / 2 := by norm_num
    nlinarith [pow_pos (show (0 : ℝ) < n by linarith) 6]

theorem exp_mul_le (a : ℕ) : exp (0.9694 * a) * (3 / 2) ^ a ≤ 4 ^ a := by
  have h1 : exp 0.9694 ≤ 8 / 3 := by
    have h2 : exp 0.9694 * exp 0.0306 = exp 1 := by
      rw [← exp_add]
      norm_num
    have h3 := add_one_le_exp (0.0306 : ℝ)
    have h4 := exp_one_lt_d9
    nlinarith [exp_pos 0.9694]
  rw [mul_comm (0.9694 : ℝ), exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) a

/-- The numerical comparison behind Section 5. -/
theorem estimate {a : ℕ} (ha : 81 ≤ a) :
    2 * ((2 * a + 1) ^ 2 / (0.7 * 4 ^ a) *
      (2 * a / 3 * exp (2 * a / 3 + 2) + 14.9 / a * exp (0.9694 * a))) +
      a ^ 2 * ((2 * a + 1) / 2 ^ (a - 1)) ≤ 0.65 / ((a ^ 2 + 4 * a) * √a) := by
  have ha' : (81 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  set w : ℝ := (3 / 2) ^ a with hw
  have hw0 : 0 < w := by positivity
  have h6 : 12 * (a : ℝ) ^ 6 ≤ w := pow_six_le ha
  have hE := exp_mul_le a
  set E := exp (0.9694 * a)
  have hE0 : 0 < E := exp_pos _
  have h1 : exp (2 * a / 3 + 2) ≤ E := exp_le_exp.2 (by linarith)
  have h2 : 2 * a / 3 * exp (2 * a / 3 + 2) + 14.9 / a * E ≤ a * E := by
    have h3 : 14.9 / (a : ℝ) ≤ 1 := by
      rw [div_le_one ha0]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * a / 3 by positivity)]
  have h4 : (2 * a + 1 : ℝ) ^ 2 / (0.7 * 4 ^ a) * (a * E) ≤ 6 * a ^ 3 / w := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hw0]
    have h5 : (2 * a + 1 : ℝ) ^ 2 ≤ 4.2 * a ^ 2 := by nlinarith
    calc (2 * a + 1 : ℝ) ^ 2 * ((a : ℝ) * E) * w = (2 * a + 1 : ℝ) ^ 2 * a * (E * w) := by ring
      _ ≤ 4.2 * (a : ℝ) ^ 2 * a * 4 ^ a := by gcongr
      _ = 6 * (a : ℝ) ^ 3 * (0.7 * 4 ^ a) := by ring
  have h7 : (a : ℝ) ^ 2 * ((2 * a + 1) / 2 ^ (a - 1)) ≤ 6 * a ^ 3 / w := by
    have h8 : w ≤ 2 * 2 ^ (a - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hw0]
    calc (a : ℝ) ^ 2 * (2 * a + 1) * w ≤ a ^ 2 * (3 * a) * (2 * 2 ^ (a - 1)) := by
          gcongr
          linarith
      _ = _ := by ring
  have h9 : 6 * (a : ℝ) ^ 3 / w ≤ 1 / (2 * a ^ 3) := by
    rw [div_le_div_iff₀ hw0 (by positivity)]
    linarith
  have h10 : √a ≤ a / 9 := by
    rw [sqrt_le_left (by positivity)]
    nlinarith
  have h11 : 3 / (2 * (a : ℝ) ^ 3) ≤ 0.65 / ((a ^ 2 + 4 * a) * √a) := by
    have h12 : (a ^ 2 + 4 * a) * √a ≤ 1.1 * a ^ 2 * (a / 9) :=
      mul_le_mul (by nlinarith) h10 (sqrt_nonneg _) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos ha0 3]
  have h13 := mul_le_mul_of_nonneg_left h2
    (show (0 : ℝ) ≤ (2 * a + 1) ^ 2 / (0.7 * 4 ^ a) by positivity)
  have h14 : 3 / (2 * (a : ℝ) ^ 3) = 3 * (1 / (2 * a ^ 3)) := by ring
  linarith

/-- **Section 5**: for `a ≥ 81` the estimates of the first proof imply that `P a b` is split. -/
theorem split_of_firstProofEstimates {a b : ℕ} (ha : 81 ≤ a) (hab : a < b)
    (h : FirstProofEstimates a b) : Split a (P a b) := by
  have hN : 2 ≤ (a - 1) * (b - 1) :=
    (show 2 ≤ 80 * 81 by norm_num).trans (Nat.mul_le_mul (by omega) (by omega))
  refine proposition_3 (by omega) (by omega) hN h.nonneg fun t ht => ?_
  refine le_trans ?_ (h.centre t ht)
  set c := mainResidue a b
  have hc := mainResidue_ge (show 1 ≤ a by omega) hab.le
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h1 : ∑ d ∈ (Delta a).erase 3, Phi a b d ≤ ∑ d ∈ Delta a, Phi a b d :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun d _ _ =>
      sum_nonneg fun _ _ => norm_nonneg _
  have h2 := (div_le_iff₀ hc0).1 h.residues
  have h3 : (tau a : ℝ) ≤ a ^ 2 * ((2 * a + 1) / 2 ^ (a - 1)) * c := by
    have h4 : (tau a : ℝ) ≤ a ^ 2 := by exact_mod_cast tau_le a
    have h5 : 1 ≤ (2 * a + 1) / 2 ^ (a - 1) * c := by
      calc (1 : ℝ) = (2 * a + 1) / 2 ^ (a - 1) * (2 ^ (a - 1) / (2 * a + 1)) := by field_simp
        _ ≤ _ := by gcongr
    rw [mul_assoc]
    nlinarith [sq_nonneg (a : ℝ)]
  have h6 := mul_le_mul_of_nonneg_right (estimate ha) hc0.le
  rw [mul_div_right_comm]
  linarith

end BbkNonnegativeNumerators
