import Conjectures.OddEquationProbabilities
import Conjectures.OddEquationPolynomial

namespace OddEquation
open Finset
noncomputable section

open Filter
variable {n r : ℕ}

def ExpectedBalanced (p : Fin r → Fin n → ℝ) : Prop :=
  ∀ c, |(∑ j, p c j) - (n:ℝ)/r| ≤ 1

theorem balanced_probs (hr : 2 ≤ r) (H : Steps) {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) :
    ExpectedBalanced (probs hr H t n) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  intro c
  simp only [probs,Steps.plus,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  rw [mul_add,div_eq_inv_mul,add_sub_cancel_left,abs_mul,abs_mul,abs_inv,abs_of_nonneg (Nat.cast_nonneg r)]
  have hu := (bias_abs hr t c).trans ht
  exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hr')).trans
    ((mul_le_of_le_one_left (abs_nonneg _) hu).trans (H.sum_bound n))

theorem near_probs (hr : 2 ≤ r) (H : Steps) {t : ℝ} (ht : |t| ≤ 1) (n : ℕ)
    (c : Fin r) (j : Fin n) :
    |probs hr H t n c j - (r:ℝ)⁻¹| ≤ ∑ u, |H.h u| := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  rw [probs,Steps.plus,mul_add,mul_one,add_sub_cancel_left,abs_mul,abs_mul,abs_inv,abs_of_nonneg (Nat.cast_nonneg r)]
  have hu := (bias_abs hr t c).trans ht
  exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hr')).trans
    ((mul_le_of_le_one_left (abs_nonneg _) hu).trans (H.bounded _))

def Law.colorFreq (e : Law) (p : Fin r → Fin n → ℝ) := ∑ c, e.freq (p c)

theorem Law.probs_eq (e : Law) (hr : 2 ≤ r) (H : Steps) (t : ℝ) (hn : 0 < e.sizeCount n) :
    e.colorFreq (probs hr H t n) = (r:ℝ)⁻¹^(e.d+1) *
      (r + (e.freq (H.plus t n) + e.freq (H.plus (-t) n) - 2)) := by
  have h0 : e.freq (H.plus 0 n) = 1 := by
    rw [show H.plus 0 n = fun _ => 1 by ext;simp [Steps.plus]]
    exact div_self hn.ne'
  rw [colorFreq]
  simp_rw [show ∀ c, e.freq (probs hr H t n c) =
    (r:ℝ)⁻¹^(e.d+1)*e.freq (H.plus (bias hr t c) n) from fun _ => e.freq_mul _ _]
  rw [← mul_sum,bias_sum hr t (fun u => e.freq (H.plus u n)),h0,mul_one,mul_one]

end
end OddEquation
