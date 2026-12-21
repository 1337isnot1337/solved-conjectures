import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A uniform twentieth-power bound for divisor counts. -/

namespace PerturbedSquares
open Finset
noncomputable section

open Filter

lemma exponential_bound : ∃ B : ℕ, 1 ≤ B ∧ ∀ k : ℕ, (k+1)^20 ≤ B*2^k := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 20 (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  refine ⟨(N+1)^20 + 2, by omega, fun k => ?_⟩
  by_cases h : N ≤ k+1
  · have ht : ((k+1 : ℕ) : ℝ)^20 / 2^(k+1) < 1 := hN _ h
    have hk : (k+1)^20 ≤ (2 : ℕ)^(k+1) := by
      have hc := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^(k+1))).mp ht
      rw [one_mul] at hc
      exact_mod_cast hc.le
    rw [pow_succ (2 : ℕ) k, mul_comm (2^k : ℕ)] at hk
    exact hk.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  · refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
    exact (Nat.pow_le_pow_left (by omega : k+1 ≤ N+1) 20).trans (Nat.le_add_right _ _)

lemma large_prime_bound {p : ℕ} (hp : 2^20 ≤ p) (k : ℕ) : (k+1)^20 ≤ p^k := by
  have h : k+1 ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  exact (Nat.pow_le_pow_left h 20).trans (by
    rw [← pow_mul, mul_comm k, pow_mul]
    exact Nat.pow_le_pow_left hp k)

theorem divisor_estimate : ∃ P : ℕ, ∀ n : ℕ, n ≠ 0 → n.divisors.card^20 ≤ P*n := by
  obtain ⟨B,hB,h⟩ := exponential_bound
  refine ⟨B^(2^20 : ℕ), fun n hn => ?_⟩
  let F (p : ℕ) := if p < 2^20 then B else 1
  have hF : (∏ p ∈ n.primeFactors, F p) ≤ B^(2^20 : ℕ) := by
    unfold F
    rw [← prod_filter, prod_const]
    apply Nat.pow_le_pow_right hB
    exact (card_le_card (show (n.primeFactors.filter fun p => p < 2^20) ⊆ range (2^20) from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, F p * p^(n.factorization p) := by
      refine prod_le_prod ?_
      intro p hp
      by_cases ht : p < 2^20
      · rw [show F p = B from ite_eq_left ht]
        exact (h _).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
      · rw [show F p = 1 from ite_eq_right ht,one_mul]
        exact large_prime_bound (le_of_not_gt ht) _
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
      exact Nat.mul_le_mul_right _ hF

def DivisorBound (X D : ℕ) : Prop :=
  ∀ d : ℕ, d ≠ 0 → d ≤ X → d.divisors.card ≤ D

lemma uniform_divisors : ∃ P : ℕ, ∀ X : ℕ, 0 < X →
    ∃ D : ℕ, 1 ≤ D ∧ DivisorBound X D ∧ D^20 ≤ P*X := by
  obtain ⟨P,hP⟩ := divisor_estimate
  refine ⟨P,fun X hX => ?_⟩
  have h : 1 ∈ Icc 1 X := mem_Icc.mpr ⟨le_rfl,hX⟩
  obtain ⟨n,hn,hm⟩ := exists_max_image (Icc 1 X) (fun d => d.divisors.card) ⟨1,h⟩
  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  exact ⟨n.divisors.card, by simpa using hm 1 h,
    fun d hd hle => hm d (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd,hle⟩),
    (hP _ (Nat.ne_of_gt ha)).trans (Nat.mul_le_mul_left _ hb)⟩

end
end PerturbedSquares
