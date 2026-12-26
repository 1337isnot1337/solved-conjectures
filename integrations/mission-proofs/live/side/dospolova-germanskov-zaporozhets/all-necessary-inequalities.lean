import Definitions.Def_Prove2MeIntrinsicVolumeCounterexamples

open Prove2MeIntrinsicVolumeCounterexamples
open scoped BigOperators

theorem solution (c : ℝ) (_hc : 0 < c) :
    factorialSequence c 0=1 ∧ (∀ k, 0 < factorialSequence c k) ∧
    ∀ k : ℕ, 0<k →
      (factorialSequence c k)^2 =
        ((k : ℝ)+1)/(k : ℝ)*factorialSequence c (k-1)*factorialSequence c (k+1) := by
  have hfact (n : ℕ) : (0 : ℝ) < n.factorial := by
    exact_mod_cast Nat.factorial_pos n
  refine ⟨by simp [factorialSequence], ?_, ?_⟩
  · intro k
    exact div_pos (pow_pos _hc k) (hfact k)
  · intro k hk
    cases k with
    | zero => exact (Nat.lt_irrefl 0 hk).elim
    | succ n =>
      simp only [factorialSequence, Nat.succ_sub_one, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ, pow_succ]
      field_simp [(hfact n).ne']
