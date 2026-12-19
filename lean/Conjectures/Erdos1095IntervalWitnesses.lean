-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/IntervalWitnesses.lean
-- Lean 4.35 package port.

import Conjectures.Erdos1095IntervalDigits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

namespace ErdosSelfridgeInterval

private theorem prime_not_dvd_small_choose {p n k : Nat}
    (hp : p.Prime) (hpn : n < p) (hkn : k ≤ n) : ¬ p ∣ n.choose k := by
  intro hdvd
  apply (not_le_of_gt hpn) (hp.dvd_factorial.mp ?_)
  rw [← Nat.choose_mul_factorial_mul_factorial hkn]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _

/-- A binomial coefficient survives a prime when every digit of its lower index fits. -/
theorem prime_not_dvd_choose_of_digits {p n k : Nat} (hp : p.Prime)
    (hdigits : ∀ j : Nat, (k / p ^ j) % p ≤ (n / p ^ j) % p) :
    ¬ p ∣ n.choose k := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases hk : k = 0
    · simpa [hk] using hp.not_dvd_one
    have : Fact p.Prime := ⟨hp⟩
    have hfirst : ¬ p ∣ (n % p).choose (k % p) :=
      prime_not_dvd_small_choose hp (Nat.mod_lt _ hp.pos) (by simpa using hdigits 0)
    have hrest : ¬ p ∣ (n / p).choose (k / p) := by
      apply ih (k / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hk) hp.one_lt)
      intro j
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using hdigits (j + 1)
    have hcongr := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
    intro hdvd
    have hzero : ((n % p).choose (k % p) * (n / p).choose (k / p)) % p = 0 :=
      (show _ = n.choose k % p from hcongr.symm).trans (Nat.dvd_iff_mod_eq_zero.mp hdvd)
    exact (hp.dvd_mul.mp (Nat.dvd_iff_mod_eq_zero.mpr hzero)).elim hfirst hrest

/-- The least common multiple of the positive indices up to and including `k`. -/
def witnessLCM (k : Nat) : Nat := (Finset.Icc 1 k).lcm id

theorem witnessLCM_dvd_witnessLCM {a k : Nat} (h : a ≤ k) :
    witnessLCM a ∣ witnessLCM k :=
  Finset.lcm_dvd fun _ hx => Finset.dvd_lcm (Finset.Icc_subset_Icc_right h hx)

/-- The source witness condition for the strict least-common-multiple bound. -/
def IsWitness (k n : Nat) : Prop :=
  k + 1 < n ∧ n < witnessLCM k ∧ ∀ p : Nat, p.Prime → p ∣ n.choose k → k < p

/-- Endpoint digit comparisons for a whole row imply the source witness condition. -/
theorem isWitness_of_intervalDigits {a b k n : Nat}
    (hlo : a ≤ k) (hhi : k ≤ b)
    (hsize : b + 1 < n) (hbound : n < witnessLCM a)
    (hdigits : ∀ p : Nat, p.Prime → p ≤ b → ∀ j : Nat,
      intervalResidueUpper p (max a p / p ^ j) (b / p ^ j) ≤ (n / p ^ j) % p) :
    IsWitness k n := by
  refine ⟨by omega, ?_, ?_⟩
  · have hpos : 0 < witnessLCM k := by
      unfold witnessLCM
      exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun x hx =>
        Nat.ne_of_gt (Finset.mem_Icc.mp hx).1)
    exact hbound.trans_le (Nat.le_of_dvd hpos (witnessLCM_dvd_witnessLCM hlo))
  · intro p hp hdiv
    by_cases hpk : p ≤ k
    · exact False.elim (prime_not_dvd_choose_of_digits hp (fun j =>
        (digit_le_intervalResidueUpper hp.pos (max_le hlo hpk) hhi j).trans
          (hdigits p hp (hpk.trans hhi) j)) hdiv)
    · exact Nat.lt_of_not_ge hpk

end ErdosSelfridgeInterval
