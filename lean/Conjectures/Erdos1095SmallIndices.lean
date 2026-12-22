-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/SmallIndices.lean
-- Lean 4.35 package port.

import Conjectures.Erdos1095CertificateRows

set_option autoImplicit false

namespace ErdosSelfridgeInterval

/-- The admissibility condition defining the Erdős–Selfridge function. -/
def Admissible (k n : Nat) : Prop :=
  k + 1 < n ∧ ∀ p : Nat, p.Prime → p ∣ n.choose k → k < p

private def admissibleTest (k n : Nat) : Prop :=
  k + 1 < n ∧ Nat.gcd (Nat.fast_choose n k) k.factorial = 1

private instance (k n : Nat) : Decidable (admissibleTest k n) :=
  inferInstanceAs (Decidable (k + 1 < n ∧ Nat.gcd (Nat.fast_choose n k) k.factorial = 1))

private theorem admissible_iff_test {k n : Nat} : Admissible k n ↔ admissibleTest k n := by
  unfold Admissible admissibleTest
  rw [← Nat.choose_eq_fast_choose, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨hsize, hprime⟩
    refine ⟨hsize, ?_⟩
    by_contra h
    obtain ⟨p, hp, hpn, hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (not_lt_of_ge (hp.dvd_factorial.mp hpk)) (hprime p hp hpn)
  · rintro ⟨hsize, hc⟩
    refine ⟨hsize, fun p hp hpn => ?_⟩
    by_cases hpk : p ≤ k
    · exact False.elim (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp, hpn, hp.dvd_factorial.mpr hpk⟩ hc)
    · exact Nat.lt_of_not_ge hpk

/-- The second argument is the least admissible value for the given index. -/
def IsLeastAdmissible (k n : Nat) : Prop :=
  Admissible k n ∧ ∀ m < n, ¬ Admissible k m

private theorem least_of_test {k n : Nat}
    (hn : admissibleTest k n) (hsmall : ∀ m : Fin n, ¬ admissibleTest k m.val) :
    IsLeastAdmissible k n := by
  exact ⟨admissible_iff_test.mpr hn, fun m hm ha =>
    hsmall ⟨m, hm⟩ (admissible_iff_test.mp ha)⟩

theorem least_admissible_two : IsLeastAdmissible 2 6 :=
  least_of_test (by decide +kernel) (by decide +kernel)

theorem least_admissible_three : IsLeastAdmissible 3 7 :=
  least_of_test (by decide +kernel) (by decide +kernel)

theorem least_admissible_four : IsLeastAdmissible 4 7 :=
  least_of_test (by decide +kernel) (by decide +kernel)

theorem least_admissible_five : IsLeastAdmissible 5 23 :=
  least_of_test (by decide +kernel) (by decide +kernel)

theorem least_admissible_six : IsLeastAdmissible 6 62 :=
  least_of_test (by decide +kernel) (by decide +kernel)

private theorem exists_witness_iff_of_least {k n : Nat} (h : IsLeastAdmissible k n) :
    (∃ m, IsWitness k m) ↔ n < witnessLCM k := by
  constructor
  · rintro ⟨m, hsize, hbound, hprime⟩
    have hnm : n ≤ m := by
      by_contra hnm
      exact h.2 m (by omega) ⟨hsize, hprime⟩
    exact lt_of_le_of_lt hnm hbound
  · intro hbound
    exact ⟨n, h.1.1, hbound, h.1.2⟩

/-- The strict LCM inequality in the range from two through six holds at four and five. -/
theorem small_indices_iff {k : Nat} (hlo : 2 ≤ k) (hhi : k ≤ 6) :
    (∃ n, IsWitness k n) ↔ k = 4 ∨ k = 5 := by
  have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [exists_witness_iff_of_least least_admissible_two]
    decide +kernel
  · rw [exists_witness_iff_of_least least_admissible_three]
    decide +kernel
  · rw [exists_witness_iff_of_least least_admissible_four]
    decide +kernel
  · rw [exists_witness_iff_of_least least_admissible_five]
    decide +kernel
  · rw [exists_witness_iff_of_least least_admissible_six]
    decide +kernel

/-- The exact exceptions through the end of the checked certificate prefix are 2, 3 and 6. -/
theorem witness_through_527_iff {k : Nat} (hlo : 2 ≤ k) (hhi : k ≤ 527) :
    (∃ n, IsWitness k n) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  by_cases hk : k ≤ 6
  · rw [small_indices_iff hlo hk]
    omega
  · constructor
    · intro _
      omega
    · intro _
      exact witness_from_7_through_527 (by omega) hhi

end ErdosSelfridgeInterval
