import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Erdős #400: the factorial excess `g_k(n)` (basic definitions)

For `k ≥ 1`, `g k n` is the largest value of `a₁ + ⋯ + a_k - n` over positive integers `aᵢ`
with `a₁! ⋯ a_k! ∣ n!` (`results/erdos-400-factorial-excess/README.md`).
-/

namespace Erdos400FactorialExcess

open Nat Finset

/-- A tuple of positive integers whose factorials have product dividing `n!`. -/
def Admissible (k n : ℕ) (a : Fin k → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ (∏ i, (a i)!) ∣ n !

/-- The factorial excess `g_k(n)`: the supremum of the nonnegative values `e` with
`a₁ + ⋯ + a_k = n + e` for an admissible tuple.  By `isGreatest_g` it is the maximum of the
integer excesses `∑ aᵢ - n`. -/
noncomputable def g (k n : ℕ) : ℕ :=
  sSup {e : ℕ | ∃ a : Fin k → ℕ, Admissible k n a ∧ ∑ i, a i = n + e}

/-- If `a! ∣ n!` then `a ≤ max n 1`. -/
theorem le_max_of_factorial_dvd {a n : ℕ} (h : a ! ∣ n !) : a ≤ max n 1 := by
  by_contra hlt
  rw [not_le] at hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : a ! ≤ 1 := Nat.le_of_dvd (by simp) (by simpa using h)
    have : 1 < a := by simpa using hlt
    have h2 : 2 ! ≤ a ! := Nat.factorial_le this
    simp [Nat.factorial] at h2
    omega
  · have hlt' : n < a := lt_of_le_of_lt (le_max_left _ _) hlt
    have := (Nat.factorial_lt hn).2 hlt'
    have := Nat.le_of_dvd (Nat.factorial_pos n) h
    omega

theorem Admissible.le {k n : ℕ} {a : Fin k → ℕ} (h : Admissible k n a) (i : Fin k) :
    a i ≤ max n 1 :=
  le_max_of_factorial_dvd (dvd_trans (Finset.dvd_prod_of_mem (fun j => (a j)!) (Finset.mem_univ i)) h.2)

theorem Admissible.sum_le {k n : ℕ} {a : Fin k → ℕ} (h : Admissible k n a) :
    ∑ i, a i ≤ k * max n 1 := by
  calc ∑ i, a i ≤ ∑ _i : Fin k, max n 1 := Finset.sum_le_sum fun i _ => h.le i
    _ = k * max n 1 := by simp

/-- The canonical witness `(max n 1, 1, …, 1)`. -/
def witness (k n : ℕ) : Fin (k + 1) → ℕ := Fin.cons (max n 1) fun _ => 1

theorem witness_admissible (k n : ℕ) : Admissible (k + 1) n (witness k n) := by
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [witness]
  · rw [Fin.prod_univ_succ]
    simp only [witness, Fin.cons_zero, Fin.cons_succ, Nat.factorial_one, Finset.prod_const_one,
      mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [max_eq_left hn]

theorem witness_sum (k n : ℕ) : ∑ i, witness k n i = max n 1 + k := by
  rw [Fin.sum_univ_succ]; simp [witness]

theorem excess_set_bdd (k n : ℕ) :
    BddAbove {e : ℕ | ∃ a : Fin k → ℕ, Admissible k n a ∧ ∑ i, a i = n + e} := by
  refine ⟨k * max n 1, ?_⟩
  rintro e ⟨a, ha, hs⟩
  have := ha.sum_le
  omega

theorem excess_set_nonempty (k n : ℕ) :
    {e : ℕ | ∃ a : Fin (k + 1) → ℕ, Admissible (k + 1) n a ∧ ∑ i, a i = n + e}.Nonempty :=
  ⟨max n 1 + k - n, witness k n, witness_admissible k n, by
    rw [witness_sum]; have := le_max_left n 1; omega⟩

/-- `g` is attained. -/
theorem exists_attaining (k n : ℕ) :
    ∃ a : Fin (k + 1) → ℕ, Admissible (k + 1) n a ∧ ∑ i, a i = n + g (k + 1) n :=
  Nat.sSup_mem (excess_set_nonempty k n) (excess_set_bdd (k + 1) n)

/-- Every admissible tuple has sum at most `n + g_k(n)`. -/
theorem sum_le_add_g {k n : ℕ} {a : Fin k → ℕ} (ha : Admissible k n a) :
    ∑ i, a i ≤ n + g k n := by
  by_cases hle : n ≤ ∑ i, a i
  · have : ∑ i, a i - n ≤ g k n :=
      le_csSup (excess_set_bdd k n) ⟨a, ha, by omega⟩
    omega
  · omega

/-- **Maximum characterization.** For `k ≥ 1`, `g k n` is the greatest integer excess
`a₁ + ⋯ + a_k - n` over positive integers with `a₁! ⋯ a_k! ∣ n!`. -/
theorem isGreatest_g {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    IsGreatest {z : ℤ | ∃ a : Fin k → ℕ, Admissible k n a ∧ z = (∑ i, (a i : ℤ)) - n}
      (g k n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, hs⟩ := exists_attaining k n
    refine ⟨a, ha, ?_⟩
    have : ((∑ i, a i : ℕ) : ℤ) = n + g (k + 1) n := by exact_mod_cast hs
    push_cast at this
    linarith
  · rintro z ⟨a, ha, rfl⟩
    have := sum_le_add_g ha
    have : ((∑ i, a i : ℕ) : ℤ) ≤ n + g (k + 1) n := by exact_mod_cast this
    push_cast at this
    linarith

/-- The convention of the formal-conjectures statement, allowing zero arguments. -/
def AdmissibleZero (k n : ℕ) (a : Fin k → ℕ) : Prop := (∏ i, (a i)!) ∣ n !

/-- **Zero arguments do not change the maximum** (`SOURCES.md`): replacing a zero argument by
one keeps the factorial and increases the excess. -/
theorem isGreatest_g_zero_convention {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    IsGreatest {z : ℤ | ∃ a : Fin k → ℕ, AdmissibleZero k n a ∧ z = (∑ i, (a i : ℤ)) - n}
      (g k n : ℤ) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := (isGreatest_g hk n).1
    exact ⟨a, ha.2, h⟩
  · rintro z ⟨a, ha, rfl⟩
    let b : Fin k → ℕ := fun i => max (a i) 1
    have hb : Admissible k n b := by
      refine ⟨fun i => by simp [b], ?_⟩
      have : ∀ i, (b i)! = (a i)! := by
        intro i
        rcases Nat.eq_zero_or_pos (a i) with h0 | hp
        · simp [b, h0]
        · simp [b, max_eq_left (Nat.one_le_iff_ne_zero.mpr hp.ne')]
      simpa [this, AdmissibleZero] using ha
    have h1 : (∑ i, (b i : ℤ)) - n ≤ g k n := (isGreatest_g hk n).2 ⟨b, hb, rfl⟩
    have h2 : ∑ i, (a i : ℤ) ≤ ∑ i, (b i : ℤ) :=
      Finset.sum_le_sum fun i _ => by exact_mod_cast le_max_left (a i) 1
    linarith

/-- `g_k(n) ≥ k - 1 ≥ 0` for `n ≥ 1`, by taking `n` and `k - 1` ones (`general.md`). -/
theorem pred_le_g {k n : ℕ} (hn : 1 ≤ n) : k - 1 ≤ g k n := by
  rcases k with _ | k
  · simp
  · have := sum_le_add_g (witness_admissible k n)
    rw [witness_sum, max_eq_left hn] at this
    omega

/-- The trivial upper bound `g_k(n) ≤ k · max(n, 1)` from `aᵢ ≤ max(n, 1)`. -/
theorem g_le (k n : ℕ) : g k n ≤ k * max n 1 := by
  rcases k with _ | k
  · apply csSup_le'
    rintro e ⟨a, _, hs⟩
    simp at hs
    omega
  · obtain ⟨a, ha, hs⟩ := exists_attaining k n
    have := ha.sum_le
    omega

end Erdos400FactorialExcess
