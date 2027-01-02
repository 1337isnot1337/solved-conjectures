import Conjectures.GilbreathPrimeWindowSieve.Defs
import Mathlib.NumberTheory.Bertrand

/-!
# Long spans are rare

Using Bertrand's postulate (`p_{n+1} ≤ 2 p_n`) in place of the prime number theorem, the
sum of the spans `p_{i+k} - p_i` over the starts `p_i ≤ X` is at most `k 2^{k+1} X`, so at
most `k 2^{k+1} X / H` starts have span greater than `H`.
-/

namespace GilbreathPrimeWindowSieve

open Finset

theorem nthPrime_succ_le_two_mul (n : ℕ) : nthPrime (n + 1) ≤ 2 * nthPrime n := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (nthPrime n)
    (nthPrime_prime n).ne_zero
  exact le_trans (nthPrime_succ_le hp h1) h2

theorem nthPrime_add_le (n : ℕ) : ∀ j, nthPrime (n + j) ≤ 2 ^ j * nthPrime n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc nthPrime (n + (j + 1)) = nthPrime (n + j + 1) := by rw [Nat.add_assoc]
      _ ≤ 2 * nthPrime (n + j) := nthPrime_succ_le_two_mul _
      _ ≤ 2 * (2 ^ j * nthPrime n) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (j + 1) * nthPrime n := by ring

/-- Telescoping: `∑_{i<n} (p_{i+k} - p_i) = ∑_{j<k} (p_{n+j} - p_j)`. -/
theorem sum_span_eq (n k : ℕ) :
    ∑ i ∈ range n, ((nthPrime (i + k) : ℝ) - nthPrime i) =
      ∑ j ∈ range k, ((nthPrime (n + j) : ℝ) - nthPrime j) := by
  have h1 : ∀ i, ((nthPrime (i + k) : ℝ) - nthPrime i) =
      ∑ j ∈ range k, ((nthPrime (i + j + 1) : ℝ) - nthPrime (i + j)) := by
    intro i
    have := Finset.sum_range_sub (fun j => (nthPrime (i + j) : ℝ)) k
    simp only [Nat.add_zero] at this
    rw [← this]
    apply sum_congr rfl; intro j _; rw [Nat.add_assoc]
  have h2 : ∀ j, ((nthPrime (n + j) : ℝ) - nthPrime j) =
      ∑ i ∈ range n, ((nthPrime (i + j + 1) : ℝ) - nthPrime (i + j)) := by
    intro j
    have := Finset.sum_range_sub (fun i => (nthPrime (i + j) : ℝ)) n
    simp only [Nat.zero_add] at this
    rw [← this]
    apply sum_congr rfl; intro i _; rw [show i + 1 + j = i + j + 1 by omega]
  simp_rw [h1, h2]
  exact sum_comm

/-- The starts with `p_i ≤ X` are exactly `i < count Prime (⌊X⌋ + 1)`. -/
theorem lt_count_of_le {X : ℝ} {i : ℕ} (h : (nthPrime i : ℝ) ≤ X) :
    i < Nat.count Nat.Prime (⌊X⌋₊ + 1) := by
  have h1 : nthPrime i ≤ ⌊X⌋₊ := Nat.le_floor h
  have := Nat.count_strict_mono (p := Nat.Prime) (nthPrime_prime i) (Nat.lt_succ_of_le h1)
  rwa [count_nthPrime] at this

/-- The sum of spans over starts `p_i ≤ X` is at most `k 2^{k+1} X` (for `X ≥ 2`). -/
theorem sum_span_le {X : ℝ} (hX : 2 ≤ X) (k : ℕ) :
    ∑ i ∈ range (Nat.count Nat.Prime (⌊X⌋₊ + 1)), ((nthPrime (i + k) : ℝ) - nthPrime i) ≤
      k * 2 ^ (k + 1) * X := by
  set n0 := Nat.count Nat.Prime (⌊X⌋₊ + 1)
  have hn0 : 1 ≤ n0 := by
    have h2 : (nthPrime 0 : ℝ) ≤ X := by rw [nthPrime_zero]; exact_mod_cast hX
    have := lt_count_of_le h2; omega
  have hlast : (nthPrime (n0 - 1) : ℝ) ≤ X := by
    have h := Nat.nth_lt_of_lt_count (p := Nat.Prime) (show n0 - 1 < n0 by omega)
    have h' : nthPrime (n0 - 1) ≤ ⌊X⌋₊ := Nat.lt_succ_iff.1 h
    calc (nthPrime (n0 - 1) : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h'
      _ ≤ X := Nat.floor_le (by linarith)
  have hbig : ∀ j, j ≤ k → (nthPrime (n0 + j) : ℝ) ≤ 2 ^ (k + 1) * X := by
    intro j hj
    have e : n0 + j = (n0 - 1) + (j + 1) := by omega
    have h := nthPrime_add_le (n0 - 1) (j + 1)
    rw [← e] at h
    have h' : (nthPrime (n0 + j) : ℝ) ≤ 2 ^ (j + 1) * nthPrime (n0 - 1) := by exact_mod_cast h
    have hp : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hX0 : (0 : ℝ) ≤ nthPrime (n0 - 1) := by positivity
    calc (nthPrime (n0 + j) : ℝ) ≤ 2 ^ (j + 1) * nthPrime (n0 - 1) := h'
      _ ≤ 2 ^ (k + 1) * X := mul_le_mul hp hlast hX0 (by positivity)
  rw [sum_span_eq]
  calc ∑ j ∈ range k, ((nthPrime (n0 + j) : ℝ) - nthPrime j)
      ≤ ∑ _j ∈ range k, 2 ^ (k + 1) * X := by
        apply sum_le_sum; intro j hj
        have := hbig j (by have := mem_range.1 hj; omega)
        have : (0 : ℝ) ≤ nthPrime j := by positivity
        linarith
    _ = k * 2 ^ (k + 1) * X := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- At most `k 2^{k+1} X / H` starts `p_i ≤ X` have span `p_{i+k} - p_i > H`. -/
theorem card_long_span_le {X H : ℝ} (hX : 2 ≤ X) (hH : 0 < H) (k : ℕ) (A : Finset ℕ)
    (hA : ∀ i ∈ A, (nthPrime i : ℝ) ≤ X ∧ H < (nthPrime (i + k) : ℝ) - nthPrime i) :
    (A.card : ℝ) ≤ k * 2 ^ (k + 1) * X / H := by
  rw [le_div_iff₀ hH]
  set n0 := Nat.count Nat.Prime (⌊X⌋₊ + 1)
  have hsub : A ⊆ range n0 := fun i hi => mem_range.2 (lt_count_of_le (hA i hi).1)
  have hnn : ∀ i, (0 : ℝ) ≤ (nthPrime (i + k) : ℝ) - nthPrime i := by
    intro i
    have : nthPrime i ≤ nthPrime (i + k) := nthPrime_le_iff.2 (by omega)
    have : (nthPrime i : ℝ) ≤ nthPrime (i + k) := by exact_mod_cast this
    linarith
  calc (A.card : ℝ) * H = ∑ _i ∈ A, H := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ A, ((nthPrime (i + k) : ℝ) - nthPrime i) :=
        sum_le_sum fun i hi => le_of_lt (hA i hi).2
    _ ≤ ∑ i ∈ range n0, ((nthPrime (i + k) : ℝ) - nthPrime i) :=
        sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn i
    _ ≤ k * 2 ^ (k + 1) * X := sum_span_le hX k

end GilbreathPrimeWindowSieve
