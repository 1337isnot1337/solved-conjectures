import Conjectures.BugeaudLacunaryIrrationality.Score
import Mathlib.Data.Rat.Lemmas

/-!
# Two elementary lemmas from `BOUND.md` and `RECURRENCE.md`

* `leading_partial_sum_ge` (`BOUND.md`, Section 3): for an ordered list of signed powers of
  two `±2^(-s_i)` starting at exponent `s_0 = 0`, with nondecreasing positions and no nonempty
  zero prefix, the `k`-th partial sum has absolute value at least `2^(1-k)`.
* `ht_add_le` (`RECURRENCE.md`, Section 3): `ht(u + v) ≤ 2 ht(u) ht(v)` for rationals, where
  `ht(p/q) = max(|p|, q)` in lowest terms.
-/

namespace BugeaudLacunaryIrrationality

open Finset

/-- `BOUND.md`, Section 3: the partial sums of a signed dyadic list with nondecreasing
positions starting at `0` and no vanishing nonempty prefix satisfy
`|∑_{i < k} ε_i 2^(-s_i)| ≥ 2^(1-k)` for `1 ≤ k ≤ K`. -/
theorem leading_partial_sum_ge (s : ℕ → ℕ) (ε : ℕ → ℤ) (hs : Monotone s) (h0 : s 0 = 0)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (K : ℕ)
    (hnz : ∀ k, 1 ≤ k → k ≤ K → ∑ i ∈ range k, (ε i : ℝ) * (2⁻¹) ^ s i ≠ 0) :
    ∀ k, 1 ≤ k → k ≤ K → (2⁻¹ : ℝ) ^ (k - 1) ≤ |∑ i ∈ range k, (ε i : ℝ) * (2⁻¹) ^ s i| := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    rcases hε 0 with h | h <;> simp [h, h0]
  | succ k hk ih =>
    intro hkK
    have ihk := ih (by omega)
    have hne := hnz (k + 1) (by omega) hkK
    simp only [Nat.add_sub_cancel]
    by_cases hsk : s k ≤ k
    · -- the new sum is a nonzero multiple of `2^(-k)`
      obtain ⟨z, hz⟩ := dyadic_sum_int (range (k + 1)) ε s k (fun i hi =>
        (hs (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).trans hsk)
      have hz0 : z ≠ 0 := by
        intro h; rw [h, Int.cast_zero] at hz
        rcases mul_eq_zero.1 hz with h' | h'
        · exact absurd h' (by positivity)
        · exact hne h'
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
      have e : ∑ i ∈ range (k + 1), (ε i : ℝ) * (2⁻¹) ^ s i = (2⁻¹) ^ k * z := by
        rw [← hz, ← mul_assoc, ← mul_pow]; norm_num
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹) ^ k)]
      exact le_mul_of_one_le_right (by positivity) h1
    · push Not at hsk
      rw [Finset.sum_range_succ]
      set A := ∑ i ∈ range k, (ε i : ℝ) * (2⁻¹) ^ s i
      set B := (ε k : ℝ) * (2⁻¹) ^ s k
      have hsmall : |B| ≤ (2⁻¹) ^ (k + 1) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2⁻¹) ^ s k)]
        have : |(ε k : ℝ)| = 1 := by rcases hε k with h | h <;> simp [h]
        rw [this, one_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsk
      have htri := abs_add_le (A + B) (-B)
      rw [abs_neg, add_neg_cancel_right] at htri
      have e1 : (2⁻¹ : ℝ) ^ (k - 1) = 4 * (2⁻¹) ^ (k + 1) := by
        obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ, pow_succ]; ring
      have e2 : (2⁻¹ : ℝ) ^ k = 2 * (2⁻¹) ^ (k + 1) := by rw [pow_succ]; ring
      rw [e2]
      rw [e1] at ihk
      have : (0 : ℝ) < (2⁻¹) ^ (k + 1) := by positivity
      linarith

/-- The height `max(|p|, q)` of a rational `p/q` in lowest terms. -/
def ht (r : ℚ) : ℕ := max r.num.natAbs r.den

theorem ht_divInt_le (a b : ℤ) (hb : b ≠ 0) : ht (Rat.divInt a b) ≤ max a.natAbs b.natAbs := by
  unfold ht
  apply max_le_max
  · by_cases ha : a = 0
    · subst ha; simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.2 ha)
        (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a hb))
  · exact Nat.le_of_dvd (Int.natAbs_pos.2 hb) (Int.natCast_dvd.1 (Rat.den_dvd a b))

/-- `RECURRENCE.md`, Section 3: `ht(u + v) ≤ 2 ht(u) ht(v)`. -/
theorem ht_add_le (u v : ℚ) : ht (u + v) ≤ 2 * ht u * ht v := by
  rw [Rat.add_num_den]
  have hden : ((u.den : ℤ) * v.den) ≠ 0 := by positivity
  refine (ht_divInt_le _ _ hden).trans (max_le ?_ ?_)
  · have h1 : u.num.natAbs ≤ ht u := le_max_left _ _
    have h2 : v.num.natAbs ≤ ht v := le_max_left _ _
    have h3 : u.den ≤ ht u := le_max_right _ _
    have h4 : v.den ≤ ht v := le_max_right _ _
    calc (u.num * v.den + u.den * v.num).natAbs
        ≤ (u.num * v.den).natAbs + (u.den * v.num : ℤ).natAbs := Int.natAbs_add_le _ _
      _ = u.num.natAbs * v.den + u.den * v.num.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]; simp
      _ ≤ ht u * ht v + ht u * ht v := add_le_add (Nat.mul_le_mul h1 h4) (Nat.mul_le_mul h3 h2)
      _ = 2 * ht u * ht v := by ring
  · have h3 : u.den ≤ ht u := le_max_right _ _
    have h4 : v.den ≤ ht v := le_max_right _ _
    rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]
    calc u.den * v.den ≤ ht u * ht v := Nat.mul_le_mul h3 h4
      _ ≤ 2 * ht u * ht v := by rw [mul_assoc]; omega

end BugeaudLacunaryIrrationality
