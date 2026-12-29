import Conjectures.HallTenenbaumMinimum.ConjectureUpper

/-!
# Hall–Tenenbaum minimum: the conjecture

`hall_tenenbaum_conjecture` is (1) of `PROOF.md`. `two_consecutive` is the example of the
landing page, and `blockMin_upper` is the upper bound in the form of the prove2me statement
of this target, with the same definition `blockMin`.
-/

namespace HallTenenbaumMinimum

open Finset

/-- **The Hall–Tenenbaum conjecture** (1) of `PROOF.md`: for every fixed `k ≥ 1`,
`∑_{n ≤ x} min_{0 ≤ j < k} τ(n + j) ≍ x (log x) ^ (k (2 ^ (1 / k) - 1)) (log log x) ^ (-(k - 1) / 2)`. -/
theorem hall_tenenbaum_conjecture (k : ℕ) (hk : 0 < k) : ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧
    ∀ x : ℝ, x₀ ≤ x →
    c * x * (Real.log x ^ gammaK k * Real.log (Real.log x) ^ (-((k : ℝ) - 1) / 2)) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, (range k).inf' ⟨0, mem_range.2 hk⟩
        (fun j => (((n + j).divisors.card : ℕ) : ℝ)) ∧
    ∑ n ∈ Icc 1 ⌊x⌋₊, (range k).inf' ⟨0, mem_range.2 hk⟩
        (fun j => (((n + j).divisors.card : ℕ) : ℝ)) ≤
      C * x * (Real.log x ^ gammaK k * Real.log (Real.log x) ^ (-((k : ℝ) - 1) / 2)) := by
  obtain ⟨c, x₁, hc, hlo⟩ := hall_tenenbaum_lower k hk
  obtain ⟨C, x₂, hC, hup⟩ := hall_tenenbaum_upper k hk
  exact ⟨c, C, max x₁ x₂, hc, hC, fun x hx =>
    ⟨hlo x (le_trans (le_max_left _ _) hx), hup x (le_trans (le_max_right _ _) hx)⟩⟩

/-- **Two consecutive integers.** `∑_{n ≤ x} min (τ(n), τ(n + 1))` has order
`x (log x) ^ (2 √2 - 2) / √(log log x)`. -/
theorem two_consecutive : ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x →
    c * x * Real.log x ^ (2 * √2 - 2) / √(Real.log (Real.log x)) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, min ((n.divisors.card : ℕ) : ℝ) (((n + 1).divisors.card : ℕ) : ℝ) ∧
    ∑ n ∈ Icc 1 ⌊x⌋₊, min ((n.divisors.card : ℕ) : ℝ) (((n + 1).divisors.card : ℕ) : ℝ) ≤
      C * x * Real.log x ^ (2 * √2 - 2) / √(Real.log (Real.log x)) := by
  obtain ⟨c, C, x₀, hc, hC, h⟩ := hall_tenenbaum_conjecture 2 two_pos
  refine ⟨c, C, max x₀ 3, hc, hC, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9])
  have hγ : gammaK 2 = 2 * √2 - 2 := by
    unfold gammaK; rw [Real.sqrt_eq_rpow]; push_cast; ring_nf
  have he : Real.log (Real.log x) ^ (-((2 : ℕ) - 1 : ℝ) / 2) = (√(Real.log (Real.log x)))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hll]; norm_num
  have hmin : ∀ n : ℕ, (range 2).inf' ⟨0, mem_range.2 two_pos⟩
      (fun j => (((n + j).divisors.card : ℕ) : ℝ)) =
      min ((n.divisors.card : ℕ) : ℝ) (((n + 1).divisors.card : ℕ) : ℝ) := by
    intro n
    apply le_antisymm
    · refine le_min ?_ ?_
      · have := inf'_le (fun j => (((n + j).divisors.card : ℕ) : ℝ)) (mem_range.2 two_pos)
        simpa using this
      · exact inf'_le (fun j => (((n + j).divisors.card : ℕ) : ℝ)) (mem_range.2 one_lt_two)
    · refine le_inf' _ _ fun j hj => ?_
      rcases (show j = 0 ∨ j = 1 by have := mem_range.1 hj; omega) with rfl | rfl
      · simp
      · exact min_le_right _ _
  obtain ⟨h1, h2⟩ := h x (le_trans (le_max_left _ _) hx)
  simp only [hmin, hγ, he] at h1 h2
  constructor
  · convert h1 using 1; ring
  · convert h2 using 1; ring

/-- The block minimum `min_{0 ≤ j < k} τ(n + j)`, as in the prove2me statement of this target. -/
def blockMin (k n : ℕ) (hk : 0 < k) : ℕ :=
  (range k).inf' ⟨0, mem_range.mpr hk⟩ (fun j => (n + j).divisors.card)

/-- **The upper bound in the prove2me form.** -/
theorem blockMin_upper (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      (∑ n ∈ Finset.Icc 1 x, (blockMin k n hk : ℝ)) ≤
        C * x * Real.log x ^ ((k : ℝ) * ((2 : ℝ) ^ (1 / (k : ℝ)) - 1)) /
          Real.log (Real.log x) ^ (((k : ℝ) - 1) / 2) := by
  obtain ⟨C, x₀, hC, hup⟩ := hall_tenenbaum_upper k hk
  refine ⟨C, hC, ⌈max x₀ 3⌉₊, fun x hx => ?_⟩
  have hx' : max x₀ 3 ≤ (x : ℝ) := Nat.ceil_le.1 hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx'
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9])
  have h := hup x (le_trans (le_max_left _ _) hx')
  rw [Nat.floor_natCast] at h
  have hcast : ∀ n : ℕ, (blockMin k n hk : ℝ) = (range k).inf' ⟨0, mem_range.2 hk⟩
      (fun j => (((n + j).divisors.card : ℕ) : ℝ)) := by
    intro n
    unfold blockMin
    apply le_antisymm
    · refine le_inf' _ _ fun j hj => ?_
      exact_mod_cast inf'_le (fun j => (n + j).divisors.card) hj
    · obtain ⟨j, hj, hj'⟩ := exists_mem_eq_inf' ⟨0, mem_range.mpr hk⟩
        (fun j => (n + j).divisors.card)
      rw [hj']
      exact inf'_le (fun j => (((n + j).divisors.card : ℕ) : ℝ)) hj
  simp only [hcast]
  refine h.trans (le_of_eq ?_)
  rw [neg_div, Real.rpow_neg hll, gammaK]
  ring

end HallTenenbaumMinimum
