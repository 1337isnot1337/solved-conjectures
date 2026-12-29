import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic steps of the interval theorem

`intervals.md`, sections "Two nonzero steps" and "Controlling the remainders": the
discriminant `n^2 - 4p` is not a square unless `n = p + 1`; the parameters
`l = (n - B)/2`, `v = (n + B)/2`, `w = l - u`, `h = v + y` give `l h - w y = l v + u y = p`
cells with maximal length `n - 2` and satisfy the strict inequalities of the diagram; and
the telescoping identity `P_k - p = ∑ P_{i-1} e_i` of the mixed-radix construction.
The equidistribution inputs and the exactness of the mixed-radix diameter are not
formalized here.
-/

namespace HegartyEssentialSubsets

/-- `n^2 - 4p` is a perfect square only for `n = p + 1`. -/
theorem eq_succ_of_sq_eq {p n m : ℕ} (hp : p.Prime) (h : n ^ 2 = m ^ 2 + 4 * p) :
    n = p + 1 := by
  have hmn : m < n := by
    by_contra hle
    push Not at hle
    have := Nat.pow_le_pow_left hle 2
    have := hp.pos
    omega
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  -- `d (2m + d) = 4p`
  have hd : d * (2 * m + d) = 4 * p := by nlinarith
  have hd2 : 2 ∣ d := by
    by_contra hodd
    have h1 : ¬ 2 ∣ d * (2 * m + d) := by
      rw [Nat.Prime.dvd_mul Nat.prime_two]
      push Not
      exact ⟨hodd, fun h => hodd (by
        have : 2 ∣ 2 * m := dvd_mul_right 2 m
        exact (Nat.dvd_add_right this).1 h)⟩
    exact h1 (hd ▸ dvd_mul_of_dvd_left (by norm_num) p)
  obtain ⟨e, rfl⟩ := hd2
  have he : e * (m + e) = p := by nlinarith
  rcases (Nat.dvd_prime hp).1 (Dvd.intro _ he) with h1 | h1
  · subst h1
    omega
  · subst h1
    have : m + e = 1 := by
      have hpos : 0 < e := hp.pos
      nlinarith
    have hpos : 0 < e := hp.pos
    omega

/-- The two-step diagram: with `n - B = 2l`, `n + B = 2v` and `B^2 - 4uy = n^2 - 4p`,
the diagram `l × h` minus `w × y`, `w = l - u`, `h = v + y`, has `p` cells and maximal
coordinate sum `l + h - y - 2 = n - 2`. -/
theorem two_step_identity {n B u y p l v : ℤ} (hl : n - B = 2 * l) (hv : n + B = 2 * v)
    (hD : B ^ 2 - 4 * u * y = n ^ 2 - 4 * p) :
    l * (v + y) - (l - u) * y = p ∧ l * v + u * y = p ∧ l + (v + y) - y - 2 = n - 2 := by
  have h4 : (n - B) * (n + B) = 4 * (l * v) := by rw [hl, hv]; ring
  have h5 : 4 * (l * v + u * y) = 4 * p := by linear_combination (-1) * h4 - hD
  have hlv : l * v + u * y = p := by linarith
  exact ⟨by linear_combination hlv, hlv, by linarith⟩

/-- The strict inequalities of the two-step diagram. -/
theorem two_step_inequalities {n B u y l v : ℤ} (hl : n - B = 2 * l) (hv : n + B = 2 * v)
    (h1 : 0 < B + u + y) (h2 : B + 2 * (u + y) < n) :
    u + y < l ∧ 0 < v ∧ y < l - u ∧ l - u < v + y := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Telescoping of successive remainders `e_i = b_i M_{i+1} - M_i`. -/
theorem mixed_radix_telescope (b M : ℕ → ℤ) (r : ℕ) :
    (∏ i ∈ Finset.range r, b i) * M r - M 0 =
      ∑ i ∈ Finset.range r, (∏ j ∈ Finset.range i, b j) * (b i * M (i + 1) - M i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.prod_range_succ]
    ring

end HegartyEssentialSubsets
