import Conjectures.ContinuedFractionPatternsMultiples.Main
import Conjectures.ContinuedFractionPatternsMultiples.UHorizontal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Recurrent continued fraction patterns in integer multiples

Formalization of the results in `results/continued-fraction-patterns-multiples`.

* `ContinuedFractionPatternsMultiples.recurrent_patterns_of_EFS` (`PROOF.md`): for a badly
  approximable `α`, a finite word `w` of positive integers and `M ≥ 1`, some positive multiple `n`
  of `M` has `w` infinitely often in the partial quotients of `n α`; assuming the cited
  Theorem 1.11 of Einsiedler, Fishman and Shapira (`EFSTheorem111`).
* `ContinuedFractionPatternsMultiples.uniform_of_EL` (`UNIFORM.md`, proved along the route of
  `POWERS.md` for the exponent one) and its corollary
  `ContinuedFractionPatternsMultiples.upper_frequency_of_EL`; assuming the cited Theorem 1.8 of
  Einsiedler and Lindenstrauss (`ELTheorem18`). The corollary is also derived from the uniform
  statement alone in `upper_frequency_of_uniform`, and `limsup_frequency_of_EL` states it with the
  upper limit.

The theorems of `POWERS.md` for exponents `k ≥ 2` and of `SHARPNESS.md` are not formalized.
-/

namespace ContinuedFractionPatternsMultiples

open Filter Finset
open QueffelecContinuedFractionNormal

/-- The hypothesis `Bad` holds with a positive constant for an actual number, `√2`. -/
theorem bad_sqrt_two : Bad (1 / 5) (√2) := by
  intro q hq a
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : √2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs0 : 0 < √2 := by positivity
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  by_contra hlt
  push Not at hlt
  set x := (q : ℝ) * √2 - a
  have hx : |x| ≤ 1 / 5 := by nlinarith [abs_nonneg x]
  have hne : (2 * (q : ℤ) ^ 2 - a ^ 2) ≠ 0 := by
    intro h
    have hr : (2 : ℝ) * q ^ 2 = a ^ 2 := by exact_mod_cast sub_eq_zero.1 h
    apply irrational_sqrt_two
    refine ⟨|(a : ℚ)| / q, ?_⟩
    push_cast
    rw [div_eq_iff (by positivity), ← abs_of_pos (by positivity : 0 < √2 * (q : ℝ)),
      ← sq_eq_sq_iff_abs_eq_abs, mul_pow, h2]
    linarith
  have h1 : (1 : ℝ) ≤ |2 * (q : ℝ) ^ 2 - a ^ 2| := by exact_mod_cast Int.one_le_abs hne
  have e : 2 * (q : ℝ) ^ 2 - a ^ 2 = x * (2 * (q * √2) - x) := by
    simp only [x]; nlinarith
  rw [e, abs_mul] at h1
  have h3 : |2 * ((q : ℝ) * √2) - x| ≤ 2 * (q * √2) + |x| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < 2 * ((q : ℝ) * √2))]
  have h4 : |x| * |2 * ((q : ℝ) * √2) - x| ≤ |x| * (2 * (q * √2) + |x|) :=
    mul_le_mul_of_nonneg_left h3 (abs_nonneg x)
  nlinarith [abs_nonneg x, mul_nonneg (abs_nonneg x) (by linarith : (0 : ℝ) ≤ q)]

/-- The formulation of Bugeaud, Problem 10.55: arbitrarily large multipliers. -/
theorem arbitrarily_large_multipliers_of_EFS (hE : EFSTheorem111) {α : ℝ}
    (hα : ∃ c > 0, Bad c α) {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) :
    ∃ᶠ n : ℕ in atTop, ∃ᶠ i in atTop, Occurs (n * α) w i := by
  refine frequently_atTop.2 fun M => ?_
  obtain ⟨n, hn, hd, h⟩ := recurrent_patterns_of_EFS hE hα w hw M.succ_pos
  exact ⟨n, (Nat.le_succ M).trans (Nat.le_of_dvd hn hd), h⟩

open scoped Classical in
/-- The bound (3) of `UNIFORM.md` with the upper limit itself. -/
theorem limsup_frequency_of_EL (hEL : ELTheorem18) {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    {k : ℕ} {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ α : ℝ, Bad c α → ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ M ∣ n ∧
      η ≤ limsup (fun r : ℕ => (#{i ∈ Icc 1 r | Occurs (n * α) w (i - 1)} : ℝ) / r) atTop := by
  obtain ⟨N, η, hη, h⟩ := upper_frequency_of_EL hEL hc hM hw
  refine ⟨N, η, hη, fun α hb => ?_⟩
  obtain ⟨n, hn, hnN, hMn, hf⟩ := h α hb
  refine ⟨n, hn, hnN, hMn, le_limsup_of_frequently_le ?_ ?_⟩
  · refine (hf.and_eventually (eventually_gt_atTop 0)).mono fun r hr => ?_
    rw [le_div_iff₀ (by exact_mod_cast hr.2)]
    exact hr.1
  · refine isBoundedUnder_of ⟨1, fun r => div_le_one_of_le₀ ?_ (Nat.cast_nonneg r)⟩
    exact_mod_cast (card_filter_le _ _).trans (by simp)

end ContinuedFractionPatternsMultiples
