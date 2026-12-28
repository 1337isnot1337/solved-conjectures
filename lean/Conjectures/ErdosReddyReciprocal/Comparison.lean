import Conjectures.ErdosReddyReciprocal.Lower
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lemmas for the two readings of Problem 10

The beta median increases with the first parameter. An alternation argument bounds the reciprocal
error of `2 + x + sin x / 2` from below by an inverse square of the degree. The power series of
`exp (z ^ 2 + z)` has nonnegative coefficients.
-/

namespace ErdosReddyReciprocal

open Real Set Filter MeasureTheory
open scoped Topology

/-- The median of the beta distribution with parameters `ρ, 1 / 2` increases strictly with `ρ`. -/
lemma median_lt {ρ ρ' u u' : ℝ} (hρ : 0 < ρ) (h : ρ < ρ') (hu : u ∈ Ioo (0 : ℝ) 1)
    (hm : 2 * beta ρ u = beta ρ 1) (hu' : u' ∈ Ioo (0 : ℝ) 1)
    (hm' : 2 * beta ρ' u' = beta ρ' 1) : u < u' := by
  have hρ' := hρ.trans h
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => u ^ (ρ' - ρ) * beta ρ t - beta ρ' t)
      ((u ^ (ρ' - ρ) - t ^ (ρ' - ρ)) * betaWeight ρ t) t := fun t ht => by
    refine (((hasDerivAt_beta hρ ht).const_mul _).sub (hasDerivAt_beta hρ' ht)).congr_deriv ?_
    have : t ^ (ρ' - 1) = t ^ (ρ' - ρ) * t ^ (ρ - 1) := by rw [← rpow_add ht.1]; ring_nf
    rw [betaWeight, betaWeight, this]; ring
  have hc : ContinuousOn (fun t => u ^ (ρ' - ρ) * beta ρ t - beta ρ' t) (Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_beta hρ)).sub (continuousOn_beta hρ')
  have h1 : StrictMonoOn (fun t => u ^ (ρ' - ρ) * beta ρ t - beta ρ' t) (Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (hc.mono (Icc_subset_Icc_right hu.2.le)) fun t ht => ?_
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hu.2⟩
    rw [(hd t ht').deriv]
    exact mul_pos (sub_pos.2 (rpow_lt_rpow ht.1.le ht.2 (by linarith))) (betaWeight_pos ht')
  have h2 : StrictAntiOn (fun t => u ^ (ρ' - ρ) * beta ρ t - beta ρ' t) (Icc u 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u 1)
      (hc.mono (Icc_subset_Icc_left hu.1.le)) fun t ht => ?_
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans ht.1, ht.2⟩
    rw [(hd t ht').deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.2 (rpow_lt_rpow hu.1.le ht.1 (by linarith)))
      (betaWeight_pos ht')
  have h3 := h1 (left_mem_Icc.2 hu.1.le) (right_mem_Icc.2 hu.1.le) hu.1
  have h4 := h2 (left_mem_Icc.2 hu.2.le) (right_mem_Icc.2 hu.2.le) hu.2
  simp only [beta_zero, mul_zero, sub_zero, ← hm] at h3 h4
  refine (strictMonoOn_beta hρ').lt_iff_lt ⟨hu.1.le, hu.2.le⟩ ⟨hu'.1.le, hu'.2.le⟩ |>.1 ?_
  linarith

/-- A nonzero polynomial of degree at most `n` cannot alternate in sign at `n + 2` points. -/
lemma no_alternation {Q : Polynomial ℝ} {n : ℕ} (hQ : Q.natDegree ≤ n) {x : ℕ → ℝ}
    (hx : StrictMono x) (h : ∀ j ≤ n + 1, 0 < (-1 : ℝ) ^ j * Q.eval (x j)) : False := by
  have hroot : ∀ j : ℕ, ∃ r, j ≤ n → r ∈ Ioo (x j) (x (j + 1)) ∧ Q.eval r = 0 := by
    intro j
    by_cases hj : j ≤ n
    · have h1 := h j (by omega)
      have h2 := h (j + 1) (by omega)
      have hlt := hx (Nat.lt_succ_self j)
      have hcont : ContinuousOn (fun t => (-1 : ℝ) ^ j * Q.eval t) (Icc (x j) (x (j + 1))) :=
        (continuous_const.mul Q.continuous).continuousOn
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hlt.le hcont
        (show (0 : ℝ) ∈ Ioo _ _ from ⟨by rw [pow_succ] at h2; linarith, h1⟩)
      exact ⟨r, fun _ => ⟨hr, (mul_eq_zero.1 hr0).resolve_left (pow_ne_zero _ (by norm_num))⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose r hr using hroot
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    have := h 0 (by omega)
    simp at this
  have hinj : InjOn r (Finset.range (n + 1) : Finset ℕ) := by
    have hlt : ∀ i j, i < j → j ≤ n → r i < r j := fun i j hij hj =>
      ((hr i (by omega)).1.2.trans_le (hx.monotone hij)).trans (hr j hj).1.1
    intro i hi j hj hij
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hi))
    have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hj))
    rcases lt_trichotomy i j with h0 | h0 | h0
    · exact absurd hij (hlt i j h0 hj').ne
    · exact h0
    · exact absurd hij (hlt j i h0 hi').ne'
  have hsub : (Finset.range (n + 1)).image r ⊆ Q.roots.toFinset := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
    exact (hr j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
  have h2 := (Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q)
  omega

/-- The oscillation of `2 + x + sin x / 2` keeps the reciprocal error above `1 / (4 * T ^ 2)`. -/
lemma le_of_isClose_sin {n : ℕ} (hn : 1 ≤ n) {E : ℝ}
    (h : IsClose (fun x => 2 + x + sin x / 2) n E) :
    1 / (4 * (3 + π * (n + 1 + 1 / 2)) ^ 2) ≤ E := by
  obtain ⟨hE, Q, hQ, h⟩ := h
  by_contra! hcon
  set T := 3 + π * ((n : ℝ) + 1 + 1 / 2) with hT
  have hπ := pi_pos
  have hT1 : 1 ≤ T := by
    have : 0 ≤ π * ((n : ℝ) + 1 + 1 / 2) := by positivity
    linarith
  have hx : StrictMono fun j : ℕ => π * ((j : ℝ) + 1 / 2) := fun i j hij => by
    have : (i : ℝ) < j := Nat.cast_lt.2 hij
    exact mul_lt_mul_of_pos_left (by linarith) hπ
  refine no_alternation (Q := Q - Polynomial.C 2 - Polynomial.X) (n := n) ?_ hx fun j hj => ?_
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hQ ?_)) (Polynomial.natDegree_X_le.trans hn))
    rw [Polynomial.natDegree_C]; exact Nat.zero_le n
  · set x := π * ((j : ℝ) + 1 / 2) with hxdef
    have hx0 : 0 ≤ x := by positivity
    have hsin : sin x = (-1) ^ j := by
      rw [hxdef, show π * ((j : ℝ) + 1 / 2) = j * π + π / 2 by ring, sin_add_pi_div_two,
        cos_nat_mul_pi]
    have hxT : x + 3 ≤ T := by
      have : (j : ℝ) ≤ n + 1 := by exact_mod_cast hj
      have := mul_le_mul_of_nonneg_left (show (j : ℝ) + 1 / 2 ≤ n + 1 + 1 / 2 by linarith) hπ.le
      linarith
    have hs1 := neg_one_le_sin x
    have hs2 := sin_le_one x
    have hF0 : 0 < 2 + x + sin x / 2 := by linarith
    have hFT : 2 + x + sin x / 2 ≤ T := by linarith
    have h1 : E ≤ 1 / (2 * (2 + x + sin x / 2)) := by
      refine hcon.le.trans (one_div_le_one_div_of_le (by positivity) ?_)
      nlinarith
    have h2 : |2 + x + sin x / 2 - Q.eval x| ≤ 2 * E * (2 + x + sin x / 2) ^ 2 := h x hx0 h1
    have h3 : 2 * E * (2 + x + sin x / 2) ^ 2 < 1 / 2 := by
      have h4 : (2 + x + sin x / 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hF0.le hFT 2
      rw [lt_div_iff₀ (by positivity)] at hcon
      nlinarith [mul_le_mul_of_nonneg_left h4 hE]
    have h5 := abs_lt.1 (h2.trans_lt h3)
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    rw [hsin] at h5
    rcases neg_one_pow_eq_or ℝ j with h6 | h6 <;> rw [h6] at h5 ⊢ <;> linarith [h5.1, h5.2]

/-- The Taylor coefficients of `exp (z ^ 2 + z)`. -/
noncomputable def expCoeff (k : ℕ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal k,
    (if Even p.1 then 1 / ((p.1 / 2).factorial : ℝ) else 0) * (1 / (p.2.factorial : ℝ))

lemma expCoeff_nonneg (k : ℕ) : 0 ≤ expCoeff k :=
  Finset.sum_nonneg fun p _ => mul_nonneg (by split_ifs <;> positivity) (by positivity)

lemma expCoeff_zero : expCoeff 0 = 1 := by simp [expCoeff]

lemma hasSum_exp (z : ℂ) : HasSum (fun k : ℕ => ((1 / (k.factorial : ℝ) : ℝ) : ℂ) * z ^ k)
    (Complex.exp z) := by
  have := NormedSpace.expSeries_div_hasSum_exp z
  rw [← Complex.exp_eq_exp_ℂ] at this
  refine this.congr_fun fun k => ?_
  push_cast; ring

lemma hasSum_exp_sq_add (z : ℂ) :
    HasSum (fun k => (expCoeff k : ℂ) * z ^ k) (Complex.exp (z ^ 2 + z)) := by
  have h1 : HasSum (fun k : ℕ => (((if Even k then 1 / ((k / 2).factorial : ℝ) else 0 : ℝ)) : ℂ)
      * z ^ k) (Complex.exp (z ^ 2)) := by
    have hinj : Function.Injective fun i : ℕ => 2 * i := fun i j h => by simpa using h
    refine (hinj.hasSum_iff fun k hk => ?_).1 ((hasSum_exp (z ^ 2)).congr_fun fun k => ?_)
    · have : ¬ Even k := fun ⟨m, hm⟩ => hk ⟨m, by simp only; omega⟩
      rw [ite_eq_right this]; simp
    · simp only [Function.comp_apply]
      rw [ite_eq_left (even_two_mul k), Nat.mul_div_cancel_left _ two_pos, pow_mul]
  have h2 := hasSum_exp z
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm h1.summable.norm h2.summable.norm
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1.summable.norm
    h2.summable.norm
  rw [h1.tsum_eq, h2.tsum_eq, ← Complex.exp_add] at he
  rw [he]
  refine hs.of_norm.hasSum.congr_fun fun k => ?_
  rw [expCoeff]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.1 hp, pow_add]
  ring

end ErdosReddyReciprocal
