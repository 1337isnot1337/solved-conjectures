import Conjectures.ErdosRuzsaPrimeCovers.Defs
import Mathlib.Analysis.PSeries

/-!
# Prime reciprocal sums from Mertens' product theorem

* `Vsel_ge_exp`: if the reciprocal sum of the selected primes is at most `K`, then
  `V ≥ e^{-K-2}` (sparse-gaps, before (3)).
* `recip_interval_le` and `recip_interval_ge`: Mertens' estimate
  `∑_{y < p ≤ z} 1/p = log (log z / log y) + O(1 / log y)`, derived from the hypothesis
  `MertensProductTheorem`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

theorem log_one_sub_ge {x : ℝ} (h1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.add_one_le_exp (x + 2 * x ^ 2)
  have hpos : 0 < Real.exp (x + 2 * x ^ 2) := exp_pos _
  have e : Real.exp (-x - 2 * x ^ 2) = 1 / Real.exp (x + 2 * x ^ 2) := by
    rw [show -x - 2 * x ^ 2 = -(x + 2 * x ^ 2) by ring, Real.exp_neg, one_div]
  rw [e, div_le_iff₀ hpos]
  nlinarith

theorem abs_log_one_add_le {θ : ℝ} (h : |θ| ≤ 1 / 2) : |Real.log (1 + θ)| ≤ 2 * |θ| := by
  have hθ := abs_le.1 h
  rw [abs_le]
  constructor
  · rcases le_or_gt 0 θ with h0 | h0
    · have : 0 ≤ Real.log (1 + θ) := Real.log_nonneg (by linarith)
      have : 0 ≤ |θ| := abs_nonneg θ
      linarith
    · have h2 := log_one_sub_ge (x := -θ) (by linarith)
      rw [abs_of_neg h0]
      have e : 1 - -θ = 1 + θ := by ring
      rw [e] at h2
      nlinarith
  · have := Real.log_le_sub_one_of_pos (show 0 < 1 + θ by linarith)
    have : θ ≤ |θ| := le_abs_self θ
    have : 0 ≤ |θ| := abs_nonneg θ
    linarith

theorem log_prod_one_sub (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) = ∑ p ∈ S, Real.log (1 - 1 / (p : ℝ)) :=
  Real.log_prod fun p hp => (one_sub_inv_pos (hS p hp)).ne'

/-- `∑_S 1/p ≤ -log ∏_S (1 - 1/p)`. -/
theorem sum_recip_le_neg_log (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, 1 / (p : ℝ) ≤ -Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) := by
  rw [log_prod_one_sub S hS, ← sum_neg_distrib]
  apply sum_le_sum; intro p hp
  have := Real.log_le_sub_one_of_pos (one_sub_inv_pos (hS p hp))
  linarith

/-- `-log ∏_S (1 - 1/p) ≤ ∑_S 1/p + 4/(k+1)` when every prime of `S` exceeds `k`. -/
theorem neg_log_le_sum_recip (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k : ℕ)
    (hk : ∀ p ∈ S, k < p) :
    -Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤ ∑ p ∈ S, 1 / (p : ℝ) + 4 / (k + 1) := by
  rw [log_prod_one_sub S hS, ← sum_neg_distrib]
  have h1 : ∀ p ∈ S, -Real.log (1 - 1 / (p : ℝ)) ≤ 1 / p + 2 * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have h := log_one_sub_ge (x := 1 / (p : ℝ))
      (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have e : (1 / (p : ℝ)) ^ 2 = ((p : ℝ) ^ 2)⁻¹ := by rw [one_div, inv_pow]
    rw [e] at h
    linarith
  refine le_trans (sum_le_sum h1) ?_
  rw [sum_add_distrib, ← mul_sum]
  have hsub : S ⊆ Ioo k (S.sup id + 1) := by
    intro p hp
    rw [mem_Ioo]
    exact ⟨hk p hp, Nat.lt_succ_of_le (le_sup (f := id) hp)⟩
  have h2 : ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / (k + 1) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity) ?_
    exact_mod_cast sum_Ioo_inv_sq_le k (S.sup id + 1)
  have e : (4 : ℝ) / (k + 1) = 2 * (2 / (k + 1)) := by ring
  rw [e]
  linarith

/-- If the selected primes have reciprocal sum at most `K`, then `V ≥ e^{-K-2}`. -/
theorem Vsel_ge_exp (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {K : ℝ}
    (hK : ∑ p ∈ P, 1 / (p : ℝ) ≤ K) (y : ℝ) : Real.exp (-K - 2) ≤ Vsel P y := by
  classical
  have hS : ∀ p ∈ (primesLe y).filter (· ∈ P), p.Prime := fun p hp => hP p (mem_filter.1 hp).2
  have h1 := neg_log_le_sum_recip _ hS 1 fun p hp => (hS p hp).one_lt
  have h2 : ∑ p ∈ (primesLe y).filter (· ∈ P), 1 / (p : ℝ) ≤ K := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity) hK
    intro p hp; exact (mem_filter.1 hp).2
  have hV : Vsel P y = ∏ p ∈ (primesLe y).filter (· ∈ P), (1 - 1 / (p : ℝ)) := by
    unfold Vsel; rfl
  rw [hV, ← Real.exp_log (prod_one_sub_pos _ hS)]
  apply Real.exp_le_exp.2
  push_cast at h1
  rw [show (4 : ℝ) / (1 + 1) = 2 by norm_num] at h1
  linarith

/-- **Mertens' theorem over an interval**, from the product theorem:
`log ∏_{y < p ≤ z} (1 - 1/p) = -log (log z / log y) + O(1 / log y)`. -/
theorem mertens_interval (hM : MertensProductTheorem) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z → 2 * C ≤ Real.log y →
      |Real.log (∏ p ∈ (primesLe z).filter (fun p : ℕ => y < p), (1 - 1 / (p : ℝ))) +
        Real.log (Real.log z / Real.log y)| ≤ 4 * C / Real.log y := by
  obtain ⟨C, hC⟩ := hM
  have hC0 : 0 ≤ C := by
    have h := hC 2 le_rfl
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := le_trans (abs_nonneg _) h
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hl)
  refine ⟨C, hC0, fun y z hy hyz hCy => ?_⟩
  set A : ℝ → ℝ := fun x => ∏ p ∈ primesLe x, (1 - 1 / (p : ℝ))
  have hApos : ∀ x, 0 < A x := fun x =>
    prod_one_sub_pos _ fun p hp => Nat.prime_of_mem_primesBelow hp
  have hy0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hz0 : 0 < Real.log z := Real.log_pos (by linarith)
  have hlyz : Real.log y ≤ Real.log z := Real.log_le_log (by linarith) hyz
  -- splitting the product
  have hsplit : A z = A y * ∏ p ∈ (primesLe z).filter (fun p : ℕ => y < p),
      (1 - 1 / (p : ℝ)) := by
    simp only [A]
    rw [← prod_filter_mul_prod_filter_not (primesLe z) (fun p : ℕ => (p : ℝ) ≤ y)]
    congr 1
    · apply prod_congr _ fun _ _ => rfl
      ext p
      rw [mem_filter, mem_primesLe (by linarith), mem_primesLe (by linarith)]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 hyz⟩, h2⟩
    · apply prod_congr _ fun _ _ => rfl
      ext p; simp only [mem_filter, not_le]
  set R := ∏ p ∈ (primesLe z).filter (fun p : ℕ => y < p), (1 - 1 / (p : ℝ))
  set g := Real.exp eulerMascheroniConstant
  have hg : 0 < g := exp_pos _
  set θy := A y * g * Real.log y - 1
  set θz := A z * g * Real.log z - 1
  have hθy : |θy| ≤ 1 / 2 := by
    refine le_trans (hC y hy) ?_
    rw [div_le_iff₀ hy0]; linarith
  have hθz : |θz| ≤ 1 / 2 := by
    refine le_trans (hC z (le_trans hy hyz)) ?_
    rw [div_le_iff₀ hz0]; linarith
  have hθy' : |θy| ≤ C / Real.log y := hC y hy
  have hθz' : |θz| ≤ C / Real.log y :=
    le_trans (hC z (le_trans hy hyz)) (div_le_div_of_nonneg_left hC0 hy0 hlyz)
  have hR : R = A z / A y := by rw [hsplit]; field_simp [(hApos y).ne']
  have key : Real.log R + Real.log (Real.log z / Real.log y) =
      Real.log (1 + θz) - Real.log (1 + θy) := by
    have e1 : 1 + θz = A z * g * Real.log z := by simp only [θz]; ring
    have e2 : 1 + θy = A y * g * Real.log y := by simp only [θy]; ring
    rw [e1, e2, hR, Real.log_div (hApos z).ne' (hApos y).ne',
      Real.log_div hz0.ne' hy0.ne', Real.log_mul (mul_pos (hApos z) hg).ne' hz0.ne',
      Real.log_mul (mul_pos (hApos y) hg).ne' hy0.ne', Real.log_mul (hApos z).ne' hg.ne',
      Real.log_mul (hApos y).ne' hg.ne']
    ring
  rw [key]
  have h1 := abs_log_one_add_le hθz
  have h2 := abs_log_one_add_le hθy
  calc |Real.log (1 + θz) - Real.log (1 + θy)|
      ≤ |Real.log (1 + θz)| + |Real.log (1 + θy)| := abs_sub _ _
    _ ≤ 2 * |θz| + 2 * |θy| := add_le_add h1 h2
    _ ≤ 2 * (C / Real.log y) + 2 * (C / Real.log y) := by linarith
    _ = 4 * C / Real.log y := by ring

/-- Upper Mertens estimate over an interval. -/
theorem recip_interval_le (hM : MertensProductTheorem) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z → C ≤ Real.log y →
      ∑ p ∈ (primesLe z).filter (fun p : ℕ => y < p), 1 / (p : ℝ) ≤
        Real.log (Real.log z / Real.log y) + C / Real.log y := by
  obtain ⟨C, hC0, h⟩ := mertens_interval hM
  refine ⟨4 * C, by positivity, fun y z hy hyz hCy => ?_⟩
  have hS : ∀ p ∈ (primesLe z).filter (fun p : ℕ => y < p), p.Prime :=
    fun p hp => Nat.prime_of_mem_primesBelow (mem_filter.1 hp).1
  have h1 := sum_recip_le_neg_log _ hS
  have h2 := (abs_le.1 (h y z hy hyz (by nlinarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ y)])))
  linarith [h2.1]

/-- Lower Mertens estimate over an interval. -/
theorem recip_interval_ge (hM : MertensProductTheorem) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z → C ≤ Real.log y →
      Real.log (Real.log z / Real.log y) - C / Real.log y ≤
        ∑ p ∈ (primesLe z).filter (fun p : ℕ => y < p), 1 / (p : ℝ) := by
  obtain ⟨C, hC0, h⟩ := mertens_interval hM
  refine ⟨4 * C + 4, by positivity, fun y z hy hyz hCy => ?_⟩
  have hy0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hS : ∀ p ∈ (primesLe z).filter (fun p : ℕ => y < p), p.Prime :=
    fun p hp => Nat.prime_of_mem_primesBelow (mem_filter.1 hp).1
  have hk : ∀ p ∈ (primesLe z).filter (fun p : ℕ => y < p), ⌊y⌋₊ < p := by
    intro p hp
    have := (mem_filter.1 hp).2
    exact (Nat.floor_lt (by linarith)).2 this
  have h1 := neg_log_le_sum_recip _ hS ⌊y⌋₊ hk
  have h2 := (abs_le.1 (h y z hy hyz (by linarith))).2
  have h3 : (4 : ℝ) / (⌊y⌋₊ + 1) ≤ 4 / Real.log y := by
    apply div_le_div_of_nonneg_left (by norm_num) hy0
    have := Nat.lt_floor_add_one y
    have := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
    linarith
  have e : (4 * C + 4) / Real.log y = 4 * C / Real.log y + 4 / Real.log y := by ring
  rw [e]
  linarith

end ErdosRuzsaPrimeCovers
