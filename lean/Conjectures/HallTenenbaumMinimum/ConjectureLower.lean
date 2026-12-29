import Conjectures.HallTenenbaumMinimum.Tau

/-!
# Hall–Tenenbaum minimum: consecutive integers, lower bound

The lower half of (1) of `PROOF.md` follows from `all_tau_theorem` on the interval `(x / 2, x]`.
-/

namespace HallTenenbaumMinimum

open Finset

/-- The minimum over `0 ≤ j < k` as a minimum over `Fin k`. -/
theorem range_inf'_eq {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ) :
    (range k).inf' ⟨0, mem_range.2 hk⟩ g =
      (univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, mem_univ _⟩ (fun j => g j) := by
  apply le_antisymm
  · exact le_inf' _ _ fun j _ => inf'_le _ (mem_range.2 j.2)
  · exact le_inf' _ _ fun j hj => inf'_le_of_le (b := ⟨j, mem_range.1 hj⟩) _ (mem_univ _) le_rfl

/-- The exponent `γ = k (2 ^ (1 / k) - 1)` of (1). -/
noncomputable def gammaK (k : ℕ) : ℝ := (k : ℝ) * ((2 : ℝ) ^ (1 / (k : ℝ)) - 1)

theorem gammaK_nonneg (k : ℕ) : 0 ≤ gammaK k := by
  unfold gammaK
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : 1 ≤ (2 : ℝ) ^ (1 / (k : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith

/-- **Lower bound of the Hall–Tenenbaum estimate** (1) of `PROOF.md`, proved by Hall and
Tenenbaum. -/
theorem hall_tenenbaum_lower (k : ℕ) (hk : 0 < k) : ∃ c x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x →
    c * x * (Real.log x ^ gammaK k * Real.log (Real.log x) ^ (-((k : ℝ) - 1) / 2)) ≤
      ∑ n ∈ Icc 1 ⌊x⌋₊, (range k).inf' ⟨0, mem_range.2 hk⟩
        (fun j => (((n + j).divisors.card : ℕ) : ℝ)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hinj : Function.Injective (fun j : Fin k => ((j : ℕ) : ℤ)) := fun i j hij =>
    Fin.ext (by simpa using hij)
  obtain ⟨c, C, x₁, hc, -, hall⟩ := all_tau_theorem hinj one_pos
  rw [Fintype.card_fin] at hall
  set e := -((k : ℝ) - 1) / 2 with he
  have he0 : e ≤ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [he]; linarith
  refine ⟨c / 2 * (2 : ℝ) ^ (-gammaK k), max (2 * x₁) (2 * Real.exp 2), by positivity,
    fun x hx => ?_⟩
  have hx1 : x₁ ≤ x / 2 := by have := le_max_left (2 * x₁) (2 * Real.exp 2); linarith
  have hx2 : 2 * Real.exp 2 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx2
  have hlx2 : 2 ≤ Real.log (x / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have hlx : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
  obtain ⟨h1, -⟩ := hall (x / 2) hx1 (x / 2) (by rw [Real.rpow_one]) le_rfl
  rw [add_halves] at h1
  have hsub : Ioc ⌊x / 2⌋₊ ⌊x⌋₊ ⊆ Icc 1 ⌊x⌋₊ := fun n hn => by
    obtain ⟨h2, h3⟩ := mem_Ioc.1 hn
    exact mem_Icc.2 ⟨by omega, h3⟩
  have hterm : ∀ n : ℕ, (univ : Finset (Fin k)).inf' univ_nonempty
      (fun i => (((((n : ℤ) + ((i : ℕ) : ℤ)).toNat.divisors.card : ℕ)) : ℝ)) =
      (range k).inf' ⟨0, mem_range.2 hk⟩ (fun j => (((n + j).divisors.card : ℕ) : ℝ)) := by
    intro n
    rw [range_inf'_eq hk]
    rfl
  simp only [hterm] at h1
  refine le_trans ?_ (h1.trans (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_))
  · -- comparing the logarithmic factors
    have hl1 : Real.log x / 2 ≤ Real.log (x / 2) := by
      have h2 := Real.log_div hxpos.ne' (two_ne_zero (α := ℝ))
      have h3 := Real.log_two_lt_d9
      linarith
    have hlx0 : 0 ≤ Real.log x := by linarith
    have hγ : Real.log x ^ gammaK k * (2 : ℝ) ^ (-gammaK k) ≤ Real.log (x / 2) ^ gammaK k := by
      calc Real.log x ^ gammaK k * (2 : ℝ) ^ (-gammaK k) = (Real.log x / 2) ^ gammaK k := by
            rw [Real.div_rpow hlx0 (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hl1 (gammaK_nonneg k)
    have hll : Real.log (Real.log x) ^ e ≤ Real.log (Real.log (x / 2)) ^ e :=
      Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hlx)
        he0
    have hp1 : 0 ≤ Real.log (Real.log x) ^ e := by
      have : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
      positivity
    calc c / 2 * (2 : ℝ) ^ (-gammaK k) * x *
          (Real.log x ^ gammaK k * Real.log (Real.log x) ^ e)
        = c * (x / 2) * ((Real.log x ^ gammaK k * (2 : ℝ) ^ (-gammaK k)) *
          Real.log (Real.log x) ^ e) := by ring
      _ ≤ c * (x / 2) * (Real.log (x / 2) ^ gammaK k * Real.log (Real.log (x / 2)) ^ e) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hγ hll hp1 (by positivity)
  · exact le_inf' _ _ fun j _ => by positivity

end HallTenenbaumMinimum
