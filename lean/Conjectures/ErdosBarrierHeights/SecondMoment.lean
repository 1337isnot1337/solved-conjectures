import Conjectures.ErdosBarrierHeights.Moments
import Conjectures.ErdosBarrierHeights.Chances

/-!
# The moment bounds (6) for the number of successful shifts

With `N = ⌊ξ T⌋`, `t = ⌈log (2 N) / log b⌉`, the primes between `P₀` and `X ^ (1 / U)` and the
product cutoff `X ^ (1 / 8)`, the number `S` of successful shifts has mean within a factor `1 ± δ`
of `N q`, and its off-diagonal second moment is at most `(1 + δ) (N q)²`.
-/

namespace ErdosBarrierHeights

open Filter Finset
open HallTenenbaumMinimum (pool mem_pool exp_neg_le_one_sub sum_inv_sq_le sum_inv_pool_bounds
  sum_log_pool_le)
open scoped Topology

variable {P : Finset ℕ} {P₀ : ℕ}

theorem avoid_all_ge (hP : ∀ p ∈ P, p.Prime) (hP₀ : 1 ≤ P₀) (hPP : ∀ p ∈ P, P₀ < p) :
    Real.exp (-∑ p ∈ P, 1 / (p : ℝ) - 1 / P₀) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  calc _ ≤ Real.exp (∑ p ∈ P, (-(1 / (p : ℝ)) - (1 / (p : ℝ)) ^ 2)) := by
        apply Real.exp_le_exp.2
        have := sum_inv_sq_le hP₀ P hPP
        rw [sum_sub_distrib, sum_neg_distrib]
        simp_rw [div_pow, one_pow]
        linarith
    _ = ∏ p ∈ P, Real.exp (-(1 / (p : ℝ)) - (1 / (p : ℝ)) ^ 2) := Real.exp_sum _ _
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p hp => by
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
        exact exp_neg_le_one_sub (by positivity)
          (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)

/-- The restricted symmetric sum loses only the collisions and the large products. -/
theorem goodSets_sum_ge (hP : ∀ p ∈ P, p.Prime) (hP₀ : 1 ≤ P₀) (hPP : ∀ p ∈ P, P₀ < p) {Q α v : ℝ}
    (hQ : 1 < Q) (hα : 0 < α) {t : ℕ} (ht : 1 ≤ t) (hlam : 0 < ∑ p ∈ P, 1 / (p : ℝ))
    (htα : (t : ℝ) ≤ 2 * α * ∑ p ∈ P, 1 / (p : ℝ))
    (hv : (∑ p ∈ P, Real.log p / p) / Real.log Q ≤ v) :
    (1 - 2 * α ^ 2 / P₀ - 2 * α * v) * ((∑ p ∈ P, 1 / (p : ℝ)) ^ t / t.factorial) ≤
      ∑ B ∈ goodSets P t Q, ∏ p ∈ B, 1 / (p : ℝ) := by
  set l := ∑ p ∈ P, 1 / (p : ℝ) with hl
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hP0 : (0 : ℝ) < P₀ := by exact_mod_cast hP₀
  have h1 := esym_restricted_ge P (fun p hp => (hP p hp).one_lt.le) k hQ
  have h2 := esym_ge P (x := fun p => 1 / (p : ℝ)) (fun p _ => by positivity) (k + 1)
  rw [← hl] at h1 h2
  have hfac : (0 : ℝ) < (k + 1).factorial := by positivity
  have hsq : ∑ p ∈ P, (1 / (p : ℝ)) ^ 2 ≤ 1 / (P₀ : ℝ) := by
    simp_rw [div_pow, one_pow]; exact sum_inv_sq_le hP₀ P hPP
  have h3 : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) * l ^ (k + 1 - 2) ≤ 4 * α ^ 2 * l ^ (k + 1) := by
    rcases k with - | k
    · simp; positivity
    · have h4 : ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + 1 : ℕ) - 1) ≤ (2 * α * l) ^ 2 := by
        have h5 : ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * α * l) ^ 2 := by gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1 + 1)]
      calc _ ≤ (2 * α * l) ^ 2 * l ^ (k + 1 + 1 - 2) := by gcongr
        _ = 4 * α ^ 2 * l ^ (k + 1 + 1) := by
            rw [show k + 1 + 1 - 2 = k by omega]; ring
  have h6 : (1 - 2 * α ^ 2 / P₀) * (l ^ (k + 1) / (k + 1).factorial) ≤
      Erdos301Density.esym P (k + 1) (fun p => 1 / (p : ℝ)) := by
    rw [← mul_div_assoc, div_le_iff₀ hfac, mul_comm _ ((k + 1).factorial : ℝ)]
    refine le_trans ?_ h2
    have h0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) * l ^ (k + 1 - 2) := by
      push_cast; rw [add_sub_cancel_right]; positivity
    have h7 : (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) * l ^ (k + 1 - 2)) *
        ∑ p ∈ P, (1 / (p : ℝ)) ^ 2 ≤ 4 * α ^ 2 * l ^ (k + 1) * (1 / P₀) :=
      mul_le_mul h3 hsq (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h8 : 2 * α ^ 2 / P₀ * l ^ (k + 1) = 4 * α ^ 2 * l ^ (k + 1) * (1 / P₀) / 2 := by ring
    linarith
  have h9 : l ^ k / k.factorial ≤ 2 * α * (l ^ (k + 1) / (k + 1).factorial) := by
    rw [Nat.factorial_succ, pow_succ, Nat.cast_mul, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ l ^ k * k.factorial := by positivity
    calc l ^ k * (((k + 1 : ℕ) : ℝ) * k.factorial) = (k + 1 : ℕ) * (l ^ k * k.factorial) := by ring
      _ ≤ 2 * α * l * (l ^ k * k.factorial) := by gcongr
      _ = _ := by ring
  have hv0 : 0 ≤ (∑ p ∈ P, Real.log p / p) / Real.log Q := div_nonneg
    (sum_nonneg fun p _ => by positivity) (Real.log_pos hQ).le
  have h10 : (∑ p ∈ P, Real.log p / p) / Real.log Q * (l ^ k / k.factorial) ≤
      v * (2 * α * (l ^ (k + 1) / (k + 1).factorial)) := by gcongr; exact hv0.trans hv
  unfold goodSets
  refine le_trans ?_ h1
  linarith

/-- Replacing `1 / p` by `1 / (p - 2)` changes the mass by `O(1 / P₀)`. -/
theorem sum_inv_sub_two_le (hP5 : ∀ p ∈ P, 4 < p) (hP₀ : 1 ≤ P₀) (hPP : ∀ p ∈ P, P₀ < p) :
    ∑ p ∈ P, 1 / ((p : ℝ) - 2) ≤ ∑ p ∈ P, 1 / (p : ℝ) + 4 / P₀ := by
  have h1 := mul_le_mul_of_nonneg_left (sum_inv_sq_le hP₀ P hPP) (show (0 : ℝ) ≤ 4 by norm_num)
  calc _ ≤ ∑ p ∈ P, (1 / (p : ℝ) + 4 * (1 / (p : ℝ) ^ 2)) := by
        refine sum_le_sum fun p hp => ?_
        have : (4 : ℝ) < p := by exact_mod_cast hP5 p hp
        rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by linarith) (by positivity)]
        field_simp
        nlinarith
    _ = ∑ p ∈ P, 1 / (p : ℝ) + 4 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2 := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by linarith [show (4 : ℝ) * (1 / P₀) = 4 / P₀ by ring]

theorem pow_mass_le {l a α : ℝ} (hl : 1 ≤ l) (ha : 0 ≤ a) {t : ℕ} (ht : (t : ℝ) ≤ 2 * α * l) :
    (l + a) ^ t / t.factorial ≤ l ^ t / t.factorial * Real.exp (2 * α * a) := by
  have hl0 : 0 < l := by linarith
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc (l + a) ^ t = l ^ t * (1 + a / l) ^ t := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ l ^ t * Real.exp (a / l) ^ t := by
        have := Real.add_one_le_exp (a / l)
        gcongr; linarith
    _ = l ^ t * Real.exp (t * (a / l)) := by rw [Real.exp_nat_mul]
    _ ≤ _ := by
        have : (t : ℝ) * (a / l) ≤ 2 * α * l * (a / l) := by gcongr
        rw [show 2 * α * l * (a / l) = 2 * α * a by field_simp] at this
        gcongr

/-- The scale `T` is smaller than any power of `X`. -/
theorem scale_sq_small {b : ℝ} (hb : 1 < b) (K : ℝ) (hK : 0 < K) : ∀ᶠ X : ℕ in atTop,
    K * divisorScale b (Real.log (Real.log X)) ^ 2 * (X : ℝ) ^ (3 / 8 : ℝ) ≤ X := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := ((isLittleO_log_rpow_rpow_atTop (2 * kappa b)
    (show (0 : ℝ) < 5 / 8 by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (show (0 : ℝ) < 1 / K by positivity)
  filter_upwards [h1, (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1,
    hlog.eventually_gt_atTop 0, eventually_ge_atTop 1] with X h2 hL hX1 hX
  simp only [Function.comp] at h2 hL
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
  have h3 : divisorScale b (Real.log (Real.log X)) ^ 2 ≤ Real.log X ^ (2 * kappa b) := by
    have hβ := betaExp_pos hb
    have h4 : divisorScale b (Real.log (Real.log X)) ≤ Real.log X ^ kappa b := by
      unfold divisorScale
      rw [Real.rpow_def_of_pos hX1, mul_comm (kappa b)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith))
    calc _ ≤ (Real.log X ^ kappa b) ^ 2 := by
          have := (divisorScale_pos (b := b) (show 0 < Real.log (Real.log X) by linarith)).le
          gcongr
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX1.le]; congr 1; push_cast; ring
  calc _ ≤ K * (1 / K * (X : ℝ) ^ (5 / 8 : ℝ)) * (X : ℝ) ^ (3 / 8 : ℝ) := by
        gcongr; exact h3.trans h2
    _ = (X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := by field_simp
    _ = X := by rw [← Real.rpow_add hX0]; norm_num

end ErdosBarrierHeights
