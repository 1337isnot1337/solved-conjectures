import Conjectures.NemethSeberryShuNearFullCounting

/-! Passing from a rate for the normalized permanent to its logarithm. -/

namespace NemethSeberryShu

open Finset

/-- The near-full permanent factor approximates the determinant factor at a
uniform inverse-order rate. -/
def NearFullPermanentDeterminantRate : Prop :=
  ∃ D > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ S : Finset (ZMod q.val), S.card ∈ nearFullRowSums q.val →
      |((q.val : ℝ) ^ q.val * (normalizedCirculant S).permanent) / (q.val.factorial : ℝ) -
          Real.exp (logDeterminantCorrection S)| ≤ D / q.val

private theorem one_le_exp_logDeterminantCorrection {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.card ∈ nearFullRowSums p) :
    1 ≤ Real.exp (logDeterminantCorrection S) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hdensity := (le_div_iff₀ hp').1 (nearFullRowDensity hp hS).1
  have hk : (0 : ℝ) < S.card := by nlinarith
  have hnonempty : S.Nonempty := card_pos.mp (by exact_mod_cast hk)
  have hgap := nearFull_centeredFourier_bound S hS
  rw [← Real.exp_zero, Real.exp_le_exp, logDeterminantCorrection_eq_sum_mode hnonempty hgap]
  apply div_nonneg _ (by norm_num)
  have hcard : (S.card : ℝ) ≤ p := by exact_mod_cast (nearFullRowSums_lt hp hS).le
  have hquad : (0 : ℝ) ≤ (p : ℝ) / S.card - 1 :=
    sub_nonneg.mpr ((le_div_iff₀ hk).2 (by simpa only [one_mul] using hcard))
  refine add_nonneg hquad (sum_nonneg fun l _ => ?_)
  have hnorm := norm_nonneg (centeredFourier S l)
  have hupper := hgap l
  have hprod := mul_nonneg (sub_nonneg.mpr hupper) (show 0 ≤ 1 / 2 + ‖centeredFourier S l‖ by linarith)
  have hpos : 0 < 1 - ‖centeredFourier S l‖ ^ 2 := by nlinarith only [hprod]
  have hlog := Real.log_le_sub_one_of_pos hpos
  unfold logModeCorrection
  linarith

private theorem abs_log_sub_log_le_two_mul_abs_sub {x y : ℝ}
    (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) : |Real.log x - Real.log y| ≤ 2 * |x - y| := by
  have upper {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) :
      Real.log u - Real.log v ≤ 2 * |u - v| := by
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hu'.ne' hv'.ne', div_sub_one hv'.ne'] at h
    refine h.trans ((div_le_iff₀ hv').2 ?_)
    calc
      u - v ≤ |u - v| := le_abs_self _
      _ = (2 * |u - v|) * (1 / 2) := by ring
      _ ≤ (2 * |u - v|) * v := mul_le_mul_of_nonneg_left hv (by positivity)
  have h := upper hy hx
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, upper hx hy⟩

/-- The determinant factor is at least one, so the uniform rate passes to
logarithms on the eventual interval where both factors are at least one half. -/
theorem nearFullLogPermanentDeterminantRate_of_prefactor
    (hrate : NearFullPermanentDeterminantRate) : NearFullLogPermanentDeterminantRate := by
  obtain ⟨D, hD, N, hN⟩ := hrate
  obtain ⟨P, hP⟩ := exists_nat_ge (2 * D)
  refine ⟨2 * D, by positivity, max N P, fun q hq S hS => ?_⟩
  have hp : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hPq : (P : ℝ) ≤ q.val := by exact_mod_cast (show P ≤ q.val by omega)
  have hsmall : D / (q.val : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp).2 (by linarith)
  let x : ℝ := ((q.val : ℝ) ^ q.val * (normalizedCirculant S).permanent) / (q.val.factorial : ℝ)
  let y : ℝ := Real.exp (logDeterminantCorrection S)
  have hxy : |x - y| ≤ D / q.val := hN q (by omega) S hS
  have hy : 1 ≤ y := one_le_exp_logDeterminantCorrection S hS
  have hx : 1 / 2 ≤ x := by linarith [(abs_le.mp hxy).1]
  rw [normalizedLogPermanent_eq_matrix rfl, ← Real.log_exp (logDeterminantCorrection S)]
  calc
    |Real.log x - Real.log y| ≤ 2 * |x - y| := abs_log_sub_log_le_two_mul_abs_sub hx (by linarith)
    _ ≤ (2 * D) / q.val := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hxy (by norm_num)

end NemethSeberryShu
