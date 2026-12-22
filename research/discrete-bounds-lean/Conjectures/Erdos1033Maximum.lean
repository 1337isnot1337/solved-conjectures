import Conjectures.Erdos1033ScalarOpt

/-!
# Large ratios and the value at the optimizer
-/

namespace Erdos1033

theorem detQ_formula {L : ℝ} (h : L ≠ 0) :
    L ^ 2 * detQ L = 16 * L ^ 4 - 24 * L ^ 3 - L ^ 2 + 4 * L - 4 := by
  unfold detQ U V W
  field_simp
  ring

lemma detQ_large {L : ℝ} (h : 152 / 100 ≤ L) : 0 < detQ L := by
  have hp : 0 < L := by linarith
  apply pos_of_mul_pos_right _ (sq_nonneg L)
  rw [detQ_formula hp.ne']
  let z := L - 152 / 100
  have hz : 0 ≤ z := sub_nonneg.mpr h
  rw [show L = z + 152 / 100 by dsimp [z]; ring]
  ring_nf
  positivity

lemma Rpoly_large {L : ℝ} (h : 152 / 100 ≤ L) : 0 ≤ Rpoly yConst L := by
  have hc : 0 < b3 yConst := by linarith [b3_bounds.1]
  have hl : L1 < 152 / 100 := by
    have hpos := Rpoly_152_pos
    rw [Rpoly_factor] at hpos
    exact sub_pos.mp (pos_of_mul_pos_right hpos (by positivity))
  rw [Rpoly_factor]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (hl.le.trans h))

lemma two_squares (L a c : ℝ) :
    4 * U L * detQ L * (1 / 2 - Q yConst L a c) =
      detQ L * (2 * U L * a + V L * c - F yConst L) ^ 2 +
      (detQ L * c + V L * F yConst L - 2 * U L) ^ 2 +
      2 * U L * (detQ L - 2 * (W L * (F yConst L) ^ 2 + U L - V L * F yConst L)) := by
  unfold Q detQ
  ring

theorem Q_le_half_large {L : ℝ} (hL : 152 / 100 ≤ L) (a c : ℝ) :
    Q yConst L a c ≤ 1 / 2 := by
  have h := Rpoly_large hL
  have hp : 0 < L := by linarith
  have hd := detQ_large hL
  have hu : 0 < U L := by unfold U; positivity
  rw [Rpoly_eq_unconstrained hp.ne'] at h
  have hdiff := nonneg_of_mul_nonneg_right h (by positivity)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * U L * detQ L by positivity)
  rw [two_squares]
  positivity

theorem Q_at_opt : Q yConst L0 aOpt cOpt = 1 / 2 := by
  have hd : detQ L0 ≠ 0 := by linarith [detQ_L0_bounds.1]
  have hl : L0 ≠ 0 := by linarith [L0_bounds.1]
  have he := Rpoly_opt
  rw [Rpoly_eq_unconstrained hl] at he
  have hr := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hl)
  have hval : detQ L0 * Q yConst L0 aOpt cOpt =
      W L0 * (F yConst L0) ^ 2 + U L0 - V L0 * F yConst L0 := by
    unfold Q aOpt cOpt
    field_simp
    unfold detQ
    ring
  apply mul_left_cancel₀ hd
  linarith

theorem mean_degree_eq_half :
    aOpt * DOpt + (1 - aOpt) * tOpt + sOpt * (pOpt - xOpt) = 1 / 2 :=
  mean_degree_eq_Q.trans Q_at_opt

end Erdos1033
