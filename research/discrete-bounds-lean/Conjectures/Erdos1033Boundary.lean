import Conjectures.Erdos1033Maximum

/-!
# The four sides of the feasible polygon for triangle degree sums
-/

namespace Erdos1033

def Feasible (a c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ c ∧ yConst ≤ 1 + a + 2 * c ∧ a + c ≤ (yConst - 1 / 2) / 2

def OnEdge (a c : ℝ) : Prop :=
  a = 0 ∨ c = 0 ∨ 1 + a + 2 * c = yConst ∨ a + c = (yConst - 1 / 2) / 2

lemma Q_split (L a c : ℝ) :
    Q yConst L a c = (1 - a) * (2 * a + c) - W L * c ^ 2 -
      a * (1 + a + 2 * c - yConst) / L := by
  unfold Q U V F
  simp only [div_eq_mul_inv]
  ring

private lemma slanted_side {r c δ : ℝ} (hr : 0 ≤ r) (ht : r ≤ 52 / 100) (hc : 0 ≤ c)
    (hd : 18 / 1000 < δ) :
    0 < r * (1 + 2 * r + 2 * r ^ 2) * c ^ 2 +
      (δ - r * (1 / 2 - 3 * δ)) * c + δ * (1 / 2 + δ + 2 * r * δ) := by
  have hd0 : 0 < δ := by linarith
  have hlin : -(42 / 100) * r ≤ δ - r * (1 / 2 - 3 * δ) := by
    nlinarith
  have hq : 24 / 5 * r ^ 2 ≤ r * (1 + 2 * r + 2 * r ^ 2) := by
    have hp : 0 ≤ r * (2 * (r - 7 / 10) ^ 2 + 1 / 50) := by positivity
    linarith
  have h0 : 18 / 1000 * (518 / 1000) ≤ δ * (1 / 2 + δ + 2 * r * δ) := by
    have hm : 0 ≤ 2 * r * δ := by positivity
    nlinarith [mul_nonneg hd0.le hm]
  have hs := sq_nonneg (r * c - 7 / 160)
  linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg c),
    mul_le_mul_of_nonneg_right hlin hc]

theorem Q_lt_half_edge {L a c : ℝ} (hL : 1 ≤ L) (hL' : L ≤ 152 / 100)
    (hf : Feasible a c) (he : OnEdge a c) : Q yConst L a c < 1 / 2 := by
  obtain ⟨ha, hc, hl, hu⟩ := hf
  have hp : 0 < L := by linarith
  have hw : 0 ≤ W L * c ^ 2 := by unfold W; positivity
  have hd : 0 ≤ a * (1 + a + 2 * c - yConst) / L :=
    div_nonneg (mul_nonneg ha (sub_nonneg.mpr hl)) hp.le
  rcases he with he | he | he | he
  · subst a
    rw [Q_split]
    linarith [yConst_lt]
  · subst c
    rw [Q_split]
    have he1 : a < 1 / 2 := by linarith [yConst_lt]
    nlinarith [sq_pos_of_pos (sub_pos.mpr he1)]
  · rw [Q_split]
    have haux : (1 - a) * (2 * a + c) ≤ (yConst + 2) ^ 2 / 24 := by
      rw [← he]
      nlinarith [sq_nonneg (6 * (1 - a) - ((1 + a + 2 * c) + 2))]
    have hstrict : (yConst + 2) ^ 2 / 24 < 1 / 2 := by
      nlinarith [yConst_gt, yConst_lt]
    linarith
  · have ha' : a = 1 / 2 - deltaConst - c := by unfold deltaConst; linarith
    have ht := boundary_identity L (L - 1) c deltaConst (by ring) hp.ne'
    rw [show 3 / 2 - 2 * deltaConst = yConst by unfold deltaConst; ring, ← ha'] at ht
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ hp.le
    rw [ht]
    exact slanted_side (by linarith) (by linarith) hc (by linarith [deltaConst_bounds.1])

theorem Q_lt_half_small {L a c : ℝ} (hL : 1 ≤ L) (hL' : L ≤ 152 / 100)
    (hd : 0 < detQ L) (hc : 0 ≤ c) : Q yConst L a c < 1 / 2 := by
  have hp : 0 < L := by linarith
  have h32 : 3 / 2 < L := by
    by_contra! hh
    have hmul := mul_pos (sq_pos_of_pos hp) hd
    rw [detQ_formula hp.ne'] at hmul
    linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp.le 3)
      (show 2 * L - 3 ≤ 0 by linarith), sq_nonneg (L - 2)]
  have hb : 0 < 2 * U L - F yConst L ^ 2 := by
    apply pos_of_mul_pos_right _ (sq_nonneg L)
    rw [show L ^ 2 * (2 * U L - F yConst L ^ 2) =
        (6 - 4 * yConst) * L - (yConst - 1) ^ 2 by unfold U F; field_simp; ring]
    nlinarith [yConst_gt, yConst_lt]
  have hv : 0 < F yConst L * V L - 2 * U L := by
    apply pos_of_mul_pos_right _ (sq_nonneg L)
    rw [show L ^ 2 * (F yConst L * V L - 2 * U L) =
        -2 * L ^ 2 + (yConst + 1) * L + 2 * yConst - 2 by unfold U V F; field_simp; ring]
    nlinarith [yConst_gt, mul_nonneg (sub_nonneg.mpr hL') hp.le]
  have hu : 0 < U L := by unfold U; positivity
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ 4 * U L by positivity)
  rw [four_U_half_sub_Q]
  positivity

end Erdos1033
