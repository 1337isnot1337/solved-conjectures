import Conjectures.MubayiDeriv

/-! Root mass estimates for an optimal stop or continuing node.
One upper bound on E works for both shapes. -/
namespace LiuMubayiNonjump.Canopy

variable {t κ E F : ℝ}

theorem root_sharp (ht : 0 < t) (ht' : t < 1)
    (he : 0 ≤ E ∧ E ≤ 5/12) (hf : 0 ≤ F ∧ F ≤ 7*g/16)
    (hs : 3*(1-t)^2*F ≤ 3*(63/100)^2*(7*g/16))
    (hk : 3/4 ≤ κ)
    (eq : κ*(1-2*t) = (1-t)*(3*t-1)*E + 3*(1-t)^2*F) :
    43/100 < t ∧ t ≤ 1/2 ∧ (11/10 ≤ κ → 45/100 < t) := by
  have hi : t ≤ 1/2 := by
    by_contra! e
    have h₁ : 0 ≤ (1-t)*(3*t-1)*E :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) he.1
    have h₂ : 0 ≤ 3*(1-t)^2*F := mul_nonneg (by positivity) hf.1
    have h₃ : κ*(1-2*t) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith only [h₁,h₂,h₃,eq]
  have lo : 43/100 < t := by
    by_contra! le
    have h₁ := mul_le_mul_of_nonneg_left (show 1-2*(43/100) ≤ 1-2*t by linarith)
      (show 0 ≤ κ by linarith)
    have h₂ : (1-t)*(3*t-1) ≤ (1-43/100)*(3*(43/100)-1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ 4-3*(t+43/100) by linarith)]
    unfold g at hs
    linarith only [h₁, hk, eq, hs, mul_le_mul_of_nonneg_right h₂ he.1, he.2]
  refine ⟨lo,hi,?_⟩
  intro hp
  by_contra! le
  have h₁ := mul_le_mul_of_nonneg_left (show 1-2*(45/100) ≤ 1-2*t by linarith)
    (show 0 ≤ κ by linarith)
  have h₂ : (1-t)*(3*t-1) ≤ (1-45/100)*(3*(45/100)-1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ 4-3*(t+45/100) by linarith)]
  have h₃ := mul_le_mul_of_nonneg_right
    (show 3*(1-t)^2 ≤ 3*(57/100)^2 by nlinarith) hf.1
  unfold g at hf
  linarith only [h₁, hp, eq, h₃, hf.2, mul_le_mul_of_nonneg_right h₂ he.1, he.2]

theorem stop_sharp (ht : 0 ≤ t) (ht' : t ≤ 1) (hk : 3/4 ≤ κ)
    (opt : ∀ z, 0 ≤ z → z ≤ 1 → H z + κ*z*(1-z) ≤ H t + κ*t*(1-t)) :
    43/100 < t ∧ t ≤ 1/2 ∧ (11/10 ≤ κ → 45/100 < t) := by
  have test := opt (1/2) (by norm_num) (by norm_num)
  unfold H at test
  have lt : 0 < t := ht.lt_of_ne (by intro h; rw [← h] at test; linarith)
  have gt : t < 1 := ht'.lt_of_ne (by intro h; rw [h] at test; linarith)
  refine root_sharp (E := 5/12) (F := 0) lt gt (by norm_num)
    (by norm_num [g]) (by norm_num [g]) hk (root_identity lt gt ?_)
  intro z h₁ h₂
  have o := opt z h₁ h₂
  unfold H at o
  linarith only [o]

end LiuMubayiNonjump.Canopy
