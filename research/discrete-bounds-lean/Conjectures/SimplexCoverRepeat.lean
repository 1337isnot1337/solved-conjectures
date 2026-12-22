import Conjectures.SimplexCoverLevels

/-!
# Combining four-dimensional and one-dimensional blocks

Use the same margin in both kinds of block. This loses a little on at
most three coordinates and gives a single threshold in every dimension.
-/
namespace SimplexSphereCover
noncomputable section

abbrev Block (n : ℕ) := Fin (n / 4) ⊕ Fin (n % 4)

def blockSize (n : ℕ) : Block n → ℕ := Sum.elim (fun _ ↦ 4) (fun _ ↦ 1)

lemma card_directions (n : ℕ) : Fintype.card (Directions (blockSize n)) = n := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [Fintype.sum_sum_type]
  change (∑ _ : Fin (n/4), (4:ℕ)) + (∑ _ : Fin (n%4), (1:ℕ)) = n
  simp
  omega

lemma block_margin (n : ℕ) : ∀ j, AbsoluteMargin (blockSize n j) cubeMargin := by
  rintro (i | j)
  · exact cube_absolute_margin
  · exact singleton_margin

def threshold (n : ℕ) : ℝ :=
  cubeMargin / (Real.sqrt (Fintype.card (Block n)) + 2)

lemma threshold_nonneg (n : ℕ) : 0 ≤ threshold n :=
  div_nonneg cubeMargin_nonneg (by positivity)

lemma threshold_le (n : ℕ) : threshold n ≤ 1 := by
  have h : cubeMargin ≤ 1 := le_of_sq_le_sq (by rw [cubeMargin_sq]; norm_num) zero_le_one
  unfold threshold
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.sqrt_nonneg (Fintype.card (Block n))]

theorem sphereCover_repeat (n : ℕ) :
    ∃ C : Fin (n+1) → Set (Euc n),
      IsSphereCover n (n+1) C ∧ PartsDiamLe C (2-(threshold n)^2) := by
  let e : Directions (blockSize n) ≃ Fin n :=
    Fintype.equivOfCardEq (by rw [card_directions, Fintype.card_fin])
  apply block_cover e cubeMargin_nonneg (threshold_nonneg n) (threshold_le n) _ (block_margin n)
  unfold threshold
  rw [mul_div_cancel₀ _ (by positivity)]

theorem ballCover_repeat (n : ℕ) :
    ∃ C : Fin (n+1) → Set (Euc n),
      IsBallCover n (n+1) C ∧ PartsDiamLe C (2-(threshold n)^2) := by
  obtain ⟨C,hC,hd⟩ := sphereCover_repeat n
  apply ballCover_of_sphereCover (Nat.succ_pos n) _ hC hd
  nlinarith [threshold_nonneg n, threshold_le n]

theorem uBall_repeat (n : ℕ) : uBall n ≤ 1-(threshold n)^2/2 := by
  obtain ⟨C,hC,hd⟩ := ballCover_repeat n
  apply csInf_le
  · exact ⟨0, fun _ h ↦ h.1⟩
  · refine ⟨by nlinarith [threshold_nonneg n, threshold_le n], C,hC,?_⟩
    convert hd using 1
    ring

theorem uSphere_repeat (n : ℕ) : uSphere n ≤ 1-(threshold n)^2/2 :=
  (uSphere_le_uBall n).trans (uBall_repeat n)

end
end SimplexSphereCover
