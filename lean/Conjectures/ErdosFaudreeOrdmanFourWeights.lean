import Conjectures.ErdosFaudreeOrdmanFourArm

/-! Weights for the four-arm test. The defining equation for the leaf
row level is linear. The sum of the four deficits from the arm ceiling
bounds the total weight on any two or three of the leaves. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset
noncomputable section

structure Heavy (h : ℝ) (p d : Fin 4 → ℝ) : Prop where
  high : h ≤ 11/10
  total : 3/4 + 3 * top h ≤ ∑ i, p i
  arm : ∀ i, Strong h (p i) (d i)

structure Weights (h m : ℝ) (p d z : Fin 4 → ℝ) : Prop extends Heavy h p d where
  balance : 7*m = 1 + ∑ i, z i
  leaf : ∀ i, d i * z i = p i - m

variable {h m : ℝ} {p d z : Fin 4 → ℝ}

theorem Heavy.weights (a : Heavy h p d) : ∃ m z, Weights h m p d z := by
  let m := (1 + ∑ i, p i / d i) / (7 + ∑ i, 1 / d i)
  let z (i) := (p i - m)/d i
  have hd (i) := (a.arm i).positive a.high
  have hs : 0 ≤ ∑ i, 1/d i := sum_nonneg fun i _ => one_div_nonneg.mpr (hd i).le
  have hm : m * (7 + ∑ i, 1 / d i) = 1 + ∑ i, p i / d i :=
    div_mul_cancel₀ _ (by linarith)
  refine ⟨m,z,a,?_,fun i => mul_div_cancel₀ _ (hd i).ne'⟩
  have eq (i) : z i = p i / d i - m * (1 / d i) := by unfold z; rw [sub_div]; ring
  simp only [eq,sum_sub_distrib,← mul_sum]
  linarith only [hm]

namespace Weights

theorem upper (a : Weights h m p d z) : m ≤ 2/5 := by
  by_contra! hm
  have hi (i : Fin 4) : z i ≤ 9/20 := by
    apply le_of_mul_le_mul_left _ ((a.arm i).positive a.high)
    linarith only [a.leaf i, (a.arm i).upper a.high,hm]
  have hs := sum_le_sum (s:=univ) fun i _ => hi i
  norm_num at hs
  linarith only [hs,a.balance,hm]

theorem nn (a : Weights h m p d z) (i : Fin 4) : 0 ≤ z i := by
  apply nonneg_of_mul_nonneg_right _ ((a.arm i).positive a.high)
  linarith only [a.leaf i,(a.arm i).low,a.upper]

theorem lower (a : Weights h m p d z) : floorM h ≤ m := by
  have hi (i : Fin 4) : p i - m ≤ 2*z i := by
    rw [← a.leaf i]
    exact mul_le_mul_of_nonneg_right (a.arm i).two (a.nn i)
  have hs := sum_le_sum (s:=univ) fun i _ => hi i
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  norm_num at hs
  unfold floorM slack
  linarith only [hs,a.total,a.balance]

theorem min_level (a : Weights h m p d z) : 1/4 ≤ m := by
  have hl := a.lower
  unfold floorM at hl
  linarith only [hl,(a.arm 0).slack_nonneg]

theorem center (a : Weights h m p d z) : -h + ∑ i, p i * z i ≤ m := by
  have hi (i : Fin 4) : p i * z i + m*z i ≤ 2/3 * z i + (h/4-1/36) := by
    linarith only [(a.arm i).reward a.high (z i),congrArg (· * z i) (a.leaf i)]
  have hs := sum_le_sum (s:=univ) fun i _ => hi i
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at hs
  rw [show ∑ i, z i = 7*m-1 by linarith only [a.balance]] at hs
  linarith only [hs,sq_nonneg (m-1/3)]

theorem deficits (a : Weights h m p d z) (s : Finset (Fin 4)) :
    ∑ i ∈ s, (top h - p i) ≤ slack h := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => sub_nonneg.mpr (a.arm i).high)) ?_
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  unfold slack
  linarith only [a.total]

theorem weight (a : Weights h m p d z) (i : Fin 4) :
    z i ≤ base h + 48/100*(top h - p i) :=
  (a.arm i).estimate a.high a.lower (a.leaf i)

theorem small_weight (a : Weights h m p d z) (i : Fin 4) : z i ≤ 48/100 := by
  have wi := a.weight i
  have hi : top h-p i ≤ slack h := by unfold slack; linarith only [(a.arm i).low]
  unfold base at wi
  linarith only [wi,hi,slack_le h]

theorem subtotal (a : Weights h m p d z) {s : Finset (Fin 4)} (hs : s.card ≤ 3) :
    ∑ i ∈ s, z i ≤ 3 * base h + 48/100 * slack h := by
  refine (sum_le_sum fun i _ => a.weight i).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
    (by unfold base; linarith only [(a.arm 0).slack_nonneg]))
    (mul_le_mul_of_nonneg_left (a.deficits s) (by norm_num))

end Weights
end
end ErdosFaudreeOrdmanRectangle.Four
