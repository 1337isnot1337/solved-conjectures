import Conjectures.CliqueFreePackingBalance

/-!
# Uniform numerical conditions for the two drift errors

Mass is at most two at each resource. Each unit of mass contributes
at most Λ in exposure and at most H in entropy. This removes all
dependence on the board and the current weights from the error tests.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

structure Room (θ τ Λ μ U L H C r u E : ℝ) : Prop where
  mass : 2*θ^2*2 + massError U r u ≤ E
  score : 2*Λ*pairLimit θ τ Λ μ C (44*U^2*(τ*L)^2) +
    (2*feeLimit θ τ Λ C (17*U^2*(τ*L)^2) + 2*θ^2*(2*H)) +
    (Λ/8)*(2*θ^2*2) + scoreError U Λ H r u ≤ E

variable {K θ τ p Λ μ U L H C r u E : ℝ}

private theorem bounded_entropy (hk : 0 < K) (hU : 1 ≤ U) (hH : 0 ≤ H)
    (hl : log (K*(16*U*μ)) ≤ H) {y : ℝ} (hy : 0 ≤ y) (cap : y ≤ μ) :
    entropy K y ≤ y*H := by
  unfold entropy
  split
  · exact mul_nonneg hy hH
  next high =>
    have pos := (one_div_pos.mpr hk).trans (lt_of_not_ge high)
    have up : y ≤ 16*U*μ := cap.trans (le_mul_of_one_le_left (hy.trans cap) (by linarith))
    have h := (log_le_log (mul_pos hk pos) (mul_le_mul_of_nonneg_left up hk.le)).trans hl
    linarith only [mul_le_mul_of_nonneg_left h hy,lt_of_not_ge high]

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {t : B}
    {q x : Cell B k V → ℝ} {R : Finset (Cell B k V)}
    {T : Cell B k V → Finset (Cell B k V)}

theorem Site.line_room (s : Site G D t R T q x θ τ p μ Λ) (hk : 0 < K)
    (hU : 1 ≤ U) (hH : 0 ≤ H) (hl : log (K*(16*U*μ)) ≤ H)
    (hC : 0 ≤ C) (room : Room θ τ Λ μ U L H C r u E) :
    LineRoom G D x K θ τ p Λ μ U L H C r u E R := by
  unfold LineRoom
  intro W Y S
  have hΛ := s.hΛ
  have hθ := s.proposals.theta
  have hτ := s.proposals.tau
  have hμ := s.hμ
  have hW : W ≤ 2 := s.mass
  have hY : Y ≤ 2*Λ := by
    have h := sum_le_sum (s:=R) fun i hi =>
      mul_le_mul_of_nonneg_left (s.light i (s.active i hi)) (s.hx i)
    rw [← sum_mul] at h
    refine (mul_le_mul_of_nonneg_left h s.hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW hΛ
  have hS : S-Y ≤ 2*H := by
    have h := sum_le_sum (s:=R) fun i hi =>
      bounded_entropy hk hU hH hl (s.hx i) (s.cap i hi)
    rw [← sum_mul] at h
    unfold S Y
    rw [score,sum_add_distrib,mul_add,add_sub_cancel_right]
    refine (mul_le_mul_of_nonneg_left h s.hp).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW hH
  have hP : 0 ≤ pairLimit θ τ Λ μ C (44*U^2*(τ*L)^2) := by
    dsimp only [pairLimit,pairError]
    positivity
  have hF : 0 ≤ feeLimit θ τ Λ C (17*U^2*(τ*L)^2) := by
    dsimp only [feeLimit]
    positivity
  have mass := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2*θ^2 by positivity)
  refine ⟨le_trans (add_le_add_left mass _) room.mass,le_trans ?_ room.score⟩
  exact add_le_add_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hY hP)
      (add_le_add (mul_le_mul_of_nonneg_right hW hF)
        (mul_le_mul_of_nonneg_left hS (by positivity))))
    (mul_le_mul_of_nonneg_left mass (by positivity))) _

end
end CliqueFreePacking.Drift
