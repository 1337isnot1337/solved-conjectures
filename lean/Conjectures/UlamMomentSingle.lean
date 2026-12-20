import Conjectures.UlamMomentLower
import Conjectures.UlamMomentPermutation
import Conjectures.UlamMomentAxes

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r K : ℕ} {M : Link n} {u v : ℝ} {s t : Sample n r}

theorem push_eq (s t : Sample n r) :
    (fun σ => pushed σ s = t) =
      (fun σ => agrees (left s) (left t) σ.1 ∧ agrees (right s) (right t) σ.2) := by
  funext σ
  apply propext
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  exact fun h => funext fun j => Prod.ext (congrFun h.1 j) (congrFun h.2 j)

theorem push_low (hs : Ordered s) (ht : Ordered t) :
    1 ≤ (n:ℝ)^(2*r) * prob (fun σ => pushed σ s = t) := by
  rw [push_eq,move_prob,two_mul,pow_add,mul_mul_mul_comm]
  have l := agrees_low (x:=left s) (y:=left t) hs.1 ht.1
  have h := agrees_low (x:=right s) (y:=right t) hs.2 ht.2
  rw [Fintype.card_fin] at l h
  exact one_le_mul_of_one_le_of_one_le l h

theorem factor_expand (M : Link n) (s : Sample n r) (σ : Move n) :
    factor M s σ =
      ∑ t, draw M t * ((n:ℝ)^(2*r) * if pushed σ s = t then 1 else 0) := by
  simp [factor,mul_ite,mul_comm]

theorem mean_factor (m : Limits M u v) (few : 4*((K:ℝ)+1)*r^2*v ≤ 1)
    (hs : Ordered s) : slack K ≤ avg (factor M s) := by
  refine (live_mass m few).trans ?_
  conv_rhs => arg 1; ext σ; rw [factor_expand]
  rw [avg_sum]
  refine sum_le_sum fun t _ => ?_
  rw [avg_mul,avg_mul]
  have eq : avg (fun σ => if pushed σ s = t then (1:ℝ) else 0) =
      prob (fun σ => pushed σ s = t) := by
    unfold prob
    congr 1
    funext σ
    by_cases h : pushed σ s = t <;> simp [h]
  rw [eq]
  unfold live
  split
  · next ht => exact le_mul_of_one_le_right (draw_nonneg _ _) (push_low hs ht)
  exact mul_nonneg (draw_nonneg _ _) (mul_nonneg (by positivity) (prob_nonneg _))

end
end Ulam.Moment
