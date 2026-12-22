import Conjectures.UlamMomentMerge
import Conjectures.UlamMomentSingle

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r : ℕ} {s t : Sample n r} {p : Pattern r}

def corr (M L : Link n) (p : Pattern r) : ℝ :=
  ∑ a, ∑ b, (draw M a*draw L b)*(if Exact p a b then 1 else 0)

theorem corr_eq (M L : Link n) (p : Pattern r) :
    corr M L p = avg (fun w : Fin r → ↥M =>
      prob (fun z : Fin r → ↥L => Exact p (actual w) (actual z))) :=
  (avg_draw_pair M L (fun a b => if Exact p a b then 1 else 0)).symm

theorem corr_nonneg (M L : Link n) (p : Pattern r) : 0 ≤ corr M L p := by
  unfold corr
  apply sum_nonneg
  intro a _
  exact sum_nonneg fun b _ => mul_nonneg (mul_nonneg (draw_nonneg _ _) (draw_nonneg _ _))
    (by split <;> norm_num)

theorem joint_alignment (pn : 0 < n) (few : 8*r^2 ≤ n)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) (a b : Sample n r) :
    (n:ℝ)^(4*r)*prob (fun σ => pushed σ s = a ∧ pushed σ t = b)
      ≤ (4*(n:ℝ)^points p)*(if Exact p a b then 1 else 0) := by
  by_cases h : ∃ σ, pushed σ s = a ∧ pushed σ t = b
  · obtain ⟨σ,rfl,rfl⟩ := h
    rw [ite_eq_left (e.move σ),mul_one]
    exact coincident_high pn few hs ht e σ
  have no (σ) : ¬ (pushed σ s = a ∧ pushed σ t = b) := fun g => h ⟨σ,g⟩
  simp only [prob,no,ite_false,avg_const,mul_zero]
  split <;> positivity

theorem align_eq (M L : Link n) (s t : Sample n r) (σ : Move n) :
    factor M s σ * factor L t σ =
      ∑ a, ∑ b, (draw M a*draw L b) * ((n:ℝ)^(4*r) *
        if pushed σ s = a ∧ pushed σ t = b then 1 else 0) := by
  rw [factor,factor,mul_mul_mul_comm,← pow_add,show 2*r + 2*r = 4*r by omega]
  simp only [ite_and,mul_ite,mul_zero]
  simp [sum_ite_irrel,mul_comm]

theorem joint (pn : 0 < n) (few : 8*r^2 ≤ n) (hs : Ordered s) (ht : Ordered t)
    (e : Exact p s t) (M L : Link n) :
    avg (fun σ => factor M s σ * factor L t σ) ≤ (4*(n:ℝ)^points p)*corr M L p := by
  simp only [align_eq,avg_sum,avg_mul,corr,mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [mul_left_comm (4*_)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (draw_nonneg _ _) (draw_nonneg _ _))
  have eq : avg (fun σ => if pushed σ s = a ∧ pushed σ t = b then (1:ℝ) else 0) =
      prob (fun σ => pushed σ s = a ∧ pushed σ t = b) := by
    unfold prob
    congr 1
    funext σ
    by_cases k : pushed σ s = a ∧ pushed σ t = b <;> simp [k]
  rw [eq]
  exact joint_alignment pn few hs ht e a b

end
end Ulam.Moment
