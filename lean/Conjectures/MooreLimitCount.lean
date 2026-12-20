import Conjectures.MooreLimitBasic

/-! A finite concentration estimate for the roots of a single factor.
The tolerance is measured in units of the logarithmic scale. -/

namespace MooreGap.Limit
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {S : Finset ℝ} {bin : ℝ → Fin k} {L ε : ℝ}

structure Clustered (S : Finset ℝ) (bin : ℝ → Fin k) (L ε : ℝ) : Prop where
  pos : 0 < L
  error : 0 ≤ ε
  far : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → log |x-y| ≤ (1+ε)*L
  near : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → bin x = bin y → log |x-y| ≤ (1+ε-k)*L

theorem Clustered.row (h : Clustered S bin L ε) (x : ℝ) (hx : x ∈ S) :
    ∑ y ∈ S, log |x-y| ≤ (S.card * (1+ε) - k * count S bin (bin x) + k)*L := by
  have cell (y : ℝ) (hy : y ∈ S) : log |x-y| ≤
      (1+ε - (if bin y = bin x then (k:ℝ) else 0) + (if x=y then (k:ℝ) else 0))*L := by
    by_cases eq : x = y
    · subst y
      simp only [sub_self,abs_zero,log_zero,ite_true,sub_add_cancel]
      exact mul_nonneg (add_nonneg zero_le_one h.error) h.pos.le
    rw [ite_eq_right eq,add_zero]
    split
    · next same => exact h.near x hx y hy eq same.symm
    · rw [sub_zero]
      exact h.far x hx y hy eq
  refine (sum_le_sum cell).trans (le_of_eq ?_)
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← sum_filter,sum_ite_eq_of_mem S x (fun _ => (k:ℝ)) hx]
  simp only [count,sum_const,nsmul_eq_mul,mul_comm (k:ℝ)]

theorem Clustered.budget (h : Clustered S bin L ε) (valid : Factor.Valid S) :
    (k:ℝ) * ∑ i, count S bin i ^ 2 ≤ (1+ε)*S.card^2 + k*S.card := by
  have a := (log_budget valid).trans (sum_le_sum (h.row))
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum S _ (k:ℝ),pairs,
    sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at a
  have b := nonneg_of_mul_nonneg_left a h.pos
  linarith only [b]

end
end MooreGap.Limit
