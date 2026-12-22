import Conjectures.GrinshpanDirect
import Conjectures.GrinshpanMismatch

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {p j : ℕ} {B A : ℂ} {c e : PowerSeries ℂ} {u : ℕ → ℂ}

def residual (B : ℂ) (u : ℕ → ℂ) (j : ℕ) := ‖B‖^2 * deficit (u j)

theorem compare (hp : 3 ≤ p) (h : Root.Hyp c e A) (hu : Root.Normal c (2*p-3) u)
    (hs : Source p l B A) (hv : ∀ j, v j = B * u j) (j : ℕ) :
    ∃ x y : ℝ, ‖l * v j - v (j+1)‖ ≤ x+y ∧
      x^2 ≤ lossWeight p j * deficit B ∧
      y^2 ≤ commonWeight p j * residual B u (j+1) := by
  have hn := Root.norm_le h (by omega) hu
  have hA := hn 1
  rw [(Root.start h hu).2] at hA
  obtain ⟨s,w,he,hv',hw⟩ := Root.adjacent hp h hu j
  refine ⟨‖B‖ * (‖l-A‖ + w),‖B‖ * s,?_,pair_loss hp hs hA hw,?_⟩
  · rw [hv,hv,show l*(B*u j) - B*u (j+1) =
        B*((l-A)*u j - (u (j+1)-A*u j)) by ring,norm_mul,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    linarith [mul_le_of_le_one_right (norm_nonneg (l-A)) (hn j)]
  rw [mul_pow,residual,mul_left_comm (commonWeight _ _)]
  exact mul_le_mul_of_nonneg_left hv' (sq_nonneg _)

theorem rem_nn (hu : ‖u j‖ ≤ 1) (B : ℂ) : 0 ≤ residual B u j := by
  apply mul_nonneg (sq_nonneg _)
  unfold deficit
  nlinarith [norm_nonneg (u j)]

def penalty (a : Parameters) (r z v : ℕ → ℂ) (j : ℕ) :=
  ‖err r z v j‖^2 / a.q j

theorem penalty_nn (a : Parameters) (r z v : ℕ → ℂ) (j : ℕ) :
    0 ≤ penalty a r z v j := by
  apply div_nonneg (sq_nonneg _)
  cases j with
  | zero => exact a.q0.ge
  | succ j => exact (a.qp j).le

def held (a : Parameters) (r z v : ℕ → ℂ) (B : ℂ) (u : ℕ → ℂ) (j : ℕ) :=
  a.w j * (residual B u j + (1 - 1 / localWeight j)*penalty a r z v j)

theorem sum_cost (a : Parameters) (r z : ℕ → ℂ) (hv : v j = B * u j) :
    income a r z v j - held a r z v B u j =
      a.w j * deficit B + a.w j * penalty a r z v j / localWeight j := by
  simp only [income,cost,held,penalty,residual,deficit,err,hv,norm_mul]
  ring

end
end Grinshpan.Flow
