import Conjectures.GrinshpanInitialValues
import Conjectures.GrinshpanData

namespace Grinshpan.Root
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {c : PowerSeries ℂ} {r : ℕ}
variable {A : ℂ} {e : PowerSeries ℂ} {u : ℕ → ℂ}

theorem adjacent (hp : 3 ≤ p) (h : Hyp c e A) (hu : Normal c (2*p-3) u) (j : ℕ) :
    ∃ v w : ℝ, ‖u (j+1) - A*u j‖ ≤ v + w ∧
    v ^ 2 ≤ Flow.commonWeight p j * (1 - ‖u (j+1)‖ ^ 2) ∧
    w ^ 2 ≤ (Scalar.tailBound p j : ℝ) * (1 - ‖A‖ ^ 2) := by
  by_cases hj : j = 0
  · subst j
    obtain ⟨h0,h1⟩ := start h hu
    exact ⟨0,0,by simp [h0,h1],by simp [Flow.commonWeight,Scalar.zeroBound],
      by simp [Scalar.tailBound]⟩
  let r := 2*p-3
  have hr : 2 ≤ r := by unfold r; omega
  have hr' : (r:ℝ) = 2*(p:ℝ)-3 := by
    unfold r
    push_cast [Nat.cast_sub (by omega : 3 ≤ 2*p)]
    rfl
  have hm := positive (by omega : 0 < r+1) j
  have hu' : coeff (j+1) (c*c^r) = B (r+1) (j+1) • u (j+1) := by
    rw [← pow_succ']; exact hu _
  let v := coeff (j+1) (c^r) - B r (j+1) • u (j+1)
  let w := coeff (j+1) (X^2*e*c^(r+1))
  refine ⟨‖v‖ / B (r+1) j, ‖w‖ / B (r+1) j, ?_, ?_, ?_⟩
  · rw [← add_div,le_div_iff₀ hm,mul_comm,← Real.norm_of_nonneg hm.le,← norm_smul]
    exact (le_of_eq (congrArg norm (step h hu j))).trans (norm_sub_le v w)
  · rw [div_pow,div_le_iff₀ (by positivity),Flow.commonWeight,Scalar.zeroBound,
      ite_eq_right hj]
    push_cast
    rw [← hr',mul_right_comm]
    exact variance h.robertson h.first (by omega) (powers h.robertson h.direct hr) j hu'
  rw [div_pow,div_le_iff₀ (by positivity),Scalar.tailBound]
  push_cast
  have hi := area_bound h.area (by omega : 0 < r)
    (powers h.robertson h.direct (by omega : 2 ≤ r+1)) j
  rw [mul_comm _ (1-‖A‖^2)]
  convert hi using 1
  rw [hr']
  ring

end
end Grinshpan.Root
