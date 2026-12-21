import Conjectures.SumCurveMeasureRepeat
import Conjectures.SumCurveMeasureSample

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def paid (n : ℕ) (w : ℕ → ℝ) (s : ℕ) := capped w s / n

theorem Profile.paid_pos (h : Profile n w) (s : ℕ) : 0 ≤ paid n w s :=
  div_nonneg (le_min zero_le_one (div_nonneg (h.sq_pos s) (by norm_num))) (by positivity)

theorem Law.portion (h : Law n w) (c : ℝ) :
    let v := times (c*Real.sqrt n) w
    ∃ ν, Portion (step n n w) ν c ∧ ν.real Set.univ = SumCurve.score n v / n := by
  intro v
  have := uniform_prob h.length
  have hp : 0 < (n:ℝ) := by exact_mod_cast h.length
  have hs (i) : Rohrbach.square v i = c^2*n*Rohrbach.square w i := by
    rw [show v = times (c*Real.sqrt n) w from rfl,times_square,mul_pow,
      Real.sq_sqrt (by positivity)]
  have hpos (i) : 0 ≤ paid n v i := by
    rw [paid,capped,hs]
    have := h.toProfile.sq_pos i
    positivity
  refine ⟨twice n (2*n) (paid n v),⟨by unfold twice step;infer_instance,?_,?_⟩,?_⟩
  · have hh : ∀ i, n * paid n v i ≤ 1 := fun i => by
      rw [paid,mul_div_cancel₀ _ hp.ne']
      exact min_le_left _ _
    simpa using twice_bound h.length (2*n) hh
  · rw [step,h.toProfile.expand]
    apply twice_le h.length (2*n) (by positivity)
    intro i
    rw [paid,capped,hs,div_le_iff₀ hp]
    exact (min_le_right _ _).trans_eq (by ring)
  rw [twice_mass h.length _ hpos,SumCurve.score,divide_sum]
  rfl

end
end SumCurve
