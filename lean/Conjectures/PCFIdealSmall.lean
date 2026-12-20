import Conjectures.PCFIdealMiss
import Conjectures.PCFIdealSingle
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Small intersections with all groups give a uniform bound for
the probability of a singleton at each member of U. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}

theorem System.Law.small [Nonempty Ω] (h : M.Law F) (pos : 0 < Q)
    {U : Finset V} (len : U.card ≤ Q) (cap : ∀ y ∈ U, Q ≤ (M.colors y).card)
    (small : ∀ y ∈ U, 2*(U ∩ M.group y).card ≤ Q) :
    (33/250:ℝ)*U.card ≤ avg (fun ω => ((singles (F ω) U).card:ℝ)) := by
  have base : 33/250 ≤ exp (-2) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),show (2:ℝ) = 1+1 by norm_num,exp_add]
    have p := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2
    linarith only [p]
  have each (x : V) (hx : x ∈ U) : 33/250 ≤ prob (fun ω => x ∈ singles (F ω) U) := by
    have lim := h.avoid_many (x:=x) pos cap small (U \ M.group x) sdiff_subset
      (fun y hy e => (mem_sdiff.mp hy).2 (System.symm e))
    have sz : ((U \ M.group x).card:ℝ)/Q ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < Q)).mpr
      rw [one_mul]
      exact_mod_cast (card_le_card (show U \ M.group x ⊆ U from sdiff_subset)).trans len
    refine le_trans base (le_trans (exp_le_exp.mpr ?_) (lim.trans (h.single hx)))
    linarith only [sz]
  rw [expected_singletons]
  simpa [mul_comm] using sum_le_sum (s:=U) each

end
end PCF
