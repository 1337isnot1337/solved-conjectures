import Conjectures.FourierPairsTerms

/-! A stable four-set with nonzero matching score forces a frequency
outside the translated pair sums. -/

namespace FourierDim.Pairs
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]
variable {L Q : Finset G} {z : G} {f : G → ℝ}

/-- At least one ordered pair contributing to this shift must involve
an uncovered frequency. By symmetry it may be placed first. -/
theorem escape (corr : ∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0)
    (st : Stable L Q) (hq : Q ∈ good L (weight f z)) :
    ∃ x y, f x ≠ 0 ∧ ¬ Represented L z x ∧ f y ≠ 0 ∧ x+y = ∑ i ∈ Q, i := by
  obtain ⟨_,four,a,b,c,d,eq,sep,hit⟩ := good_mem L (weight f z) hq
  have nt := nonzero st four
  let t := ∑ i ∈ Q, i
  have sum : a+b+c+d = t := by unfold t; rw [eq,quad_sum sep]
  by_contra bad
  have rep (x y : G) (px : f x ≠ 0) (py : f y ≠ 0) (e : x+y = t) :
      Represented L z x := by
    by_contra miss
    exact bad ⟨x,y,px,miss,py,e⟩
  have all : (∑ i ∈ six z a b c d, f i * f (i+t)) = ∑ i, f i * f (i+t) := by
    refine sum_subset (subset_univ _) ?_
    intro x _ out
    by_contra h
    have px : f x ≠ 0 := left_ne_zero_of_mul h
    have py : f (x+t) ≠ 0 := right_ne_zero_of_mul h
    have e : x+(x+t) = t := drop_two x t
    exact out (in_six_of_pair st four eq (rep x _ px py e)
      (rep _ x py px ((add_comm _ x).trans e)) e)
  have zero := (sum_terms f z sep sum nt).symm.trans (all.trans (corr t nt))
  exact mul_ne_zero two_ne_zero hit zero

end
end FourierDim.Pairs
