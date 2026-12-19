import Conjectures.CostelloSparse

namespace Costello
open Finset
noncomputable section

open Filter
open scoped Topology

/-- The Costello–Elvin interval limit question. For every fixed homogeneous
integer linear equation, minimize the monochromatic proportion over all
red-blue colorings of [1,n]. Count all ordered solutions, with repetition,
and take the proportion to be zero if no solutions exist. -/
theorem interval_limit {I : Type} [Fintype I] [DecidableEq I] (a : I → ℤ) :
    ∃ L : ℝ, Tendsto (multiplicity a) atTop (𝓝 L) := by
  cases isEmpty_or_nonempty I with
  | inl h => exact no_indices a
  | inr h =>
    by_cases hz : ∀ i, a i = 0
    · exact ⟨_,flat_limit (zero_flat hz)⟩
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    by_cases hs : ∀ j, j ≠ i → a j = 0
    · exact lonely hi hs
    push Not at hs
    obtain ⟨j,hji,hj⟩ := hs
    by_cases ht : ∀ l, l ≠ i → l ≠ j → a l = 0
    · exact Two.limit (a:=a) (i:=i) (j:=j) ⟨hji,hi,hj,ht⟩
    push Not at ht
    obtain ⟨l,hli,hlj,hl⟩ := ht
    exact rich_limit ⟨i,j,l,hji.symm,hlj.symm,hli.symm,hi,hj,hl⟩

end
end Costello
