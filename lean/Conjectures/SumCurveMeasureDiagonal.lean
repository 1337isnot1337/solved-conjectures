import Conjectures.SumCurveMeasureCore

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
theorem diagonal {Y : Type*} [AddCommMonoid Y] {g : ℕ → ℕ → Y}
    (hz : ∀ i j, n ≤ i ∨ n ≤ j → g i j = 0) :
    ∑ s ∈ range (2*n), (∑ i ∈ range (s+1), g i (s-i)) =
      ∑ i ∈ range n, ∑ j ∈ range n, g i j := by
  let p (s i : ℕ) := if i ≤ s then g i (s-i) else 0
  have hh (s : ℕ) :
      (∑ i ∈ range (s+1), g i (s-i)) = ∑ i ∈ range n, p s i := by
    have hp : (∑ i ∈ range (s+1), g i (s-i)) = ∑ i ∈ range (s+1), p s i :=
      sum_congr rfl (fun i hi => (ite_eq_left (by have := mem_range.mp hi;omega : i ≤ s)).symm)
    rw [hp]
    rcases le_total (s+1) n with hl | hl
    · apply sum_subset (range_mono hl)
      intro i _ hi
      rw [mem_range] at hi
      exact ite_eq_right (by omega : ¬i ≤ s)
    symm
    apply sum_subset (range_mono hl)
    intro i _ hi
    rw [mem_range] at hi
    simp [p,hz i _ (Or.inl (by omega))]
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  conv_lhs => rw [← Nat.add_sub_of_le (by omega : i ≤ 2*n),sum_range_add]
  have he : (∑ s ∈ range i, p s i) = 0 :=
    sum_eq_zero fun s hs => ite_eq_right (by have := mem_range.mp hs;omega : ¬i ≤ s)
  rw [he,zero_add]
  have hp : ∀ j, p (i+j) i = g i j := fun j => by simp [p]
  simp_rw [hp]
  symm
  refine sum_subset (range_mono (by omega : n ≤ 2*n-i)) ?_
  intro j _ hj
  exact hz i j (Or.inr (by simpa using hj))

end
end SumCurve
