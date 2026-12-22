import Conjectures.CageShiftNorm

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

omit [DecidableEq V] in
theorem neighbor_sum (reg : G.IsRegularOfDegree d) (f : V → ℝ) :
    ∑ x, ∑ a ∈ G.neighborFinset x, f a = d * ∑ a, f a := by
  have eq : ∑ x, ∑ a ∈ G.neighborFinset x, f a = ∑ a, ∑ _x ∈ G.neighborFinset a, f a := by
    simp_rw [neighborFinset_eq_filter,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro x _
    simp only [adj_comm]
  rw [eq,mul_sum]
  exact sum_congr rfl fun a _ => by rw [sum_const,card_neighborFinset_eq_degree,reg a,nsmul_eq_mul]

omit [DecidableEq V] in
theorem estimate (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (f : V → V → ℝ) (nn : ∀ x y, 0 ≤ f x y) (S : Finset (V × V))
    (sub : ∀ p ∈ S, ∃ j, j+1 ≤ r ∧ p ∈ shell G j) :
    ∑ p ∈ S, (f (toward G r p.1 p.2) p.2 + f p.1 (toward G r p.2 p.1)) ≤
      2 * (d:ℝ) * ∑ x, ∑ y, f x y := by
  calc
    _ ≤ ∑ p ∈ S, ((∑ a ∈ G.neighborFinset p.1, f a p.2) +
        ∑ b ∈ G.neighborFinset p.2, f p.1 b) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨j,le,h⟩ := sub p hp
      have seg := mem_shell.mp h
      exact add_le_add
        (single_le_sum (f:=fun a => f a p.2) (fun a _ => nn a p.2)
          ((G.mem_neighborFinset _ _).mpr (seg.adj hg le)))
        (single_le_sum (f:=fun b => f p.1 b) (fun b _ => nn p.1 b)
          ((G.mem_neighborFinset _ _).mpr ((seg.rev hg le).adj hg le)))
    _ ≤ ∑ p : V × V, ((∑ a ∈ G.neighborFinset p.1, f a p.2) +
        ∑ b ∈ G.neighborFinset p.2, f p.1 b) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun p _ _ => add_nonneg (sum_nonneg (fun a _ => nn a p.2))
          (sum_nonneg (fun b _ => nn p.1 b)))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [sum_add_distrib]
      have first (x : V) : ∑ y, ∑ a ∈ G.neighborFinset x, f a y =
          ∑ a ∈ G.neighborFinset x, ∑ y, f a y := sum_comm
      simp_rw [first,neighbor_sum reg]
      rw [← mul_sum,two_mul,add_mul]
end
end MooreGap.Cage.Shift
