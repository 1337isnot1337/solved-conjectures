import Conjectures.CageShiftSum

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem disjoint_shells (hg : Long G r) {k : ℕ} (le : j+1+2*k ≤ r) :
    (↑(range (k+1)) : Set ℕ).PairwiseDisjoint (fun i => shell G (j+2*i)) := by
  intro a ha b hb ne
  have la := mem_range.mp ha
  have lb := mem_range.mp hb
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨u,pu,ru⟩ := mem_shell.mp hp
  obtain ⟨v,pv,rv⟩ := mem_shell.mp hq
  have h := congrArg SimpleGraph.Walk.length (hg.unique (by omega : u.length ≤ r) (by omega : v.length ≤ r) ru rv)
  omega

theorem squared_shift (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ) (k : ℕ) (le : j+1+2*k ≤ r) :
    ((k:ℝ)+1)*sqError G r D j ≤ 4*(d:ℝ)*∑ x, ∑ y, D x y ^ 2 := by
  let S := (range (k+1)).biUnion (fun i => shell G (j+2*i))
  have sub : ∀ p ∈ S, ∃ n, n+1 ≤ r ∧ p ∈ shell G n := by
    intro p hp
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hp
    have l := mem_range.mp hi
    exact ⟨j+2*i,by omega,h⟩
  calc
    _ = ∑ _i ∈ range (k+1), sqError G r D j := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
    _ ≤ ∑ i ∈ range (k+1), sqError G r D (j+2*i) := by
      apply sum_le_sum
      intro i hi
      have l := mem_range.mp hi
      exact sq_iterate hg reg hd comm i (by omega)
    _ = ∑ p ∈ S, H G r D p ^ 2 := by
      unfold S
      rw [sum_biUnion (disjoint_shells hg le)]
      rfl
    _ ≤ 2 * ∑ p ∈ S, ((D (toward G r p.1 p.2) p.2)^2 + (D p.1 (toward G r p.2 p.1))^2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro p _
      unfold H
      nlinarith [sq_nonneg (D (toward G r p.1 p.2) p.2 + D p.1 (toward G r p.2 p.1))]
    _ ≤ _ := by
      have a := estimate hg reg (fun x y => D x y ^ 2) (fun _ _ => sq_nonneg _) S sub
      linarith
end
end MooreGap.Cage.Shift
