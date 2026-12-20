import Conjectures.CliqueFreePackingAsymptotic

/-!
# Triangle-free covers at order d/log d

No conflict edge has a common neighbor, since such a neighbor
would project to a triangle in the cover. Empty adjustment data
therefore satisfy the local budget. This gives the order bound
with the constant of the general step argument.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V}

theorem NoClique.no_triangle (free : NoClique G 3) {u v w : V}
    (uv : G.Adj u v) (uw : G.Adj u w) (vw : G.Adj v w) : False := by
  apply free {u,v,w}
  · simp [uv.ne,uw.ne,vw.ne]
  intro a ha b hb ne
  simp only [mem_coe,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact uv
  · exact uw
  · exact uv.symm
  · exact (ne rfl).elim
  · exact vw
  · exact uw.symm
  · exact vw.symm
  exact (ne rfl).elim

variable {B : Type} [Fintype B] [Fintype V] {k : ℕ}

private theorem common_zero {I : Type} {N : I → Finset I} {i j : I} (x : I → ℝ)
    (disj : ∀ a ∈ N i, a ∉ N j) : common N x i j = 0 := by
  refine sum_eq_zero fun a ha => False.elim ?_
  obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
  exact disj a h₁ h₂

theorem NoClique.no_common (free : NoClique G 3) (D : B → Board k V)
    {i j : Cell B k V} (hj : j ∈ boardNeighbors G D i) (x : Cell B k V → ℝ) :
    common (boardNeighbors G D) x i j = 0 := by
  refine common_zero x fun a h₁ h₂ => ?_
  exact free.no_triangle (board_neighbor_iff.mp hj).2.2.2.2.2.2
    (board_neighbor_iff.mp h₁).2.2.2.2.2.2 (board_neighbor_iff.mp h₂).2.2.2.2.2.2

def noOperations (I : Type) : Adjustment I Empty where
  drop _ := 0
  rate _ := 0
  mult _ _ := 1
  drop_nonneg _ := le_rfl
  rate_nonneg _ := le_rfl
  mult_nonneg _ _ := zero_le_one

theorem triangle_adjustments (Λ : ℝ) : LocalAdjustments 3 1 1 Λ := by
  intro B V _ _ _ _ k G D x free _ _ hx _
  let op := noOperations (Cell B k V)
  let J : Cell B k V → Finset Empty := fun _ => ∅
  refine ⟨Empty,inferInstance,op,J,Empty.elim,?_,?_⟩
  · refine ⟨fun _ _ _ => rfl,fun a => a.elim,?_,fun a => a.elim,fun _ a => a.elim,
      fun a => a.elim,?_⟩
    · intro i
      simp only [op,noOperations,J,sum_empty,add_zero]
      exact by positivity
    intro t i _
    have tri : triangles (boardNeighbors G D) x i = 0 := by
      unfold triangles
      rw [sum_eq_zero (fun j hj => by rw [free.no_common D hj x,mul_zero]),mul_zero]
    simp only [Adjustment.Budget,tri,op,noOperations,univ_eq_empty,
      zero_mul,mul_zero,add_zero,sum_const_zero,sub_zero,one_mul]
    exact mul_nonneg (hx i).1 (sum_nonneg fun j _ => (hx j).1)
  intro _ _ a
  exact a.elim

theorem triangle_packing :
    ∀ᶠ d : ℝ in atTop, Packing 3 (1000*exp 4) d := by
  have h := packing_of_adjustments (A:=1) (g:=1) (r:=3) zero_le_one le_rfl
    (Eventually.of_forall triangle_adjustments)
  rw [show 2*((1:ℝ)+1) = 4 by norm_num] at h
  exact h

end
end CliqueFreePacking.Drift
