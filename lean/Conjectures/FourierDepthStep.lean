import Conjectures.FourierDepthLift

/-! Terminal and recursive steps for evaluation by parity queries. -/

namespace FourierDim.Depth
open Finset Project Module
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem terminal (f : G → ℝ) :
    ∃ T : Tree G, (T.depth:ℝ) ≤ (Pairs.support f).card ∧ Computes T (eval f) := by
  have build := batch (Pairs.support f) (eval f) (le_refl (0:ℝ))
  rw [add_zero] at build
  apply build
  intro x
  refine ⟨.leaf (eval f x),by simp [Tree.depth],?_⟩
  intro y eq
  rw [Tree.run,eval,eval]
  apply sum_congr rfl
  intro a ha
  by_cases h : f a = 0
  · simp [h]
  simp only [sign,eq a (mem_filter.mpr ⟨ha,h⟩)]

theorem query_subspace (D : Submodule (ZMod 2) G) [Fintype (G ⧸ D)] [DecidableEq (G ⧸ D)]
    (f : G → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (next : ∀ x, ∃ T : Tree (G ⧸ D), (T.depth:ℝ) ≤ c ∧ Computes T (eval (restrict D f x))) :
    ∃ U : Tree G, (U.depth:ℝ) ≤ finrank (ZMod 2) D + c ∧ Computes U (eval f) := by
  obtain ⟨A,size,ok⟩ := basis_batch D
  have branch (x : Input G) : ∃ T : Tree G, (T.depth:ℝ) ≤ c ∧
      ∀ y : Input G, (∀ a ∈ A, y a = x a) → T.run y = eval f y := by
    obtain ⟨T,depth,corr⟩ := next x
    obtain ⟨U,bound,evalU⟩ := lift_leaf D f x corr
    refine ⟨U,(Nat.cast_le.mpr bound).trans depth,?_⟩
    intro y same
    obtain ⟨z,rfl⟩ := ok x y same
    exact evalU z
  obtain ⟨T,bound,corr⟩ := batch A (eval f) hc branch
  exact ⟨T,bound.trans (add_le_add_left (Nat.cast_le.mpr size) c),corr⟩

end
end FourierDim.Depth
