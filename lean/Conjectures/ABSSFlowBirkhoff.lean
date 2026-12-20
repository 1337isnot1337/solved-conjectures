import Mathlib.Analysis.Convex.Birkhoff
import Conjectures.ABSSProbLaw

/-! Birkhoff decomposition on a rectangle whose row and label types need not coincide. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {X I : Finset V} {P : V → V → ℝ}

theorem birkhoff (e : X ≃ I)
    (nonneg : ∀ x i, 0 ≤ P x i)
    (rows : ∀ x ∈ X, ∑ i ∈ I, P x i = 1)
    (cols : ∀ i ∈ I, ∑ x ∈ X, P x i = 1) :
    ∃ p : Equiv.Perm X → ℝ, (∀ σ, 0 ≤ p σ) ∧ ∑ σ, p σ = 1 ∧
      ∀ x : X, ∀ i : I, chance p (fun σ => e (σ x) = i) = P x i := by
  let M : Matrix X X ℝ := Matrix.of fun x y => P x (e y)
  have ds : M ∈ doublyStochastic ℝ X := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun x y => nonneg _ _,?_,?_⟩
    · intro x
      exact (e.sum_comp (fun i : I => P x i)).trans
        ((sum_attach I (P x)).trans (rows x x.2))
    intro y
    exact (sum_attach X (fun x => P x (e y))).trans (cols _ (e y).2)
  obtain ⟨p,nn,one,eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic ds
  refine ⟨p,nn,one,?_⟩
  intro x i
  obtain ⟨y,rfl⟩ := e.surjective i
  have h := congrArg (fun A : Matrix X X ℝ => A x y) eq
  change (∑ σ, p σ • σ.permMatrix ℝ) x y = P x (e y) at h
  rw [Matrix.sum_apply] at h
  rw [chance,sum_filter]
  simpa [Equiv.toPEquiv_apply,mul_ite] using h

end
end ABSS.Flow
