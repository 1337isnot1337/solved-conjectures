import Conjectures.FourierDepthTransport
import Conjectures.FourierProjectRestriction
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod

/-! Fixing the answers on a basis of D makes the remaining input an
affine translate of a linear functional on the quotient by D. -/

namespace FourierDim.Depth
open Finset Project Module
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem basis_batch (D : Submodule (ZMod 2) G) :
    ∃ A : Finset G, A.card ≤ finrank (ZMod 2) D ∧
      ∀ x y : Input G, (∀ a ∈ A, y a = x a) →
        ∃ z : Input (G ⧸ D), x + z.comp D.mkQ = y := by
  let b := finBasis (ZMod 2) D
  let r := fun i => (b i).val
  refine ⟨univ.image r,card_image_le.trans ?_,?_⟩
  · simp
  intro x y same
  have eq : y.comp D.subtype = x.comp D.subtype := by
    apply b.ext
    exact fun i => same (r i) (mem_image_of_mem r (mem_univ i))
  have ker : D ≤ LinearMap.ker (y-x) := by
    intro a ha
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (LinearMap.congr_fun eq ⟨a,ha⟩))
  exact ⟨D.liftQ (y-x) ker,by rw [D.liftQ_mkQ,add_comm,sub_add_cancel]⟩

theorem lift_leaf (D : Submodule (ZMod 2) G) [Fintype (G ⧸ D)] [DecidableEq (G ⧸ D)]
    (f : G → ℝ) (x : Input G) {T : Tree (G ⧸ D)}
    (h : Computes T (eval (restrict D f x))) :
    ∃ U : Tree G, U.depth ≤ T.depth ∧
      ∀ z : Input (G ⧸ D), U.run (x + z.comp D.mkQ) = eval f (x + z.comp D.mkQ) := by
  choose r hr using D.mkQ_surjective
  refine ⟨T.transport r (fun a => x (r a)),T.depth_transport _ _,fun z => ?_⟩
  rw [Tree.run_transport r _ _ z ?_,h z,restrict_eval]
  intro a
  simp [hr]

end
end FourierDim.Depth
