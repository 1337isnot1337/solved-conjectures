import Conjectures.FourierFixedFactor
import Mathlib.LinearAlgebra.Dimension.Free

namespace FourierDim.Fixed
open Module Project
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem messages (f : G → ℝ) :
    ∃ enc : Input G → Fin (finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Pairs.support f : Set G))) → ZMod 2,
      Function.Surjective enc ∧
      ∀ x y, enc x = enc y ↔ ∀ z, eval f (x+z) = eval f (y+z) := by
  let D := Submodule.span (ZMod 2) (Pairs.support f : Set G)
  let b := finBasis (ZMod 2) D
  refine ⟨fun x i => x (b i).val,?_,?_⟩
  · intro bits
    obtain ⟨x,hx⟩ := LinearMap.exists_extend (b.constr (ZMod 2) bits)
    refine ⟨x,?_⟩
    funext i
    exact (LinearMap.congr_fun hx (b i)).trans (b.constr_basis (ZMod 2) bits i)
  · intro x y
    rw [rows_iff]
    constructor
    · intro eq a ha
      have same : x.comp D.subtype = y.comp D.subtype := b.ext (congrFun eq)
      exact LinearMap.congr_fun same ⟨a,ha⟩
    · intro same
      exact funext fun i => same (b i).val (b i).property

end
end FourierDim.Fixed
