import Conjectures.FourierFixedSpan
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace FourierDim.Fixed
open Module Project
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem basis_queries (f : G → ℝ) :
    ∃ Q : Fin (finrank (ZMod 2) (Submodule.span (ZMod 2) (Pairs.support f : Set G))) → G,
      ∀ x y : Input G, (∀ i, x (Q i) = y (Q i)) → eval f x = eval f y := by
  let D := Submodule.span (ZMod 2) (Pairs.support f : Set G)
  let b := finBasis (ZMod 2) D
  refine ⟨fun i => (b i).val,fun x y answers => ?_⟩
  have eq : x.comp D.subtype = y.comp D.subtype := b.ext answers
  exact (determines_iff f D).mpr le_rfl x y fun a ha => LinearMap.congr_fun eq ⟨a,ha⟩

theorem queries_lower (f : G → ℝ) {m : ℕ} (Q : Fin m → G)
    (enough : ∀ x y : Input G, (∀ i, x (Q i) = y (Q i)) → eval f x = eval f y) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Pairs.support f : Set G)) ≤ m := by
  let D := Submodule.span (ZMod 2) (Set.range Q)
  have sub : Submodule.span (ZMod 2) (Pairs.support f : Set G) ≤ D := by
    apply (determines_iff f D).mp
    exact fun x y eq => enough x y fun i => eq (Q i) (Submodule.subset_span (Set.mem_range_self i))
  exact (Submodule.finrank_mono sub).trans ((finrank_range_le_card Q).trans (Fintype.card_fin m).le)

end
end FourierDim.Fixed
