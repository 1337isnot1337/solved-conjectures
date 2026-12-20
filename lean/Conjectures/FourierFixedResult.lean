import Conjectures.FourierFixedQueries

/-! The minimum length of a fixed list of parity queries is the
dimension of the span of the Fourier support. -/

namespace FourierDim.Fixed
open Module Project
noncomputable section

theorem optimal {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
    [Fintype (Input G)] (F : Input G → ℝ) :
    IsLeast {m : ℕ | ∃ Q : Fin m → G, ∀ x y : Input G, (∀ i, x (Q i) = y (Q i)) → F x = F y}
      (finrank (ZMod 2) (Submodule.span (ZMod 2) (Pairs.support (coeff F) : Set G))) := by
  constructor
  · obtain ⟨Q,hQ⟩ := basis_queries (coeff F)
    rw [inversion] at hQ
    exact ⟨Q,hQ⟩
  · rintro m ⟨Q,hQ⟩
    apply queries_lower (coeff F) Q
    rw [inversion]
    exact hQ

end
end FourierDim.Fixed
