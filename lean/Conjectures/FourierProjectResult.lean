import Conjectures.FourierProjectCount

/-! The restriction used for one nonadaptive step of Section 8. -/

namespace FourierDim.Project
open Finset
noncomputable section

theorem exists_large {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
    {f : G → ℝ} (corr : ∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0)
    (D : Submodule (ZMod 2) G) [Fintype (G ⧸ D)] [DecidableEq (G ⧸ D)] :
    ∃ g : (G ⧸ D) → ℝ, (∀ t, t ≠ 0 → ∑ x, g x * g (x+t) = 0) ∧
      Pairs.support g ⊆ (Pairs.support f).image D.mkQ ∧
      ((Pairs.support f).image D.mkQ).card ^ 2 ≤ (Pairs.support f).card * (Pairs.support g).card := by
  obtain ⟨x,hx⟩ := exists_answer D f
  exact ⟨restrict D f x,restrict_corr corr D x,restrict_support D f x,hx⟩

end
end FourierDim.Project
