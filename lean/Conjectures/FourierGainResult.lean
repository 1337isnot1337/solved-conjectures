import Conjectures.FourierGainWalk
import Conjectures.FourierPlanesResult
import Conjectures.FourierEdgesResult

/-! The support projection theorem. A gain bound for every subspace would
produce a walk whose common noise forces a larger gain. -/

namespace FourierDim
open Finset Filter Module
open scoped Classical
noncomputable section

theorem gain : ∀ᶠ s : ℕ in atTop,
    ∀ {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (f : G → ℝ) (S : Finset G), S = Pairs.support f → S.card = s →
    (∀ t : G, t ≠ 0 → ∑ x, f x * f (x+t) = 0) →
    ∃ D : Submodule (ZMod 2) G, (s:ℝ)^(0.50025:ℝ) * finrank (ZMod 2) D <
      (S.card:ℝ) - (S.image D.mkQ).card := by
  filter_upwards [Planes.many, Edges.walk, Info.Walk.forces_gain] with s many walk force
  intro G _ _ _ _ f S sf card corr
  by_contra! h
  obtain ⟨X,sub,⟨x,hx⟩,T,other,eqn,cap,alt,step,mass⟩ :=
    walk S card h (many f S sf card corr h)
  let : Nonempty ↥X := ⟨⟨x,hx⟩⟩
  let : Nonempty ↥S := ⟨⟨x,sub hx⟩⟩
  exact force T other sub card eqn cap alt step mass h

end
end FourierDim
