import Conjectures.FourierFixedBasis

/-! Deterministic fixed-length one-way communication for the addition
matrix. A protocol may encode the sender's input by any function. -/

namespace FourierDim.Fixed
open Module Project
noncomputable section

theorem one_way {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
    [Fintype (Input G)] (F : Input G → ℝ) :
    IsLeast {m : ℕ | ∃ (send : Input G → Fin m → ZMod 2)
        (recv : (Fin m → ZMod 2) → Input G → ℝ), ∀ x y, recv (send x) y = F (x+y)}
      (finrank (ZMod 2) (Submodule.span (ZMod 2) (Pairs.support (coeff F) : Set G))) := by
  obtain ⟨enc,onto,rows⟩ := messages (coeff F)
  rw [inversion] at rows
  choose lift right using onto
  constructor
  · refine ⟨enc,fun bits y => F (lift bits + y),fun x y => ?_⟩
    exact (rows _ x).mp (right (enc x)) y
  · rintro m ⟨send,recv,ok⟩
    have inj : Function.Injective (send ∘ lift) := by
      intro a b h
      have eq : send (lift a) = send (lift b) := h
      have same := (rows (lift a) (lift b)).mpr (fun y => by rw [← ok,← ok,eq])
      simpa only [right] using same
    have size := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at size
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size

end
end FourierDim.Fixed
