import Conjectures.PathPairMainPrice

namespace PathPair.Main
open Finset Real Price
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [Nonempty V] {d b r J : ℕ} {q : Fin d → ℕ}
    [Nonempty (Word q)] [NeZero b] {t κ ρ δ : ℝ}

theorem select_lists (Z : Finset V)
    (s : Enough δ r (b^2) J (Fintype.card V) ((2*b+d+1)*Fintype.card (Word q))
      (b*Fintype.card (Word q)) (b*Fintype.card (Word q)))
    (ht : 0 < t) (hk : 0 < κ) (he : ρ * exp t ≤ 1 - κ)
    (size : (Fintype.card V:ℝ) ≤ 2*ρ*b^2*Fintype.card (Word q)) :
    ∃ L K : V → Fin r → Port q b, ∀ (P : Type) [Fintype P] (x y : P → V),
      Function.Injective (Sum.elim x y) → Choices Z J L K δ t κ x y := by
  classical
  let _ : NeZero r := ⟨s.length.ne'⟩
  rw [← card_resource,← card_port] at s
  obtain ⟨L,K,good,l,k⟩ := lists (uses (q:=q) (b:=b)) capacity t s
  exact ⟨L,K,fun _ _ _ _ inj => choose ht hk s.pos he size good l k Z inj⟩

end
end PathPair.Main
