import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Counting discarded pairs through uniform coordinates (README, "All prefixes")

The README bounds the proportion of discarded pairs between two levels by fixing all data of the
two marks except a few coordinates, which are uniformly distributed. This file states that
argument once.

`card_bad_le_of_uniform`: let `φ : α → γ` take every value of `Θ` on exactly `k` elements of `X`
(and only values in `Θ`), and `ψ : β → δ` every value of `Θ'` on exactly `k'` elements of `X'`.
If every bad pair `(x, x')` has `(φ x, ψ x') ∈ R`, then there are at most `k k' |R|` bad pairs in
`X × X'`. With `|X| = k |Θ|` and `|X'| = k' |Θ'|`, a bad set `R` of proportion `ε` in `Θ × Θ'`
gives a proportion at most `ε` of bad pairs.
-/

open Finset

namespace CillerueloQuasiSidon

/-- **Discarded pairs through uniform coordinates.** See the module docstring. -/
theorem card_bad_le_of_uniform {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ]
    (X : Finset α) (X' : Finset β) (φ : α → γ) (ψ : β → δ) (Θ : Finset γ) (Θ' : Finset δ)
    (k k' : ℕ) (hφ : ∀ θ ∈ Θ, (X.filter fun x => φ x = θ).card = k)
    (hψ : ∀ θ ∈ Θ', (X'.filter fun x => ψ x = θ).card = k')
    (R : Finset (γ × δ)) (hR : R ⊆ Θ ×ˢ Θ') (bad : α → β → Prop) [∀ x x', Decidable (bad x x')]
    (hbad : ∀ x ∈ X, ∀ x' ∈ X', bad x x' → (φ x, ψ x') ∈ R) :
    ((X ×ˢ X').filter fun p => bad p.1 p.2).card ≤ k * k' * R.card := by
  have hsub : ((X ×ˢ X').filter fun p => bad p.1 p.2) ⊆
      R.biUnion fun q => (X.filter fun x => φ x = q.1) ×ˢ (X'.filter fun x => ψ x = q.2) := by
    intro p hp
    simp only [mem_filter, mem_product] at hp
    refine mem_biUnion.2 ⟨(φ p.1, ψ p.2), hbad _ hp.1.1 _ hp.1.2 hp.2, ?_⟩
    simp only [mem_product, mem_filter, and_true]
    exact ⟨hp.1.1, hp.1.2⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  calc ∑ q ∈ R, ((X.filter fun x => φ x = q.1) ×ˢ (X'.filter fun x => ψ x = q.2)).card
      = ∑ _q ∈ R, k * k' := by
        refine sum_congr rfl fun q hq => ?_
        have hq' := hR hq
        rw [mem_product] at hq'
        rw [card_product, hφ _ hq'.1, hψ _ hq'.2]
    _ = k * k' * R.card := by rw [sum_const, smul_eq_mul, mul_comm]

end CillerueloQuasiSidon
