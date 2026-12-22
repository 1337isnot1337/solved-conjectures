import Conjectures.GrekosGrowthUniform

/-! A uniform threshold for a shape and a family of shift sets.
The threshold is chosen before the ambient group, the basis and
the shift generators. Sides have exact cardinality so later steps
can bound both the number of entries and the space for new sides. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums ent npos Wseq Wseq_card)
open Pointwise
universe u
noncomputable section

def GoodSides {G : Type*} [AddCommGroup G] (T A : Set G) (m n N : ℕ)
    (S : Fin n → Finset G) : Prop :=
  (∀ i, (S i).card = N) ∧ (∀ i, ∀ x ∈ S i, Bad T A m x) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j))

theorem GoodSides.size {G : Type*} [AddCommGroup G] {T A : Set G} {m n N : ℕ}
    {S : Fin n → Finset G} (h : GoodSides T A m n N S) :
    (Fintype.piFinset S).card = N ^ n := by
  rw [Fintype.card_piFinset]
  simp [h.1]

def Avail (m : ℕ) {n : ℕ} (σ : Fin n → ℤ) (d j : ℕ) : Prop :=
  ∀ N : ℕ, ∃ L : ℕ, ∀ {G : Type u} [AddCommGroup G] [DecidableEq G]
    {T A : Set G} {pool : Finset G}, Hyp T A m pool → L ≤ pool.card →
    ∀ D : Finset G, D.card ≤ d → (∀ x ∈ D, x ∈ A) →
    ∃ S : Fin n → Finset G, GoodSides T A m n N S ∧
    ∀ F : Set G, F.Finite → ∃ z ∉ F, ∀ τ ∈ Fintype.piFinset S, ∀ w ∈ Wseq D j,
      z + ent σ τ w ∈ Sums A m

end
end GrekosOrderGrowth.Uniform
