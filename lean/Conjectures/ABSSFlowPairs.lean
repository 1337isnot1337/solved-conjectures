import Conjectures.CliqueFreePacking

/-! The local hypotheses for the last assignment of labels to rows. Blocks may be empty. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

variable {V : Type}

def fiber [DecidableEq V] (X : Finset V) (g : V → V) (z : V) :=
  X.filter fun x => g x = z

def pairs (R : V → V → Prop) (X Y : Finset V) : ℕ :=
  ((X ×ˢ Y).filter fun p => R p.1 p.2).card

structure Block (X I : Finset V) (w : V → V → ℝ) (b K : ℝ) : Prop where
  size : X.card = I.card
  enough : X.Nonempty → b ≤ (X.card:ℝ)
  entry : ∀ x ∈ X, ∀ i ∈ I, 0 ≤ w x i ∧ w x i ≤ K
  row : ∀ x ∈ X, 9/10*(X.card:ℝ) ≤ ∑ i ∈ I, w x i
  col : ∀ i ∈ I, 9/10*(X.card:ℝ) ≤ ∑ x ∈ X, w x i
  excess : ∀ i ∈ I, ∑ j ∈ I, max ((∑ x ∈ X, w x i * w x j)-(X.card:ℝ)) 0 ≤
    (X.card:ℝ)^2/100

@[simp] theorem mem_fiber [DecidableEq V] {X : Finset V} {g : V → V} {z x : V} :
    x ∈ fiber X g z ↔ x ∈ X ∧ g x = z :=
  mem_filter

theorem pairs_symm {R : V → V → Prop} (s : ∀ ⦃x y⦄, R x y → R y x) (X Y : Finset V) :
    pairs R X Y = pairs R Y X := by
  let e := Equiv.prodComm V V
  apply card_bij' (fun p _ => e p) (fun p _ => e.symm p)
  · intro p hp
    simp only [mem_filter,mem_product] at hp
    exact mem_filter.mpr ⟨mem_product.mpr hp.1.symm,s hp.2⟩
  · intro p hp
    simp only [mem_filter,mem_product] at hp
    exact mem_filter.mpr ⟨mem_product.mpr hp.1.symm,s hp.2⟩
  · exact fun p _ => e.symm_apply_apply p
  exact fun p _ => e.apply_symm_apply p

end
end ABSS
