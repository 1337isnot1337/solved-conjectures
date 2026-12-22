import Conjectures.PathPairMeanLoad

namespace PathPair.Main
open Finset Real Price
open scoped Classical
noncomputable section

variable {P V X : Type} [Fintype P] [Fintype V] [DecidableEq X] {r J : ℕ} {Z : Finset V}
    {x y : P → V} {L K : V → Fin r → X}

def Entry (Z : Finset V) (J : ℕ) (L : V → Fin r → X) (v : V) (a : X) : Prop :=
  v ∉ Z ∧ v ∉ excluded L J ∧ ∃ i, L v i = a

def accepted (Z : Finset V) (J : ℕ) (L K : V → Fin r → X) (x y : P → V) :=
  univ.filter fun p => (x p ∉ Z ∧ x p ∉ excluded L J) ∧
    (y p ∉ Z ∧ y p ∉ excluded K J)

omit [Fintype P] [Fintype V] in
theorem injective_ends (inj : Function.Injective (Sum.elim x y)) :
    Function.Injective x ∧ Function.Injective y := by
  constructor
  · intro i j h
    exact Sum.inl.inj (inj (a₁:=Sum.inl i) (a₂:=Sum.inl j) h)
  · intro i j h
    exact Sum.inr.inj (inj (a₁:=Sum.inr i) (a₂:=Sum.inr j) h)

theorem accepted_size (inj : Function.Injective (Sum.elim x y))
    {δ : ℝ} (l : ((excluded L J).card:ℝ) ≤ δ*Fintype.card V)
    (k : ((excluded K J).card:ℝ) ≤ δ*Fintype.card V) (Z : Finset V) :
    (Fintype.card P:ℝ) - (accepted Z J L K x y).card ≤ 2*Z.card + 2*δ*Fintype.card V := by
  classical
  let S := accepted Z J L K x y
  let U := univ.filter (fun p => x p ∈ Z ∪ excluded L J)
  let W := univ.filter (fun p => y p ∈ Z ∪ excluded K J)
  have cover : (univ : Finset P) ⊆ S ∪ (U ∪ W) := by
    intro p _
    by_cases h : p ∈ U ∪ W
    · exact mem_union_right _ h
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    simpa only [U,W,mem_union,mem_filter,mem_univ,true_and,not_or] using h
  obtain ⟨hx,hy⟩ := injective_ends inj
  have a : U.card ≤ Z.card + (excluded L J).card :=
    (card_le_card_of_injOn x (fun _ h => (mem_filter.mp h).2) hx.injOn).trans
      (card_union_le Z _)
  have b : W.card ≤ Z.card + (excluded K J).card :=
    (card_le_card_of_injOn y (fun _ h => (mem_filter.mp h).2) hy.injOn).trans
      (card_union_le Z _)
  have h : Fintype.card P ≤ S.card + ((Z.card + (excluded L J).card) +
      (Z.card + (excluded K J).card)) := by
    rw [← card_univ]
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (add_le_add a b)) _))
  have c : (Fintype.card P:ℝ) ≤ (S.card:ℝ) + ((Z.card + ((excluded L J).card:ℝ)) +
      (Z.card + ((excluded K J).card:ℝ))) := by exact_mod_cast h
  unfold S at c
  linarith only [c,l,k]

end
end PathPair.Main
