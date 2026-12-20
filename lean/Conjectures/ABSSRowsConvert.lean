import Conjectures.ABSSRowsSetup

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {X Z : Finset V} {R : V → V → Prop}
    {C : Type} {I : Finset C} {w : V → C → ℝ} {e : C → C → ℝ} {b : ℝ}
    {A : Finset (Finset V)}

/-- A subdivision of a single parent X. The final field allows prescribed
neighborhoods from previously treated parents. -/
structure Piece (X : Finset V) (h : V → V) (R : V → V → Prop)
    (I : Finset C) (A : Finset (Finset V)) (w : V → C → ℝ) (e : C → C → ℝ)
    (b : ℝ) : Prop where
  kept : ∀ x ∈ X, h x ∈ X
  apart : ∀ x ∈ X, ∀ y ∈ X, R x y → h x ≠ h y
  lo : ∀ z ∈ X, (fiber X h z).Nonempty → b ≤ vol (fiber X h z)
  hi : ∀ z ∈ X, vol (fiber X h z) ≤ 2*b
  col : ∀ z ∈ X, ∀ i ∈ I, column w (fiber X h z) i
  pair : ∀ z ∈ X, ∀ i ∈ I, ∀ j ∈ I, correlation w e (fiber X h z) (i,j)
  cross : ∀ z ∈ X, ∀ t ∈ X, z ≠ t →
    (fiber X h z ∩ around R (fiber X h t)).card < 40
  side : ∀ z ∈ X, ∀ U ∈ A, (fiber X h z ∩ U).card < 40

theorem pull_piece {f : X → X}
    (r : Picked f (inside X R) I (A.image (pulled X)) (fun x => w x.val) e b) :
    Piece X (project X f) R I A w e b := by
  have rep (z : V) (a : z ∈ X) : fiber X (project X f) z = forget (tile f ⟨z,a⟩) :=
    project_tile f ⟨z,a⟩
  refine ⟨project_mem f,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy adj eq
    rw [project,project,dite_eq_left hx,dite_eq_left hy] at eq
    exact r.apart ⟨x,hx⟩ ⟨y,hy⟩ adj (Subtype.ext eq)
  · intro z a u
    rw [rep _ a,vol,forget_card]
    rw [rep _ a,← card_pos,forget_card] at u
    exact r.layout.low _ (active.mpr (card_pos.mp u))
  · intro z a
    rw [rep _ a,vol,forget_card]
    exact r.layout.high _
  · intro z a i hi
    rw [rep _ a,column,vol,forget_card,forget,sum_image Subtype.val_injective.injOn]
    exact r.col _ i hi
  · intro z a i hi j hj
    rw [rep _ a,correlation,vol,forget_card,forget,sum_image Subtype.val_injective.injOn]
    exact r.pair _ i hi j hj
  · intro z a t u ne
    rw [rep _ a,rep _ u,forget_inter,pulled_around,forget_card]
    exact r.cross _ _ (fun eq => ne (congrArg Subtype.val eq))
  intro z a U m
  rw [rep _ a,forget_inter,forget_card]
  exact r.side _ _ (mem_image_of_mem _ m)
end
end ABSS.Rows
