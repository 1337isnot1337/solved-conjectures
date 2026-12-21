import Conjectures.EightCycleQuadDefs

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n : ℕ}

def links (S : A → B → Prop) (a : A) := univ.filter (S a)

def arcs (S : A → B → Prop) := univ.filter (fun p : A × B => S p.1 p.2)

def farSet (S : A → B → Prop) (a : A) :=
  univ.filter fun z => (∃ d, S z d) ∧ z ≠ a ∧ ¬ ∃ c, S a c ∧ S z c

omit [Fintype A] in
@[simp] theorem link_iff : b ∈ links S a ↔ S a b := by simp [links]

@[simp] theorem arc_iff {p : A × B} : p ∈ arcs S ↔ S p.1 p.2 := by simp [arcs]

@[simp] theorem far_iff : z ∈ farSet S a ↔
    (∃ d, S z d) ∧ z ≠ a ∧ ¬ ∃ c, S a c ∧ S z c := by simp [farSet]

@[simp] theorem four_iff {p : B × A × B} : p ∈ fourPaths S a z ↔
    p.1 ≠ p.2.2 ∧ p.2.1 ≠ a ∧ p.2.1 ≠ z ∧
    S a p.1 ∧ S p.2.1 p.1 ∧ S p.2.1 p.2.2 ∧ S z p.2.2 := by
  rcases p with ⟨b,x,c⟩
  simp [fourPaths]

structure Closed (S : A → B → Prop) : Prop where
  row : ∀ {x b}, S x b → ∃ c, c ≠ b ∧ S x c
  col : ∀ {x b}, S x b → ∃ y, y ≠ x ∧ S y b
  step : ∀ {a z b c}, S a b → S z c → ¬ S a c → ∃ d x, S a d ∧ S x d ∧ S x c

omit [Fintype A] [Fintype B] in
theorem Closed.dual (g : Closed S) : Closed (flip S) where
  row := fun m => g.col m
  col := fun m => g.row m
  step := by
    intro a z b c u v n
    obtain ⟨d,x,l,m,r⟩ := g.step v u n
    exact ⟨x,d,r,m,l⟩

theorem dual_bounds (g : GraphBounds R h) : GraphBounds (flip R) h where
  two := by
    intro a x b c ne p q r s
    exact by_contra fun e => ne (g.two e p r q s)
  three := by
    intro a x y b c d e p q r s t u
    exact (g.three e r q p u t s).symm
  left := g.right
  right := g.left

theorem arcs_dual (S : A → B → Prop) : (arcs (flip S)).card = (arcs S).card := by
  refine card_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ ?_ ?_
  · intro x h; have a := arc_iff.mp h; exact arc_iff.mpr a
  · intro x h; have a := arc_iff.mp h; exact arc_iff.mpr a
  · intro x _; rfl
  intro x _
  rfl

end
end EightCycle.Quad
