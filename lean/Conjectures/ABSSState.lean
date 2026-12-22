import Conjectures.ABSSDefs

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

/-- The two residual vertex sets and the weights on their product. -/
structure State (G : Board V) where
  X : Finset V
  I : Finset V
  w : Cell V → ℝ

namespace State

variable (S : State G)

def live (b : Bool) := if b then S.I else S.X
def part (b : Bool) (A : V) := G.pool (S.live b) A
def line (b : Bool) (x : V) := S.part (!b) (G.g x)
def allowed (a : Cell V) := a.1 ∈ S.X ∧ a.2 ∈ S.I ∧ G.g a.1 = G.g a.2

theorem mem_line {b : Bool} {x i : V} :
    i ∈ S.line b x ↔ i ∈ S.live (!b) ∧ G.g i = G.g x := G.mem_pool

theorem valid {b : Bool} {x i : V} :
    S.allowed (cell b x i) ↔ x ∈ S.live b ∧ i ∈ S.line b x := by
  rw [mem_line]
  cases b <;> simp only [allowed,cell,live,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false] <;> grind

def balanced := ∀ A, (S.part false A).card = (S.part true A).card

/-- Restricting to these entries also respects the earlier assignments. -/
def solves (f : V → V) :=
  Set.BijOn f ↑S.X ↑S.I ∧
  (∀ x ∈ S.X, G.g (f x) = G.g x ∧ 0 < S.w (x,f x)) ∧
  ∀ x ∈ S.X, ∀ y ∈ S.X, G.R x y → ¬G.L (f x) (f y)

def solved := ∃ f, S.solves f

def subboard (T : State G) (D : Finset V) (f : V → V) :=
  T.X = S.X \ D ∧ T.I = S.I \ D.image f ∧
  (∀ x ∈ T.X, ∀ i ∈ T.I, 0 < T.w (x,i) → 0 < S.w (x,i) ∧
    ∀ y ∈ D, ¬G.edge (x,i) (y,f y))

end State

end
end ABSS
