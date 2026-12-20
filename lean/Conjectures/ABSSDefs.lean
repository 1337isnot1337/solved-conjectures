import Conjectures.CliqueFreePackingLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

/-! Rows and labels carry the same group map, after a permutation of
the labels. Empty groups are permitted. An edge of the conflict graph
requires an edge in *both* coordinates. -/

variable {V : Type}

abbrev Cell (V : Type) := V × V

def side (b : Bool) (a : Cell V) : V := if b then a.2 else a.1

def cell (b : Bool) (x i : V) : Cell V := if b then (i,x) else (x,i)

@[simp] theorem side_cell (b : Bool) (x i : V) : side b (cell b x i) = x := by
  cases b <;> rfl

@[simp] theorem side_other (b : Bool) (x i : V) : side (!b) (cell b x i) = i := by
  cases b <;> rfl

theorem cell_flip (b : Bool) (x i : V) : cell (!b) i x = cell b x i := by
  cases b <;> rfl

theorem cell_eta (b : Bool) (a : Cell V) : cell b (side b a) (side (!b) a) = a := by
  cases b <;> rfl

theorem cell_inj (b : Bool) (x : V) : Injective (cell b x) := fun _ _ eq => by
  simpa only [side_other] using congrArg (side (!b)) eq

/-- The sum of common-neighbor counts over the neighbors of each
vertex admits a power saving. This controls joint strikes in the
bounded triple-codegree version of the packing argument. -/
def SparseRows [Fintype V] [DecidableEq V] (R : V → V → Prop) :=
  ∀ d : ℝ, 1 ≤ d → (∀ x, ((univ.filter (R x)).card:ℝ) ≤ d) →
    ∀ x, (∑ y ∈ univ.filter (R x),
      (((univ.filter (R x)) ∩ (univ.filter (R y))).card:ℝ)) ≤ d^(1.75:ℝ)

structure Board (V : Type) [Fintype V] [DecidableEq V] where
  g : V → V
  R : V → V → Prop
  L : V → V → Prop
  rs : ∀ {x y}, R x y → R y x
  ls : ∀ {i j}, L i j → L j i
  ri : ∀ x, ¬ R x x
  li : ∀ i, ¬ L i i
  tri : ((∀ {x y z}, R x y → R x z → R y z → False) ∨
    (∀ {i j k}, L i j → L i k → L j k → False)) ∨ SparseRows R

namespace Board
variable [Fintype V] [DecidableEq V]

variable (G : Board V)

def edge (a c : Cell V) := G.R a.1 c.1 ∧ G.L a.2 c.2

theorem symm {a c : Cell V} (e : G.edge a c) : G.edge c a := ⟨G.rs e.1,G.ls e.2⟩

theorem triangle (h : ¬SparseRows G.R) {a c u : Cell V} (e : G.edge a c) (g : G.edge a u)
    (k : G.edge c u) : False := (G.tri.resolve_right h).elim (fun f => f e.1 g.1 k.1) (fun f => f e.2 g.2 k.2)

def group (A : V) := univ.filter fun x => G.g x = A

def linked (A B : V) := ∃ x ∈ G.group A, ∃ y ∈ G.group B, G.R x y

def pool (U : Finset V) (A : V) := U.filter fun x => G.g x = A

@[simp] theorem mem_pool {U : Finset V} {A x : V} :
    x ∈ G.pool U A ↔ x ∈ U ∧ G.g x = A := mem_filter

@[simp] theorem mem_group {A x : V} : x ∈ G.group A ↔ G.g x = A := by simp [group]

end Board

end
end ABSS
