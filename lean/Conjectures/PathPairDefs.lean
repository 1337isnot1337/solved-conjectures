import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Pairings may use all or some of the terminals. Realized paths may
share vertices, and they must have pairwise disjoint edge lists. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

variable {V I : Type}

def Routes (G : SimpleGraph V) (x y : I → V) : Prop :=
  ∃ p : ∀ i, G.Walk (x i) (y i), (∀ i, (p i).IsPath) ∧
    ∀ i j, i ≠ j → ∀ e, e ∈ (p i).edges → e ∉ (p j).edges

def PathPairable (G : SimpleGraph V) : Prop :=
  ∀ (I : Type) [Fintype I] (x y : I → V), Function.Injective (Sum.elim x y) → Routes G x y

def Complete (G : SimpleGraph V) : Prop :=
  ∀ (I : Type) [Fintype I] (x y : I → V), Function.Bijective (Sum.elim x y) → Routes G x y

def D (n : ℕ) : ℝ := Real.log n / Real.log (Real.log n)

def Upper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
    ∃ G : SimpleGraph (Fin n), PathPairable G ∧ (G.maxDegree:ℝ) ≤ (1+ε)*D n

end
end PathPair
