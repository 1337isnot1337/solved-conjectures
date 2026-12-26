import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset

/-!
# Fort certificates for nonforcing sets

A force can never be the first force to enter a fort disjoint from the initial
blue set. We count sets with such a certificate, counting each blue set once
regardless of how many certificates it has.
-/

namespace Boyer
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A nonempty set whose exterior vertices never have exactly one neighbour in it. -/
def IsFort (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ v ∉ F, ((G.neighborFinset v) ∩ F).card ≠ 1

/-- A certificate allowing every vertex of the fort to stay white. -/
def Blocked (S : Finset V) : Prop :=
  ∃ F : Finset V, IsFort G F ∧ Disjoint S F

/-- The family of certified nonforcing sets of a prescribed size. -/
noncomputable def blockedSets (k : ℕ) : Finset (Finset V) :=
  (powersetCard k univ).filter (Blocked G)

@[simp] theorem mem_blockedSets {k : ℕ} {S : Finset V} :
    S ∈ blockedSets G k ↔ S.card = k ∧ Blocked G S := by
  simp [blockedSets]

end Boyer
