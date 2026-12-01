import Mathlib

namespace Prove2MeBraunBrueggeMaximum

open scoped BigOperators

noncomputable def edgeVector {V : Type*} (u v : V) : V → ℝ := by
  classical
  exact Pi.single u 1 - Pi.single v 1

noncomputable def polytope {V : Type*} (G : SimpleGraph V) : Set (V → ℝ) :=
  convexHull ℝ {z | ∃ u v, G.Adj u v ∧ z = edgeVector u v}

def IsFacet {V : Type*} (G : SimpleGraph V) (F : Set (V → ℝ)) : Prop :=
  IsExposed ℝ (polytope G) F ∧ F.Nonempty ∧ F ≠ polytope G ∧
    ∀ S : Set (V → ℝ), IsExposed ℝ (polytope G) S →
      S ≠ polytope G → F ⊆ S → F = S

noncomputable def facetCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {F // IsFacet G F}

def oddFactor (a : ℕ) : ℕ :=
  a*(a-1).choose ((a-1)/2)

def benchmark (l : ℕ) : ℕ :=
  let evenLength := l-l%2
  let x := 2*((evenLength-2)/4)+1
  let y := evenLength-x
  2^(l-evenLength)*oddFactor x*oddFactor y

end Prove2MeBraunBrueggeMaximum
