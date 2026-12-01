import Mathlib

namespace Prove2MeAthanasiadisChapotonPolar

def Ideal {V : Type*} (r : V → V → Prop) (I : Set V) : Prop :=
  ∀ u v, r u v → v ∈ I → u ∈ I

noncomputable def indicator {V : Type*} (I : Set V) : V → ℝ := by
  classical
  exact fun i => if i ∈ I then 1 else 0

noncomputable def polar {V : Type*} (r : V → V → Prop) : Set (V → ℝ) :=
  convexHull ℝ ((Set.range (fun i : V => -indicator {i})) ∪
    {x | ∃ I : Set V, Ideal r I ∧ x=indicator I})

def intCast {V : Type*} (x : V → ℤ) : V → ℝ :=
  fun i => (x i : ℝ)

noncomputable def latticePoints {V : Type*} (r : V → V → Prop) (m : ℕ) :
    Set (V → ℤ) :=
  {x | intCast x ∈ (fun z : V → ℝ => (m : ℝ) • z) '' polar r}

end Prove2MeAthanasiadisChapotonPolar
