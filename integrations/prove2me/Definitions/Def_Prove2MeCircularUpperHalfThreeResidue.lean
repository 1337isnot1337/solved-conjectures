import Mathlib

namespace Prove2MeCircularUpperHalfThreeResidue

def Colorable {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ c : G.edgeSet → ℝ, (∀ e, c e ∈ Set.Ico 0 r) ∧
    ∀ e f : G.edgeSet, e ≠ f → (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1 ≤ |c e-c f| ∧ |c e-c f| ≤ r-1

noncomputable def circleIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r | Colorable G r}

def MaximumDegree {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  (∀ v, Set.ncard (G.neighborSet v) ≤ d) ∧ ∃ v, Set.ncard (G.neighborSet v)=d

def ExistsWithIndex (n d : ℕ) (r : ℝ) : Prop :=
  ∃ G : SimpleGraph (Fin n), MaximumDegree G d ∧ circleIndex G=r

def UpperHalf (d : ℕ) : Prop :=
  ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), MaximumDegree G d ∧
    (d : ℝ)+1/2 < circleIndex G ∧ circleIndex G < (d : ℝ)+1

end Prove2MeCircularUpperHalfThreeResidue
