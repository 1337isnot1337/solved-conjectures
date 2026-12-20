import Conjectures.ABSSScore
import Conjectures.ABSSDegree

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

def track (γ : ℝ) (b : Bool) (U : Finset V) (u : ℝ) (ω : V → Option V) :=
  (tally b U u).near A γ ω ∧ A.few b U u γ ω

structure Good (γ : ℝ) (ω : V → Option V) : Prop where
  groups : ∀ t b, A.track γ b (S.part b t) (2*A.B) ω
  degree : ∀ x ∈ S.X, A.track γ false (S.neighbors x) A.d ω
  forb : ∀ i ∈ S.I, ∀ t, G.linked (G.g i) t → A.track γ true (S.foes i t) A.Q ω
  strength : ∀ b, ∀ x ∈ S.live b, (A.strength b x).near A γ ω
  pairs : ∀ b, ∀ x ∈ S.live b, (A.pairsTest b x).near A γ ω
  gram : ∀ i ∈ S.I, ∀ j ∈ S.part true (G.g i), (A.gram i j).near A γ ω

structure Thin (τ : ℝ) : Prop where
  strength : ∀ b, ∀ x ∈ S.live b, (A.strength b x).Sparse A τ
  pairs : ∀ b, ∀ x ∈ S.live b, (A.pairsTest b x).Sparse A τ
  gram : ∀ i ∈ S.I, ∀ j ∈ S.part true (G.g i), (A.gram i j).Sparse A τ

structure Limits (τ γ t : ℝ) : Prop where
  b1 : 1 ≤ A.B
  d1 : 1 ≤ A.d
  q1 : 1 ≤ A.Q
  τ0 : 0 ≤ τ
  γ0 : 0 ≤ γ
  t0 : 0 ≤ t
  wideB : 1 ≤ τ*A.B
  wideD : 1 ≤ τ*A.d
  wideQ : 1 ≤ τ*A.Q
  bound : t*τ*A.K^2 ≤ 1
  prob : 2*t*τ*A.K^4 ≤ γ
  rej : 32*A.θ^2*(A.H+1) ≤ γ

end Round

end
end ABSS
