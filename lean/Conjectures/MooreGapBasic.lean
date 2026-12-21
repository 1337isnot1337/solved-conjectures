import Conjectures.MooreWalkResult
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! The even-girth Moore bound is 2*T d m at girth 2*(m+1).
For bipartite graphs the same quantity bounds the order at diameter m+1. -/

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

def T (d m : ℕ) := ∑ j ∈ range (m+1), (d-1)^j

variable {V : Type} {G : SimpleGraph V}

def J (c : G.Coloring (Fin 2)) (m : ℕ) : Matrix V V ℝ :=
  Matrix.of fun u v => if Even m ↔ c u = c v then 1 else 0

variable [Fintype V] [DecidableEq V]

def E (G : SimpleGraph V) [DecidableRel G.Adj] (d m : ℕ) (c : G.Coloring (Fin 2)) (σ : ℝ) :=
  σ • (J c m - P ((d:ℝ)-1) (G.adjMatrix ℝ) m)

structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (d m : ℕ)
    (c : G.Coloring (Fin 2)) (σ : ℝ) : Prop where
  regular : G.IsRegularOfDegree d
  balanced : ∀ i : Fin 2, 2 * (univ.filter fun v => c v = i).card = Fintype.card V
  nonneg : ∀ u v, 0 ≤ E G d m c σ u v
  error : ∀ u, ∑ v, E G d m c σ u v = |(Fintype.card V:ℝ) - 2*T d m|/2
  diag : ∀ j ≤ m, ∀ u, P ((d:ℝ)-1) (G.adjMatrix ℝ) j u u =
    if Even j then 1 else 0
  binary : ∀ j < m, ∀ u v, P ((d:ℝ)-1) (G.adjMatrix ℝ) j u v = 0 ∨
    P ((d:ℝ)-1) (G.adjMatrix ℝ) j u v = 1
  commute : G.adjMatrix ℝ * J c m = J c m * G.adjMatrix ℝ

end
end MooreGap.EvenWalk
