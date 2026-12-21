import Conjectures.MooreBiResult
import Conjectures.MooreGapEntry

/-! A common eigenbasis for the adjacency matrix and the error
matrix, retaining both principal directions. -/

namespace MooreGap.Joint
open Finset Matrix Spectrum EvenWalk
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def gap (V : Type) [Fintype V] (d m : ℕ) : ℝ :=
  |(Fintype.card V:ℝ) - 2*T d m|/2

structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (d m : ℕ)
    (c : G.Coloring (Fin 2)) (σ : ℝ) where
  herm : (G.adjMatrix ℝ).IsHermitian
  i : V
  j : V
  ne : j ≠ i
  pos : herm.eigenvalues i = d
  neg : herm.eigenvalues j = -(d:ℝ)
  e : V → ℝ
  eig : ∀ l, E G d m c σ *ᵥ column herm l = e l • column herm l
  bound : ∀ l, |e l| ≤ gap V d m
  outside : ∀ l, l ≠ i → l ≠ j → e l = σ * -Roots.P ((d:ℝ)-1) m (herm.eigenvalues l)
  first : e i = gap V d m
  second : e j = (if Even m then 1 else -1) * gap V d m

end
end MooreGap.Joint
