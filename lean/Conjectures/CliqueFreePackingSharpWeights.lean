import Conjectures.CliqueFreePackingSharpIteration
import Conjectures.CliqueFreePackingInitial

/-! Normalized cell weights, the two survival factors and statistics
for a row or column of a triangle-free correspondence board. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

structure Weights (B : Type) (k : ℕ) (V : Type) where
  x : Cell B k V → ℝ
  counter : Cell B k V → ℕ
  πr : B → Fin k → ℝ
  πc : B → V → ℝ

variable {B V : Type} {k : ℕ}

def Weights.π (f : Weights B k V) (b : B) : Fin k ⊕ V → ℝ :=
  Sum.elim (f.πr b) (f.πc b)

def Weights.w (f : Weights B k V) (i : Cell B k V) :=
  f.πr i.1 i.2.1 * f.πc i.1 i.2.2 * f.x i

def Weights.u (f : Weights B k V) (b : B) (z : Fin k ⊕ V) (i : Cell B k V) :=
  f.π b z * f.x i

variable [Fintype B] [Fintype V]

def line (D : B → Board k V) (b : B) (z : Fin k ⊕ V) : Finset (Cell B k V) :=
  Sum.elim (resource (support D b) row) (resource (support D b) col) z

def tally (D : B → Board k V) (f : Weights B k V) (b : B) (z : Fin k ⊕ V)
    (g : Cell B k V → ℝ) := ∑ i ∈ line D b z, f.u b z i * g i

def remaining (N : Cell B k V → Finset (Cell B k V)) (f : Weights B k V) (K : ℝ)
    (i : Cell B k V) := ∑ j ∈ N i, f.x j * (K - f.counter j)

structure Stats where
  W : ℝ
  Y : ℝ
  J : ℝ
  B : ℝ
  Q : ℝ

def stats (G : SimpleGraph V) (D : B → Board k V) (f : Weights B k V)
    (a : Rates) (b : B) (z : Fin k ⊕ V) : Stats :=
  let N := boardNeighbors G D
  let H := load N f.x
  let T := tally D f b z
  ⟨∑ i ∈ line D b z, f.u b z i, T H, T (fun i => f.counter i),
    T (remaining N f a.K), T (fun i => max (H i-a.R₀) 0 ^ 2)⟩

end
end CliqueFreePacking.Sharp
