import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace FourierDim
open Finset Real
noncomputable section

variable {Y : Type} [Fintype Y]

def KL (Q P : Y → ℝ) : ℝ := ∑ y, Q y * log (Q y / P y)

variable [DecidableEq Y]

def K (q : ℕ) (y : Y) (w : Fin q → Y) : ℝ :=
  ∑ i, if w i = y then (Fintype.card Y : ℝ) / ((Fintype.card (Fin q → Y) : ℝ) * q) else 0

theorem K_nonneg (q : ℕ) (y : Y) (w : Fin q → Y) : 0 ≤ K q y w := by
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem K_mem {q : ℕ} {y : Y} {w : Fin q → Y} (h : 0 < K q y w) : ∃ i, w i = y := by
  by_contra! hn
  simp [K,hn] at h

end
end FourierDim
