import Conjectures.PCFDefs
import Mathlib.Data.Finset.Prod

/-! The third rigidity bound uses ordered pairs, so each missing edge
in a neighborhood contributes twice. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

def gaps (N : V → Finset V) (x : V) : Finset (V × V) :=
  (N x).offDiag.filter fun p => p.2 ∉ N p.1

def deficit (N : V → Finset V) (A : V → Finset C) (x : V) : ℝ :=
  ∑ y ∈ N x, ((A y \ A x).card : ℝ)

structure Rigid (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ) (x : V) : Prop where
  degree : (Q:ℝ) - (N x).card < a^2*Q
  lists : deficit N A x < a^2*(Q:ℝ)^2/4
  missing : ((gaps N x).card:ℝ) < 2*a^2*(Q:ℝ)^2

def Flexible (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ) (x : V) :=
  ¬ Rigid N A Q a x

end
end PCF
