module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Construction.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsFinite
public import Conjectures.Erdos66RemoteFactory
public import Conjectures.Erdos66ExperimentLimit

/-! The finite digit and a simultaneous assignment to the whole schedule. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66

/-- The digit works for every sufficiently large integer modulus, with
one choice of threshold before the prescribed family of tests. -/
theorem finite_digit : Digit.FiniteInput := Digit.wordInput.finiteInput

/-- The construction has no input involving an accuracy, horizon, or target. -/
theorem grids (c : ℝ) : ∃ B A, Timing c B ∧ Prepared B A :=
  schedule_exists finite_digit c

end Erdos66
