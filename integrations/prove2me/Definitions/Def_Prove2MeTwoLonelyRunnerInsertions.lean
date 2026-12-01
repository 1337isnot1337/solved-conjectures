import Mathlib

namespace Prove2MeTwoLonelyRunnerInsertions

noncomputable def phaseDistance (x : ℝ) : ℝ :=
  let f := x-(Int.floor x : ℝ)
  min f (1-f)

noncomputable def delay (p : ℕ) : ℝ := 1/((p : ℝ)+2)

noncomputable def window (p : ℕ) : Set ℝ := Set.Icc (delay p) (1/(p : ℝ))

def ValidAcceleration (p : ℕ) (m : Fin (p-1) → ℕ) : Prop :=
  ∀ i, let r := i.val+1
       let s := p-r
       0 < m i ∧ ∀ k : ℕ, s ≤ k → k < m i * s → 1 < Nat.gcd r k

end Prove2MeTwoLonelyRunnerInsertions
