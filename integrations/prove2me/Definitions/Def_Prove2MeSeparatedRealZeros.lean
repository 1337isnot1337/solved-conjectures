import Mathlib

namespace Prove2MeSeparatedRealZeros

open MeasureTheory Filter

noncomputable section

def tube (n : ℕ) : Set (Fin n → ℂ) := {z | ∀ i, 0 < (z i).re}

def embed {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => x i

end

end Prove2MeSeparatedRealZeros
