import Mathlib

namespace Prove2MeRecurringQuotients

open Filter
open scoped Classical

noncomputable section

def Bad (c x : ℝ) : Prop :=
  ∀ (q : ℕ), 1 ≤ q → ∀ a : ℤ, c ≤ (q : ℝ) * |(q : ℝ) * x - a|

def gauss (x : ℝ) : ℝ := Int.fract x⁻¹

def partialQuotient (x : ℝ) (i : ℕ) : ℕ :=
  ⌊(gauss^[i] (Int.fract x))⁻¹⌋₊

def Occurs {k : ℕ} (x : ℝ) (w : Fin k → ℕ) (i : ℕ) : Prop :=
  ∀ j, partialQuotient x (i+j.val) = w j

def den (x : ℝ) : ℕ → ℕ
  | 0 => 1
  | 1 => partialQuotient x 0
  | i+2 => partialQuotient x (i+1) * den x (i+1) + den x i

end

end Prove2MeRecurringQuotients
