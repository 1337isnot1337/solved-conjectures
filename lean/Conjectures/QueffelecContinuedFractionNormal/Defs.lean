import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card

/-!
# Continued fraction normality and block complexity

Positions are indexed from zero. `partialQuotient x i` is the partial quotient after the integer
part of `x` obtained by iterating `x ↦ {1/x}` on the fractional part. For a word `w` the value
`endpoint w t` is the inverse branch of the word at `t`, so the cylinder of `w` is the interval
between `endpoint w 0` and `endpoint w 1`, and its mass for `dt / ((1 + t) log 2)` is the quotient
in `NormalCF`. `complexity b x n` is the number of different blocks of length `n` occurring
anywhere in the base-`b` expansion of the fractional part of `x`.
-/

namespace QueffelecContinuedFractionNormal

open Filter

/-- The digit of `x` at position `i + 1` after the point in base `b`. -/
noncomputable def digit (b : ℕ) (x : ℝ) (i : ℕ) : ℕ := ⌊(b : ℝ) * Int.fract ((b : ℝ) ^ i * x)⌋₊

/-- The continued fraction map. -/
noncomputable def gauss (x : ℝ) : ℝ := Int.fract x⁻¹

/-- The partial quotient of index `i + 1`. -/
noncomputable def partialQuotient (x : ℝ) (i : ℕ) : ℕ := ⌊(gauss^[i] (Int.fract x))⁻¹⌋₊

/-- The word `w` occurs in the partial quotients of `x` from index `i` on. -/
def Occurs {k : ℕ} (x : ℝ) (w : Fin k → ℕ) (i : ℕ) : Prop :=
  ∀ j, partialQuotient x (i + j.val) = w j

/-- The inverse branch of a word, applied to `t`. -/
noncomputable def endpoint {k : ℕ} (w : Fin k → ℕ) (t : ℝ) : ℝ :=
  (List.ofFn w).foldr (fun a y => ((a : ℝ) + y)⁻¹) t

open scoped Classical in
/-- Every nonempty word of positive integers occurs with its Gauss frequency. -/
def NormalCF (x : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ w : Fin k → ℕ, (∀ j, 0 < w j) →
    Tendsto (fun n : ℕ => (((Finset.range n).filter fun i => Occurs x w i).card : ℝ) / n)
      atTop (nhds (|Real.log (1 + endpoint w 1) - Real.log (1 + endpoint w 0)| / Real.log 2))

/-- The number of distinct blocks of length `n` in the base-`b` expansion of `x`. -/
noncomputable def complexity (b : ℕ) (x : ℝ) (n : ℕ) : ℕ :=
  (Set.range fun i : ℕ => fun j : Fin n => digit b x (i + j.val)).ncard

end QueffelecContinuedFractionNormal
