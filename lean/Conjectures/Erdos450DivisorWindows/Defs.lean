import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős #450, uniform divisor-window density: definitions and the two assumed inputs

The first block copies, verbatim, the definitions of the formalization goal
`integrations/prove2me/missions/erdos-450-divisor-windows`.

The second block defines Ford's divisor-log length `L(a)`, his set `P(x)` of squarefree integers
with all prime factors at most `x`, and his counting function `H(x,y,z)`. The two published
inputs from Ford that are not proved here are stated as the named hypotheses
`FordDivisorLogSum` and `FordCorollary2Lower`.
-/

namespace Erdos450DivisorWindows

/-! ## The goal's definitions -/

/-- `m` has a divisor strictly between `n` and `2n`. -/
def Marked (n m : ℕ) : Prop :=
  ∃ d : ℕ, n < d ∧ d < 2 * n ∧ d ∣ m

/-- The number of marked integers in the open window `(x, x+y)`, divided by `y`. -/
noncomputable def openDensity (n x y : ℕ) : ℝ :=
  (Set.ncard {m : ℕ | x < m ∧ m < x + y ∧ Marked n m} : ℝ) / (y : ℝ)

/-- The number of marked integers in the half-open window `(x, x+y]` (real `x`), divided by `y`. -/
noncomputable def halfOpenDensity (n : ℕ) (x : ℝ) (y : ℕ) : ℝ :=
  (Set.ncard {m : ℕ | x < (m : ℝ) ∧ (m : ℝ) ≤ x + (y : ℝ) ∧ Marked n m} : ℝ) / (y : ℝ)

/-- `D_n(y)`: the supremum of the open-window density over all natural starts. -/
noncomputable def worstDensity (n y : ℕ) : ℝ :=
  sSup (Set.range fun x : ℕ => openDensity n x y)

/-- `Y` is the least positive length from which every longer window has density at most `ε`. -/
def IsWindowThreshold (n : ℕ) (ε : ℝ) (Y : ℕ) : Prop :=
  IsLeast {t : ℕ | 0 < t ∧ ∀ y : ℕ, t ≤ y → worstDensity n y ≤ ε} Y

/-- `H = min(n, y/n)`. -/
noncomputable def windowScale (n y : ℕ) : ℝ :=
  min (n : ℝ) ((y : ℝ) / (n : ℝ))

/-- `δ = 1 - (1 + log log 2)/log 2`. -/
noncomputable def fordDelta : ℝ :=
  1 - (1 + Real.log (Real.log 2)) / Real.log 2

/-- `F(h) = (log h)^{-δ} (log log h)^{-3/2}`. -/
noncomputable def densityOrder (h : ℝ) : ℝ :=
  1 / (Real.rpow (Real.log h) fordDelta * Real.rpow (Real.log (Real.log h)) (3 / 2))

/-- `U(ε) = ε^{-1/δ} (log (1/ε))^{-3/(2δ)}`. -/
noncomputable def logThresholdOrder (ε : ℝ) : ℝ :=
  Real.rpow ε (-1 / fordDelta) * Real.rpow (Real.log (1 / ε)) (-3 / (2 * fordDelta))

/-! ## Ford's notation -/

/-- Ford's set `𝓛(a) = ⋃_{d ∣ a} [log d - log 2, log d)`. -/
def logUnion (a : ℕ) : Set ℝ :=
  ⋃ d ∈ a.divisors, Set.Ico (Real.log d - Real.log 2) (Real.log d)

/-- Ford's divisor-log length `L(a) = meas 𝓛(a)` (Lebesgue measure). -/
noncomputable def divisorLogLength (a : ℕ) : ℝ :=
  (MeasureTheory.volume (logUnion a)).toReal

open Classical in
/-- Ford's `P(x)`: the squarefree positive integers all of whose prime factors are at most `x`.
They divide the primorial of `⌊x⌋`, so the bound `a ≤ primorial ⌊x⌋` loses nothing
(`mem_fordP`). -/
noncomputable def fordP (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (primorial ⌊x⌋₊)).filter
    (fun a => Squarefree a ∧ ∀ p ∈ a.primeFactors, (p : ℝ) ≤ x)

open Classical in
/-- Ford's `H(x,y,z)`: the number of positive integers `m ≤ x` with a divisor `d`,
`y < d ≤ z`. -/
noncomputable def fordH (x y z : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun m => ∃ d : ℕ, d ∈ m.divisors ∧ y < (d : ℝ) ∧ (d : ℝ) ≤ z)).card

/-! ## The two assumed theorems of Ford -/

/-- **Ford's divisor-log sum** (assumed).  K. Ford, *Integers with a divisor in* `(y,2y]`,
§3: Lemmas 3.5 and 3.6 bound `T_k(y) = ∑_{a ∈ P(2y), ω(a) = k} L(a)/a`, and summing over `k`
with Stirling's formula (proof of the upper bound in (1.1)) gives
`∑_{a ∈ P(2y)} L(a)/a ≪ (log y)^{2-δ} (log log y)^{-3/2}` for large `y`. -/
def FordDivisorLogSum : Prop :=
  ∃ C y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
    ∑ a ∈ fordP (2 * y), divisorLogLength a / a ≤
      C * Real.log y ^ (2 - fordDelta) / Real.log (Real.log y) ^ ((3 : ℝ) / 2)

/-- **Ford's Corollary 2, lower half, with `c = 2`** (assumed).  K. Ford, *The distribution of
integers with a divisor in a given interval*, Ann. of Math. 168 (2008), Corollary 2: if
`1 ≤ y ≤ x/2` then `H(x,y,2y) ≫ x (log Y)^{-δ} (log log Y)^{-3/2}` with `Y = min(y, x/y) + 3`. -/
def FordCorollary2Lower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x y : ℝ, 1 ≤ y → y ≤ x / 2 →
    c * x / (Real.log (min y (x / y) + 3) ^ fordDelta *
      Real.log (Real.log (min y (x / y) + 3)) ^ ((3 : ℝ) / 2)) ≤ fordH x y (2 * y)

/-! ## The constant `δ` -/

theorem fordDelta_pos : 0 < fordDelta := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hk : Real.log (Real.log 2) < Real.log 2 - 1 := by
    rw [Real.log_lt_iff_lt_exp h2, Real.exp_sub, Real.exp_log two_pos, lt_div_iff₀ (Real.exp_pos 1)]
    nlinarith
  unfold fordDelta
  rw [sub_pos, div_lt_one h2]
  linarith

theorem fordDelta_lt_quarter : fordDelta < 1 / 4 := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have he : (0.48:ℝ) + 1 ≤ Real.exp 0.48 := Real.add_one_le_exp _
  have hk : -0.48 < Real.log (Real.log 2) := by
    rw [Real.lt_log_iff_exp_lt h2, Real.exp_neg]
    have : (Real.exp 0.48)⁻¹ ≤ (1.48 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have : (1.48 : ℝ)⁻¹ < 0.6931471803 := by norm_num
    linarith
  unfold fordDelta
  have : 3 / 4 < (1 + Real.log (Real.log 2)) / Real.log 2 := by
    rw [lt_div_iff₀ h2]; linarith
  linarith

theorem fordDelta_lt_one : fordDelta < 1 := by linarith [fordDelta_lt_quarter]

end Erdos450DivisorWindows
