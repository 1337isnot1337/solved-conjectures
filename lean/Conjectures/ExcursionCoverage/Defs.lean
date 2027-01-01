import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic

/-! # Longest excursions of the simple random walk: definitions

The paths, the ranked list of pieces at time `n`, and the numerical rate `ρ(x)` of the written
proof `results/csaki-erdos-revesz-excursion-coverage/PROOF.md`, Section 1. -/

open MeasureTheory Set

namespace ExcursionCoverage

/-- The position `S_n` of the walk with steps `x 0, x 1, …`. -/
def S (x : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, x i

/-- The return times `t_1 < ⋯ < t_p` to zero in `(0, n]`. -/
def zeros (x : ℕ → ℤ) (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun t => S x t = 0

/-- The last time `m ≤ n` with `S_m = 0`. -/
def last (x : ℕ → ℤ) (n : ℕ) : ℕ := Nat.findGreatest (fun m => S x m = 0) n

/-- The lengths `t_i - t_{i-1}` of the completed pieces up to time `n`. -/
def comp (x : ℕ → ℤ) (n : ℕ) : Multiset ℕ := (zeros x n).val.map fun t => t - last x (t - 1)

/-- All piece lengths at time `n`: the completed ones, and the final piece `n - t_p`. -/
def pieces (x : ℕ → ℤ) (n : ℕ) : Multiset ℕ := (n - last x n) ::ₘ comp x n

/-- The `i`th largest piece length at time `n` (`i ≥ 1`), with multiplicity, padded by zeros. -/
def L (x : ℕ → ℤ) (i n : ℕ) : ℕ := ((pieces x n).sort (· ≥ ·)).getD (i - 1) 0

/-- The total length `H_k(n)` of the `k` longest pieces at time `n`. -/
def H (x : ℕ → ℤ) (k n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 k, L x i n

/-- The uncovered length `R_k(n) = n - H_k(n)`. -/
def R (x : ℕ → ℤ) (k n : ℕ) : ℝ := n - H x k n

/-- `F(t) = ∫₀¹ exp(-t/u²) du`. -/
noncomputable def F (t : ℝ) : ℝ := ∫ u in Ioo (0 : ℝ) 1, Real.exp (-t / u ^ 2)

/-- `B(s) = ∫₁^∞ (exp(s/v²) - 1) dv`. -/
noncomputable def B (s : ℝ) : ℝ := ∫ v in Ioi (1 : ℝ), (Real.exp (s / v ^ 2) - 1)

/-- The quotient whose minimum over `0 < s < β` is `ρ(x)`. -/
noncomputable def mx (x s : ℝ) : ℝ := F (x / (1 - x) * s) / (1 - B s)

/-- `ρ(x)`, the infimum (shown to be a minimum) of `mx x` over `s > 0` with `B(s) < 1`. -/
noncomputable def rho (x : ℝ) : ℝ := sInf (mx x '' {s | 0 < s ∧ B s < 1})

/-- `I(x) = -log ρ(x)`. -/
noncomputable def rate (x : ℝ) : ℝ := -Real.log (rho x)

/-- `w_k(x) = k^{-1/2} exp(-k I(x))`. -/
noncomputable def w (x : ℝ) (k : ℕ) : ℝ := (√(k : ℝ))⁻¹ * Real.exp (-(k * rate x))

/-- The indices `⌊k log n⌋` of the log-time cells in which the count `f` takes the value `k`. -/
def cells (f : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {i | ∃ n : ℕ, 1 ≤ n ∧ f n = k ∧ ⌊(k : ℝ) * Real.log n⌋₊ = i}

/-- `N_k`, the number of occupied cells of rank `k`, possibly infinite. -/
noncomputable def N (f : ℕ → ℕ) (k : ℕ) : ℕ∞ := (cells f k).encard

/-- `X` is a sequence of independent fair signs, the steps of a simple symmetric random walk. -/
structure IsFairWalk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℤ) : Prop where
  measurable : ∀ i, Measurable (X i)
  indep : ProbabilityTheory.iIndepFun X P
  up : ∀ i, P {ω | X i ω = 1} = 1 / 2
  down : ∀ i, P {ω | X i ω = -1} = 1 / 2

end ExcursionCoverage
