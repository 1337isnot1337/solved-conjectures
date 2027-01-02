import Conjectures.Erdos312UnitFractions.Compression
import Conjectures.Erdos312UnitFractions.Elementary
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for Erdős–Graham problem 312

The target question, the prime-divisor count `P_A(L)`, and the analytic estimates of
`results/erdos-312-unit-fractions` stated as propositions. The analytic estimates are claims
of the written note itself (Fourier comparison, determinant packing, curve counting); they are
not proved here and enter the deductions only as explicit named hypotheses.
-/

namespace Erdos312UnitFractions

open Real Finset

/-- Erdős–Graham problem 312 in the form used by the note: there are `c > 0` and `K₀` such
that every finite multiset of positive integers with `M(A) > K ≥ K₀` has `Δ(A) < e^{-cK}`. -/
def Erdos312 : Prop :=
  ∃ c > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) →
    K < mass A → gap A < Real.exp (-c * K)

/-- The same question for every threshold `K > 1` (the problem page also lets `A` be large in terms of `K`; see `erdos312_iff_source`). -/
def Erdos312AllK : Prop :=
  ∃ c > 0, ∀ K > 1, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) →
    K < mass A → gap A < Real.exp (-c * K)

/-- The restriction of `Erdos312` to multisets of primes. -/
def Erdos312Primes : Prop :=
  ∃ c > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ A : Multiset ℕ, (∀ n ∈ A, n.Prime) →
    K < mass A → gap A < Real.exp (-c * K)

/-- `P_A(L)`: the number of distinct primes below `e^L` dividing at least one member of `A`. -/
noncomputable def primeDivisorCount (A : Multiset ℕ) (L : ℝ) : ℕ :=
  ((A.toFinset.biUnion Nat.primeFactors).filter fun p : ℕ => (p : ℝ) < Real.exp L).card

/-- Mass carried by the non-prime members of the support (multiplicities included). -/
noncomputable def compositePart (R : Multiset ℕ) : ℝ :=
  ∑ n ∈ R.toFinset.filter (fun n => ¬ n.Prime), (R.count n : ℝ) * ((n : ℝ))⁻¹

/-- `∑_p min(m_p / p, (log p)/x)` over the primes of the support. -/
noncomputable def primePart (x : ℝ) (R : Multiset ℕ) : ℝ :=
  ∑ p ∈ R.toFinset.filter Nat.Prime, min ((R.count p : ℝ) * ((p : ℝ))⁻¹) (Real.log p / x)

/-- The heavy primes `{p : m_p / p > (log p)/x}` of the support. -/
noncomputable def heavySet (x : ℝ) (R : Multiset ℕ) : Finset ℕ :=
  (R.toFinset.filter Nat.Prime).filter fun p : ℕ => Real.log p / x < (R.count p : ℝ) * ((p : ℝ))⁻¹

/-- The mass `∑_{p heavy} m_p / p` of the heavy primes. -/
noncomputable def heavyPart (x : ℝ) (R : Multiset ℕ) : ℝ :=
  ∑ p ∈ heavySet x R, (R.count p : ℝ) * ((p : ℝ))⁻¹

/-- The subsum `∑_{p ∈ P} c_p / p` that uses `c_p` copies of `p`. -/
noncomputable def vecSum (P : Finset ℕ) (c : ℕ → ℕ) : ℝ :=
  ∑ p ∈ P, (c p : ℝ) * ((p : ℝ))⁻¹

/-- Some subsum, using at most `m_p` copies of each `p ∈ P`, lies strictly between
`1 - e^{-x}` and `1`. -/
def HasCloseSubsum (x : ℝ) (P : Finset ℕ) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ p ∈ P, c p ≤ m p) ∧ 1 - Real.exp (-x) < vecSum P c ∧ vecSum P c < 1

/-! ### The analytic estimates of the note (claims, not proved here) -/

/-- **Main estimate (1) of `frequency-count.md`.** For large `x` and `N = e^x`, a multiset
with support in `[2, N)` and multiplicities `1 ≤ m_n ≤ P⁻(n)` that has no subsum in
`(1 - 1/N, 1]` satisfies
`∑_{n composite} m_n/n + ∑_p min(m_p/p, (log p)/x) ≤ C x` with an absolute `C`. -/
def FrequencyMainEstimate : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ R : Multiset ℕ,
    (∀ n ∈ R, 2 ≤ n ∧ (n : ℝ) < Real.exp x ∧ R.count n ≤ n.minFac) →
    (∀ S ≤ R, ¬ (1 - Real.exp (-x) < mass S ∧ mass S ≤ 1)) →
    compositePart R + primePart x R ≤ C * x

/-- **Sections 1–3 of `prime-spectrum.md`.** With `D = x / log x`, `s = A D` and absolute
constants `A ≥ 1`, `C = C₀ A`: for large `x`, any `T ≥ C D²` distinct primes
`p ≥ x^{7/4}`, each available at least `p / s` times, have a subsum in `(1 - e^{-x}, 1)`.
(The hypotheses `p < e^x` and `m_p < p` hold wherever the claim is applied.) -/
def PrimeSubsumClaim : Prop :=
  ∃ A C x₀ : ℝ, 1 ≤ A ∧ ∀ x ≥ x₀, ∀ (P : Finset ℕ) (m : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ x ^ (7 / 4 : ℝ) ≤ p ∧ (p : ℝ) < Real.exp x ∧ m p < p ∧
      (p : ℝ) / (A * (x / Real.log x)) ≤ m p) →
    C * (x / Real.log x) ^ 2 ≤ P.card → HasCloseSubsum x P m

/-- **Display (2) of `heavy-primes.md`.** For `16 log x ≤ L ≤ x` and large `x`, a family of
distinct heavy primes (`m_p / p > (log p)/x`) with `log p ≥ L` and no subsum in
`(1 - e^{-x}, 1)` has at most `C (x/L)²` members. (The hypotheses `p < e^x` and `m_p < p`
hold for the compressed remainder to which the note applies it.) -/
def HeavyPrimeCount : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ L : ℝ, 16 * Real.log x ≤ L → L ≤ x →
    ∀ (P : Finset ℕ) (m : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ L ≤ Real.log p ∧ (p : ℝ) < Real.exp x ∧ m p < p ∧
      Real.log p / x < (m p : ℝ) * ((p : ℝ))⁻¹) →
    ¬ HasCloseSubsum x P m → (P.card : ℝ) ≤ C * (x / L) ^ 2

/-- The cube-root cutoff `L = x^{1/3} (log x)^8`. -/
noncomputable def cubeCut (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ) * Real.log x ^ 8

/-- **Section 1 of `cube-threshold.md`.** For large `x` and `L = x^{1/3}(log x)^8`, any
`T ≥ C₀ x` distinct primes `p ≥ e^L`, each available at least `p / L` times, have a subsum
in `(1 - e^{-x}, 1)`. (The hypotheses `p < e^x` and `m_p < p` hold wherever it is applied.) -/
def CubeSubsumClaim : Prop :=
  ∃ C₀ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : Finset ℕ) (m : ℕ → ℕ),
    (∀ p ∈ P, p.Prime ∧ Real.exp (cubeCut x) ≤ p ∧ (p : ℝ) < Real.exp x ∧ m p < p ∧
      (p : ℝ) / cubeCut x ≤ m p) →
    C₀ * x ≤ P.card → HasCloseSubsum x P m

/-- The centred residue `r_p(z) = z - p ⌊z/p + 1/2⌋`. -/
noncomputable def centredResidue (p : ℕ) (z : ℝ) : ℝ := z - p * ⌊z / p + 1 / 2⌋

/-- **Display (2) of `prime-spectrum.md`** (packing of almost simultaneous residues), recorded
for reference: with `D = x/log x`, `s = A D`, the set of `0 ≤ z ≤ N³` at which at least half
of `T ≥ C₀ A D²` primes `p ≥ x^{7/4}` have `|r_p(z)| ≤ H` has measure at most
`4 s exp(C₁ D log(2 + H/s))` for `s ≤ H ≤ 2 B x`. -/
def PackingMeasureBound : Prop :=
  ∃ C₀ C₁ : ℝ, ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ x ^ (7 / 4 : ℝ) ≤ p) →
    C₀ * A * (x / Real.log x) ^ 2 ≤ P.card →
    ∀ H : ℝ, A * (x / Real.log x) ≤ H → H ≤ 2 * B * x →
    MeasureTheory.volume {z : ℝ | 0 ≤ z ∧ z ≤ Real.exp (3 * x) ∧
        (P.card : ℝ) / 2 ≤ (P.filter fun p : ℕ => |centredResidue p z| ≤ H).card} ≤
      ENNReal.ofReal (4 * (A * (x / Real.log x)) *
        Real.exp (C₁ * (x / Real.log x) * Real.log (2 + H / (A * (x / Real.log x)))))

/-- **Display (1) of `curve-sieve.md`**, recorded for reference: with `u = log x`,
`L = x^{1/3} u^8`, `D = x/L`, `k = ⌈√D⌉`, and `x ≤ T ≤ x²` distinct primes `p ≥ e^L`, the
number of integers `0 ≤ n ≤ e^{3x}` with `|r_p(n)| ≤ x²` for at least `(1 - 1/(4k)) T` of
the primes is at most `exp(C k u)`. -/
def CurveSieveEstimate : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ Real.exp (cubeCut x) ≤ p) → x ≤ P.card → (P.card : ℝ) ≤ x ^ 2 →
    (((Finset.range (⌊Real.exp (3 * x)⌋₊ + 1)).filter fun n : ℕ =>
        (1 - 1 / (4 * (⌈Real.sqrt (x / cubeCut x)⌉₊ : ℝ))) * P.card ≤
          (P.filter fun p : ℕ => |centredResidue p n| ≤ x ^ 2).card).card : ℝ) ≤
      Real.exp (C * ⌈Real.sqrt (x / cubeCut x)⌉₊ * Real.log x)

end Erdos312UnitFractions
