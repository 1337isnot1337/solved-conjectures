# Lean formalization of the Erdős 312 partial bounds

**Status: partial.** The headline bounds are proved in Lean only conditionally on analytic estimates of the note, which are not formalized. The estimates are four named propositions passed as explicit hypotheses: `FrequencyMainEstimate`, `PrimeSubsumClaim`, `HeavyPrimeCount` and `CubeSubsumClaim`. Their written proofs use a Fourier comparison with a normal law, determinant packing of residues, and a curve count with Hilbert-function and Riemann–Roch inputs. The finite combinatorics, the elementary arithmetic and the deductions from these propositions are proved. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Lean source (root module)](../../lean/Conjectures/Erdos312UnitFractions.lean) · [submodules](../../lean/Conjectures/Erdos312UnitFractions/)

## Definitions

A finite multiset of positive integers is a `Multiset ℕ` with every member positive. Submultisets respect multiplicities (`S ≤ A`).

* `mass A` is $`M(A)=\sum_{n\in A}1/n`$.
* `best A` is the largest $`M(S)`$ with $`S\le A`$ and $`M(S)\le 1`$, and `gap A` is $`\Delta(A)`$, equal to 1 minus `best A`.
* `primeDivisorCount A L` is $`P_A(L)`$, the number of distinct primes below $`e^L`$ that divide some member of $`A`$.
* `Compressed R` means that no value $`n`$ occurs $`p`$ or more times for a prime $`p\mid n`$.
* `compositePart`, `primePart x`, `heavySet x` and `heavyPart x` are the sums in displays (1) and (2) of the reduction note. `heavySet x R` is the set of primes with $`m_p/p>(\log p)/x`$.
* `cubeCut x` is $`x^{1/3}(\log x)^8`$, and `centredResidue p z` is $`r_p(z)=z-p\lfloor z/p+1/2\rfloor`$.
* `Erdos312` says that there are $`c>0`$ and $`K_0`$ with $`\Delta(A)\lt e^{-cK}`$ whenever $`M(A)>K\ge K_0`$. `Erdos312AllK` is the same statement for all $`K>1`$, and `Erdos312Primes` restricts it to multisets of primes. The source asks the question only for multisets with sufficiently many terms, depending on $`K`$. This is `Erdos312Source`, and `erdos312_iff_source` shows that it is equivalent.

## Hypotheses: claims of the note

| Lean name | Written statement |
| --- | --- |
| `FrequencyMainEstimate` | [Main estimate (1)](frequency-count.md#main-estimate) |
| `PrimeSubsumClaim` | [Sections 1–3 of the improved bound](prime-spectrum.md#2-a-subsum-using-several-scales): for large $`x`$, at least $`C(x/\log x)^2`$ primes $`p\ge x^{7/4}`$ with at least $`p/s`$ copies, where $`s=Ax/\log x`$ for an absolute constant $`A\ge1`$, give a subsum in $`(1-e^{-x},1)`$ |
| `HeavyPrimeCount` | [Heavy-prime display (2)](heavy-primes.md#a-uniform-estimate-for-the-heavy-primes) |
| `CubeSubsumClaim` | [Section 1 of the cube-root note](cube-threshold.md#1-a-subsum-on-large-primes): at least $`C_0x`$ primes $`p\ge e^L`$ with at least $`p/L`$ copies give a subsum in $`(1-e^{-x},1)`$ |
| `PackingMeasureBound` | [Packing display (2)](prime-spectrum.md#1-packing-almost-simultaneous-residues). It is recorded for reference and used by no theorem here. |
| `CurveSieveEstimate` | [Curve estimate (1)](curve-sieve.md#statement). It is recorded for reference and used by no theorem here. |

The subsum propositions use vectors of copy counts $`c_p\le m_p`$ (`HasCloseSubsum`). Their hypotheses include $`p\lt e^x`$ and $`m_p\lt p`$. Both hold for the compressed remainder to which the note applies them, so the stated propositions are, if anything, weaker than the written claims. All constants are existentially quantified and absolute, as in the note. `PackingMeasureBound` and `CurveSieveEstimate` are inputs to the proofs of `PrimeSubsumClaim` and `CubeSubsumClaim`. Those implications are not formalized.

The published results cited inside these proofs are the Mertens and Chebyshev estimates and Rankin's bound in the main estimate, Eliahou's form of Macaulay's theorem, Simon and Strooker's Corollary 1.5, and the facts about curves (Riemann–Roch and the degree of the canonical divisor) in the curve estimate. They appear only inside the proofs of the hypotheses above, so none enters a Lean statement separately. The Croot–Mao–Yip theorem is cited only for comparison.

## Proved without hypotheses

* `gap_le_half`: if $`M(A)>1`$ then $`\Delta(A)\le 1/2`$, which is the bounded-threshold step. `gap_le_one_sub_mass` gives $`\Delta(A)\le 1-M(A)`$ when $`M(A)\le1`$, from the source screen.
* `compress_step` and `exists_compression`: compression moves preserve mass, lower the number of terms and lift subsums, and every multiset compresses. `exists_remainder` removes an optimal subsum, leaving $`1/n>\Delta(A)`$ for every remaining $`n`$. `compressed_remainder` gives the full setup: members in $`[2,e^x)`$ divide original members, $`M(A)\le 1+M(R)`$, and no subsum lies in $`(1-e^{-x},1]`$ when $`x\ge\log(1/\Delta(A))`$.
* `prime_mass_ne_one`: a multiset of primes in which each prime $`p`$ occurs fewer than $`p`$ times has no subsum equal to 1. For Kovač's example, `kovac_gap` gives a gap of at least the reciprocal primorial, `kovac_mass_ge` a mass of at least half the number of primes up to $`z`$, and `kovac_mass_unbounded` an unbounded mass. The asymptotic $`z/\log z`$ needs the prime number theorem and is not formalized.
* `card_large_prime_divisors`: the number of distinct primes $`p\ge e^L`$ dividing $`q\ge1`$, times $`L`$, is at most $`\log q`$. `factorial_card_primeFactors_le` says that an integer with $`k`$ distinct prime factors is at least $`(k+1)!`$. `eq_of_dvd_primes` says that integers congruent modulo primes whose product exceeds their distance are equal.
* `cofactor_constraints`: display (5) of the reduction note.
* `mixture_normSq_le` and `single_normSq_le`: the squared-modulus bounds for a mixture of scales and for a single activated factor, used in the Fourier estimates.

## Deductions from the hypotheses

**Lean excerpt**

```lean
theorem erdos312_iff_allK : Erdos312 ↔ Erdos312AllK
theorem erdos312_iff_primes (hF : FrequencyMainEstimate) : Erdos312 ↔ Erdos312Primes
theorem composite_rate (hF : FrequencyMainEstimate) :
    ∃ c > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ A : Multiset ℕ,
      (∀ n ∈ A, 2 ≤ n ∧ ¬ n.Prime ∧ A.count n ≤ n.minFac) →
      K < mass A → gap A < Real.exp (-c * K)
theorem prime_spectrum_bound (hF : FrequencyMainEstimate) (hP : PrimeSubsumClaim) :
    ∃ c > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → K < mass A →
      gap A ≤ Real.exp (-c * Real.sqrt K * Real.log K)
theorem cube_threshold_bound (hF : FrequencyMainEstimate) (hH : HeavyPrimeCount)
    (hQ : CubeSubsumClaim) :
    ∃ c > 0, ∃ K₀ : ℝ, ∀ K ≥ K₀, ∀ A : Multiset ℕ, (∀ n ∈ A, 0 < n) → K < mass A →
      (primeDivisorCount A (cubeCut K) : ℝ) ≤ K / 2 → gap A < Real.exp (-c * K)
```

* `erdos312_iff_allK` is unconditional. It shows that the form for large $`K`$ and the form for all $`K>1`$ are equivalent, by reducing the constant.
* `mass_le_heavyPart` is display (2) of the reduction note. For $`x\ge\max(x_0,\log(1/\Delta))`$ there is a compressed remainder with $`M(A)\le 1+Cx+\sum_{p\ \mathrm{heavy}}m_p/p`$.
* `erdos312_iff_primes`: the full question is equivalent to its prime restriction. Together with `composite_rate`, this covers claim 1 of the README.
* `composite_rate`: the conjectured rate holds for composite denominators whose multiplicity is at most the least prime factor, before compression.
* `heavy_card_total` gives $`\#\mathcal H\le C(x/\log x)^2`$. `prime_spectrum_mass` gives $`M(A)\le C(x/\log x)^2`$ with $`x=\max(x_0,\log(1/\Delta(A)))`$.
* `prime_spectrum_bound` is the headline result, display (1) of the improved bound and claim 2 of the README.
* `heavy_primes_mass` is heavy-prime Theorem (1): $`M(A)\le P_A(L)+C(x+x^2/L^2)`$ for every $`L>0`$. `heavy_primes_bound` is its corollary: $`\Delta(A)\le\exp(-c\min(K,L\sqrt K))`$ when $`K=M(A)`$ is large and $`P_A(L)\le K/2`$. These are the consequences in claim 3 of the README. The heavy-prime count stated in that claim is the hypothesis `HeavyPrimeCount` and is not proved. `heavy_primes_sqrt` is the case $`P_A(\sqrt K)\le K/2`$ with the linear exponent, and `heavy_log_sum` is the product bound $`\sum_{p\in\mathcal H}\log p\le Cx^2/\log x`$. `many_small_primes_sqrt` and `many_small_primes_cube` are the remarks that a sequence violating every linear exponent has at least $`(1-\delta)K`$ distinct prime divisors below $`e^{\varepsilon\sqrt K}`$, or below $`\exp(K^{1/3}(\log K)^8)`$, under the same hypotheses.
* `cube_threshold_mass` is cube-root Theorem (1): $`M(A)\le P_A(x^{1/3}(\log x)^8)+Cx`$. `cube_threshold_bound` is claim 4 of the README. Multiplicities and composite denominators are unrestricted in both.

The thresholds $`x_0`$ and $`K_0`$ are existential. The inequalities needed for large $`x`$, such as $`(\log x)^2\le x^{1/4}`$, $`16\log x\le x^{1/3}(\log x)^8\le x`$ and $`x\le L^3`$, are proved from Mathlib's asymptotics.

## Not covered

* Proofs of the six propositions above, including the weighted frequency test (3), the Fourier integrals, the rank and volume bounds, the Hilbert-function and interpolation steps, the genus bound (6) and the integral determinant (7).
* The implications from `PackingMeasureBound` to `PrimeSubsumClaim` and from `CurveSieveEstimate` to `CubeSubsumClaim`.
* The finite Python checks (`verify.py`, `check_heavy.py`, `check_curve_sieve.py`), which are not replayed.

Build with `lake build Conjectures.Erdos312UnitFractions` from the `lean` directory.
