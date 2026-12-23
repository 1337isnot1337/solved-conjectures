# Lean formalization of the Sagan–Swanson conjecture

The [Lean source](../../lean/Conjectures/SaganSwansonNormality.lean) proves [Conjecture 7.8 of Sagan and Swanson](https://arxiv.org/abs/2205.14078) for all four families, which is the full result of [PROOF.md](PROOF.md). The final statement is `SaganSwansonNormality.sagan_swanson_conjecture_7_8`. No hypothesis stands for a step of the written proof. The proof depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Statement

Let $`N_j`$ and $`K_j`$ be sequences of natural numbers that tend to infinity, with $`K_j/N_j\to\alpha`$ and $`0\lt\alpha\lt1`$. Then for each of the four polynomials

```math
S[N_j,K_j],\qquad c[N_j,K_j],\qquad S_B[N_j,K_j],\qquad c_B[N_j,K_j]
```

the distribution function of the coefficient distribution, centred by its own mean and divided by its own standard deviation, converges at every real $`x`$ to the standard normal distribution function.

**Lean excerpt**

```lean
theorem sagan_swanson_conjecture_7_8 (N K : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (_hK : Tendsto K atTop atTop)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hr : Tendsto (fun j => (K j : ℝ) / (N j : ℝ)) atTop (𝓝 α)) (x : ℝ) :
    Tendsto (fun j => standardizedCDF (qStirlingSecond (N j) (K j)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) ∧
    Tendsto (fun j => standardizedCDF (qStirlingFirst (N j) (K j)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) ∧
    Tendsto (fun j => standardizedCDF (qStirlingSecondB (N j) (K j)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal) ∧
    Tendsto (fun j => standardizedCDF (qStirlingFirstB (N j) (K j)) x) atTop
      (𝓝 (ProbabilityTheory.gaussianReal 0 1 (Set.Iic x)).toReal)
```

The hypothesis `_hK` belongs to the conjecture, but it follows from the others. The condition $`K_j\le N_j`$ is not assumed, because it holds for all large $`j`$.

## Definitions

- `qInteger a` is the polynomial $`[a]=1+q+\cdots+q^{a-1}`$ with real coefficients.
- `qStirlingSecond`, `qStirlingFirst`, `qStirlingSecondB` and `qStirlingFirstB` are defined by the recurrences below. At $`n=0`$ the value is 1 for $`k=0`$ and 0 otherwise, and for $`k=0`$ the term with $`k-1`$ is 0.

```math
\begin{aligned}
S[n,k]&=S[n-1,k-1]+[k]\,S[n-1,k],
\\ c[n,k]&=c[n-1,k-1]+[n-1]\,c[n-1,k],
\\ S_B[n,k]&=S_B[n-1,k-1]+[2k+1]\,S_B[n-1,k],
\\ c_B[n,k]&=c_B[n-1,k-1]+[2n-1]\,c_B[n-1,k].
\end{aligned}
```

- `mass P j` is the coefficient of $`q^j`$ in $`P`$ divided by $`P(1)`$. `mean P` and `variance P` are the mean and the variance of this distribution.
- `standardizedCDF P x` is the total mass of all $`j`$ for which $`j`$ minus the mean, divided by the square root of the variance, is at most $`x`$.
- The limit is the distribution function of Mathlib's Gaussian measure `ProbabilityTheory.gaussianReal 0 1`.

## Other theorems

- `four_normal_limits` is the statement of the repository's Prove2Me mission on this conjecture, word for word. It concerns the symmetric-function expressions `stirling 0` to `stirling 3` and includes the hypothesis `∀ j, K j ≤ N j`.
- `stirling_eq_recurrence` shows that for $`k\le n`$ these four expressions equal the polynomials defined by the recurrences. The separate identities of PROOF.md, Section 1, are `qStirlingFirst_eq_elementary`, `qStirlingFirstB_eq_elementary`, `qStirlingSecond_eq_homogeneous` and `qStirlingSecondB_eq_homogeneous`.
- `elementary_eq_esymm` and `homogeneous_eq_hsymm` identify the symmetric functions with Mathlib's `MvPolynomial.esymm` and `MvPolynomial.hsymm`.
- `common_theorem_elementary` and `common_theorem_complete` are the common theorem of PROOF.md, Section 1: the polynomial is nonzero for all large $`n`$, and its standardized coefficient distribution has the standard normal limit. The variables are $`[b],[d+b],\ldots,[d(L_n-1)+b]`$ with $`d,b\ge1`$. This is the written family $`a_j=dj+\beta`$, $`1\le j\le L_n`$, with $`b=d+\beta`$. The hypotheses are $`L_n/s_n\to\kappa`$ and $`m_n/s_n\to\rho`$ with $`\kappa,\rho>0`$, and $`\rho\lt\kappa`$ in the elementary case, for some scale $`s_n\to\infty`$; the written theorem has $`s_n=n`$.

## Proof

The proof uses the saddle parameter, the Fourier integral over one period, the expansion near the origin and the Gaussian bound away from it, as PROOF.md does. Two steps are different.

- PROOF.md computes the limits of the scaled covariances by Riemann sums. The Lean proof compares the Fourier integral, for each $`n`$, with the Gaussian integral that has the same quadratic coefficients. It needs only bounds for these coefficients. The saddle parameter comes from the intermediate value theorem, with explicit bounds that keep it away from the singularity.
- PROOF.md first proves a limit with an auxiliary centring and then passes to the actual mean and variance by uniform integrability. The Lean proof evaluates the integral at $`q=e^h`$ for real $`h`$, which gives the limit of the moment generating functions. `tendsto_cdf_of_tendsto_mgf` deduces the limits of all moments, and from them the limit after standardizing by the actual mean and variance.

No random variables are used. The Fourier formulas `esym_fourier` and `hsym_fourier` replace the conditional probability identity of Section 1.

## Coverage

The formalization covers the theorem of PROOF.md and all four specializations in its Section 7. It does not state the limiting constants $`A,B,D,V`$ of Section 2 or the asymptotic size of the variance, since the Lean proof does not need them. The uniform lattice local limit in [LOCAL-LIMIT.md](LOCAL-LIMIT.md) is a separate, stronger result and is not formalized. The boundary regimes $`k/n\to0`$ and $`k/n\to1`$ are outside both the written and the formal theorem.
