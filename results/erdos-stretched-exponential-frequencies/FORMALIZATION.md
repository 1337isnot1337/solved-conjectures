# Lean formalization of the Gaussian limit for stretched exponential frequencies

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3777) with Claude Opus 5.6.

The Lean development proves the theorem of the [written proof](PROOF.md) in full, together with its consequences for the integer parts and the remarks on the other printed normalizations. No published theorem is assumed. All names below are in the namespace `ErdosStretchedExponentialFrequencies`.

## The limit theorem

Let $`c>1`$, $`\alpha>0`$ and $`A,C\ge0`$. Let $`m_k`$ be integers with $`|m_k-c^{k^\alpha}|\le Ck^A`$ for every $`k\ge1`$, let $`\theta_k`$ be arbitrary real phases, and let $`B\subseteq[0,1)`$ be a Borel set of positive Lebesgue measure.

`gaussian_limit` states that, for $`x`$ with normalized Lebesgue measure on $`B`$,

```math
\sqrt{\frac2N}\sum_{k=1}^N\cos(2\pi m_kx+\theta_k)
\ \Longrightarrow\ \mathcal N(0,1).
```

Convergence is Mathlib's `TendstoInDistribution`, the weak convergence of the laws. The measure on $`B`$ is the conditional measure `volume[|B]`, and the limit is `gaussianReal 0 1`.

**Lean excerpt**

```lean
theorem gaussian_limit (hc : 1 < c) (hα : 0 < α) (hA : 0 ≤ A) (hC : 0 ≤ C) (m : ℕ → ℤ)
    (hm : ∀ k : ℕ, 1 ≤ k → |(m k : ℝ) - c ^ ((k : ℝ) ^ α)| ≤ C * (k : ℝ) ^ A) (θ : ℕ → ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hsub : B ⊆ Set.Ico 0 1) (hpos : 0 < volume B) :
    haveI := isProbabilityMeasure_cond hsub hpos
    TendstoInDistribution
      (fun (N : ℕ) (x : ℝ) => √(2 / N) * ∑ k ∈ Icc 1 N, Real.cos (2 * Real.pi * m k * x + θ k))
      atTop id (fun _ => volume[|B]) (gaussianReal 0 1)
```

`gaussian_limit_cdf` gives the same limit through distribution functions. For every real $`s`$, the proportion of $`x\in B`$ at which the normalized sum is at most $`s`$ tends to

```math
\frac1{\sqrt{2\pi}}\int_{-\infty}^s e^{-y^2/2}\,dy .
```

## Integer parts and other normalizations

These statements hold for every $`c>1`$ and $`\alpha>0`$. Except for the norm on the full period, they hold on every Borel set $`B`$ as above.

* `floor_cosine_limit`: the cosine sum with frequencies $`\lfloor c^{k^\alpha}\rfloor`$, divided by $`\sqrt{N/2}`$, has limit $`\mathcal N(0,1)`$.
* `floor_cosine_sine_limit`: the sum of the cosines and sines with these frequencies, divided by $`\sqrt N`$, has limit $`\mathcal N(0,1)`$.
* `unit_cosine_limit`: for the general frequencies and phases of the main theorem, the cosine sum divided by $`\sqrt N`$ has limit $`\mathcal N(0,1/2)`$, where the second parameter is the variance.
* `floor_cosine_sine_norm`: the unscaled sum of the cosines and sines has squared norm $`N+O(1)`$ on the full period. The bound may depend on $`c`$ and $`\alpha`$.
* `floor_cosine_sine_mean_square`: with divisor $`N/\sqrt2`$ this sum tends to zero in mean square.

## The arithmetic estimates

Put $`b=\min(\alpha,1)`$. The tail starts at an index $`k_0`$ that depends on $`c,\alpha,A,C`$ alone, by `exists_tailGap`. From there on the frequencies are positive and strictly increasing, and consecutive logarithms differ by at least $`c_0k^{b-1}`$.

* `pair_bound` is estimate (1) of the written proof. For each $`\varepsilon>0`$ there is a constant $`K`$, depending on $`c,\alpha,A,C,\varepsilon`$, such that at most $`KN^\varepsilon`$ pairs $`k_0\le\ell\lt k\le N`$ satisfy $`m_k=D+\sigma m_\ell`$, for every $`D>0`$, every sign $`\sigma`$ and every $`N\ge1`$.
* `interval_count` bounds the number of tail frequencies through index $`N`$ in an interval $`[T,3T]`$ by $`1+c_0^{-1}N^{1-b}\log3`$, and `dyadic_growth` deduces Murai's growth condition (3).
* `relations_count` bounds the signed quadruples with sum zero and distinct magnitudes by $`O(N^{2-b+\varepsilon})`$, and `signed_relations_littleO` deduces Murai's condition (5) at every frequency cutoff.

## How the proof differs from the written one

The pair estimate follows the written argument: the two rescalings, the determinant method of Bombieri and Pila, and the limiting graphs that satisfy no polynomial relation. The required form of the determinant method is proved in the development.

The written proof then applies Murai's central limit theorem. The Lean proof replaces that citation by a direct argument for these frequencies. It cuts the indices into a fixed number of long blocks separated by short gaps. Across a gap the frequencies grow by more than any fixed power of $`N`$, so each block contributes its variance almost independently of the earlier ones. The count of signed relations bounds the fourth moment of a block. Lévy's continuity theorem from Mathlib completes the proof. Murai's theorem for general frequency sets is not formalized.

Erdős's separate question about signed representations of every order is outside the written theorem and is not treated here.

## Source files

* [Main theorems](../../lean/Conjectures/ErdosStretchedExponentialFrequencies.lean)
* [Determinants on short intervals](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Determinant.lean)
* [Lattice points close to a graph](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Cell.lean)
* [Rescaled graphs and their limits](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Curves.lean)
* [Occupancy of short cells](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Cells.lean)
* [Pair estimate](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Pairs.lean)
* [Signed relations and moments](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Moments.lean)
* [Growth and four-term conditions](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Counts.lean)
* [One block of the characteristic function](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Blocks.lean)
* [Limit against smooth weights](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Limit.lean)
* [Second moment on the full period](../../lean/Conjectures/ErdosStretchedExponentialFrequencies/Variance.lean)
