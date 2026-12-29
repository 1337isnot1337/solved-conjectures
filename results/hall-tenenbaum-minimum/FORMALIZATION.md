# Lean formalization of the mean minimum of shifted divisor functions

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [the Lean proof](https://github.com/1337isnot1337/solved-conjectures/pull/3872) with Claude Opus 5.6.
OpenAI Codex developed the [written proof](REVIEW.md) in Cinna Davis’s research project.

The module `Conjectures.HallTenenbaumMinimum` formalizes the [proof](PROOF.md) and the
[comparison theorem](SIEVE.md) without unproved hypotheses. Every statement below is proved,
and its axioms are only `propext`, `Classical.choice` and `Quot.sound`. The classical inputs
are proved too: the Mertens estimates, the grouped Bonferroni sieve, the Chinese remainder
counts and the Stirling point-mass bounds.

[Lean source](../../lean/Conjectures/HallTenenbaumMinimum.lean) ·
[Submodules](../../lean/Conjectures/HallTenenbaumMinimum)

## The conjecture

`HallTenenbaumMinimum.hall_tenenbaum_conjecture k hk` states that for every $`k\ge1`$ there are
$`c,C>0`$ and $`x_0`$ such that for all real $`x\ge x_0`$

```math
c\,x(\log x)^{k(2^{1/k}-1)}(\log\log x)^{-(k-1)/2}
\le\sum_{1\le n\le x}\min_{0\le j\lt k}\tau(n+j)
\le C\,x(\log x)^{k(2^{1/k}-1)}(\log\log x)^{-(k-1)/2}.
```

Here $`\tau(m)`$ is `m.divisors.card`, the minimum is `(range k).inf'`, the sum runs over
`Icc 1 ⌊x⌋₊` and the powers are real powers. The two halves are `hall_tenenbaum_lower` and
`hall_tenenbaum_upper`; `gammaK k` is the exponent $`k(2^{1/k}-1)`$.

`two_consecutive` is the example of the landing page: $`\sum_{n\le x}\min(\tau(n),\tau(n+1))`$
lies between constant multiples of $`x(\log x)^{2\sqrt2-2}/\sqrt{\log\log x}`$.

`blockMin_upper k hk` is the upper bound in the exact form of the prove2me statement of this
target, with a copy `blockMin` of its definition:

**Lean excerpt**

```lean
∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
  (∑ n ∈ Finset.Icc 1 x, (blockMin k n hk : ℝ)) ≤
    C * x * Real.log x ^ ((k : ℝ) * ((2 : ℝ) ^ (1 / (k : ℝ)) - 1)) /
      Real.log (Real.log x) ^ (((k : ℝ) - 1) / 2)
```

The constants in `hall_tenenbaum_conjecture` can depend on the fixed positive block length $k$.
A leading constant and estimates uniform in growing $k$ remain outside the theorem.

## The general theorem of the proof

For $x>1$ and positive $`\delta`$, the interval condition $`x^\delta\le y\le x`$ has solutions
exactly when $`0\lt\delta\le1`$.
For $`\delta>1`$ the lower endpoint exceeds $x$. This also applies to `comparison_theorem`.

`MultData f b B` says that each `f i : ArithmeticFunction ℝ` is multiplicative, $`b_i>1`$,
$`f_i(p)=b_i`$ and $`1\le f_i(p^\nu)\le B(\nu+1)^B`$ for all primes $p$ and $`\nu\ge1`$. The
shifts are an injective `h : ι → ℤ`, and the summand at $n$ is evaluated at
`((n : ℤ) + h i).toNat`, which is $`n+h_i`$ for the integers concerned. The sum over
`Ioc ⌊x⌋₊ ⌊x + y⌋₊` is the sum over the integers $`x\lt n\le x+y`$.

`minimum_theorem` is Theorem (3) of the proof. For $`\delta>0`$ and any $`u>0`$ solving
equation (2) for $`a_i=\log b_i`$ (`tiltSum`), there are $`c,C>0`$ and $`x_0`$ with, for all
$`x\ge x_0`$ and $`x^\delta\le y\le x`$,

```math
c\,y(\log x)^\gamma(\log\log x)^{-(s-1)/2}
\le\sum_{x\lt n\le x+y}\min_i f_i(n+h_i)
\le C\,y(\log x)^\gamma(\log\log x)^{-(s-1)/2},
```

where $`s`$ is the number of $i$ with $`a_i\lt u`$ (`active`) and $`\gamma`$ is `gammaExp`.
`exists_unique_tilt` shows that (2) has exactly one positive solution.
`tau_powers_theorem` is the case $`f_i=\tau^{c_i}`$ with $`c_i>0`$, using `tauPow`, and
`all_tau_theorem` is the case of $k$ copies of $`\tau`$, with $`s=k`$ and
$`\gamma=k(2^{1/k}-1)`$ (`tilt_tau`).

The evaluation of the expectation is `tilt_identity` (the identity (5), term by term),
`tilt_identity_mean` (the identity (5) for the expectations),
`mean_exp_min_upper`, `mean_exp_min_lower` and `mean_exp_min_bounds`. The point-mass
estimates are `pmass_le` and `pmass_ge`.

## The comparison theorem

`TestFunction F D` says that $F$ is nonnegative and nondecreasing in each coordinate and
satisfies $`F(2v)\le DF(v)`$, on vectors with coordinates at least $1$.
Thus $`F:[1,\infty)^k\to[0,\infty)`$. If $`D\lt1`$, the inequalities
$`0\le F(v)\le F(2v)\le D F(v)`$ force $F$ to vanish on this domain.

`poissonMean (fun _ => L) G` is
$`\sum_m\prod_i e^{-L}L^{m_i}/m_i!\,G(m)`$, the expectation $`\mathbb E\,G(Z)`$ for independent Poisson
variables of mean $L$, and `powFn F b m` is $`F(b^m)`$. The series converges for every test
function and $`L\ge0`$ (`summable_powFn`).

`comparison_theorem hf hh hδ D` is (1) of the comparison: constants $`c,C>0`$ and $`x_0`$,
depending only on the data, such that for every `F` with `TestFunction F D`, every
$`x\ge x_0`$ and every $`x^\delta\le y\le x`$, the sum of
$`F(f_1(n+h_1),\ldots,f_k(n+h_k))`$ over $`x\lt n\le x+y`$ lies between $`cy`$ and $`Cy`$
times $`\mathbb E\,F(b^Z)`$ with $`L=\log\log x`$. It is assembled from `lower_comparison`
(Section 2) and `upper_comparison` (Sections 3 and 4), which take nonnegative shifts and any
interval $`(u,v]`$ of length at least $`x^\delta`$, with all shifted integers at most $`x^2`$
in the upper bound.

The statements of Section 1 are `growth_bound` (equation (2), for $`D\ge1`$),
`TestFunction.eq_zero_of_one`, `growth_powFn` (the bound
$`F(b^m)\le A\,F(\mathbf1)e^{C\sum m_i}`$ with $`A=2^\ell\ge D`$) and `crude_bound` (for nonzero
arguments $`N_i\le x^2`$ the summand is $`O_\varepsilon(x^\varepsilon)F(\mathbf1)`$). `sieve_estimate` is the sieve estimate (3): one
residue class modulo $`d\le x^{\delta/4}`$, sets `A p` of $`1\le\rho_p\le k`$ forbidden
residues at primes $`2k\lt p\le z`$ coprime to $d$, $`z^U\le x`$, and an interval of length at
least $`x^\delta`$. Its count lies between constant multiples of
$`((v-u)/d)\prod_p(1-\rho_p/p)`$. It follows from the grouped sieve `sieve_two_sided`.
`sieve_estimate_real` is the same estimate for the integers $`x\lt n\le x+y`$ with real
$`y\ge x^\delta`$, real $`2\le z\le x^{1/U}`$ and main term $`(y/d)\prod_p(1-\rho_p/p)`$.

## Differences from the written text

- The upper half of (1) does not use dyadic summation. The upper comparison is applied
  directly to $`(\sqrt x,x]`$, since it only needs the shifted integers to be at most
  $`x^2`$, and `crude_bound` bounds the integers up to $`\sqrt x`$ by $`O(x^{3/4})`$. The
  lower half uses the interval $`(x/2,x]`$.
- Any $`\delta>0`$ is allowed, and the doubling constant $D$ is any real number. The written
  restriction $`\delta\le1`$ is not needed, and $`D\ge1`$ is assumed only in `growth_bound`.
- In the sieve estimate the prescribed class is $`n\equiv a\pmod d`$, written
  `n % d = a % d`, and the forbidden classes at $p$ are a set of residues below $p$.

## Reused Lean

The module reuses `Erdos301Density.Sieve`, `Erdos301Density.Bonferroni` and
`Erdos301Density.Mertens` for the Mertens estimates and sieve products,
`Erdos450DivisorWindows.Sieve` and `ErdosHananiSignedCesaro.Cells` for divisor bounds, and
Mathlib's Stirling formula.
