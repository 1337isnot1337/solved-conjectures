# Lean formalization of the rational approximation estimates

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4002](https://github.com/1337isnot1337/solved-conjectures/pull/4002).

Theorems 1 and 2, Lemma 3, the negative answer to Problem 9 of Erdős and Reddy and the other precise estimates in the [overview](README.md) are proved in Lean 4. The statements have no unproved hypotheses and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Main file: [ErdosReddyRational.lean](../../lean/Conjectures/ErdosReddyRational.lean), with the supporting files in [lean/Conjectures/ErdosReddyRational](../../lean/Conjectures/ErdosReddyRational). All names below are in the namespace `ErdosReddyRational`.

## Definitions

- `Admissible n P Q` · $`P`$ and $`Q`$ are complex polynomials of degree at most $`n`$ and $`Q`$ has no zero on $`[0,\infty)`$.
- `R n h` · the infimum over such pairs of the supremum of $`|h(x)-P(x)/Q(x)|`$ over $`x\ge0`$, with values in $`[0,\infty]`$.
- `HasOrderType F ρ σ` · for every $`\varepsilon>0`$ one has $`\log M_F(r)\le(\sigma+\varepsilon)r^\rho`$ for all large $`r`$ and $`\log M_F(r)\ge(\sigma-\varepsilon)r^\rho`$ for arbitrarily large $`r`$. Here `maxMod F r` is $`M_F(r)`$. The lemma `HasOrderType.limsup_eq` derives that the upper limit of $`r^{-\rho}\log M_F(r)`$ is $`\sigma`$.

An entire function is a map `F : ℂ → ℂ` with `Differentiable ℂ F`. It is real when its values on the real line have zero imaginary part. The function approximated on the ray is the real part of $`F(x)`$.

## Theorem 1 and Problem 9

- `theorem1` · for every $`\tau>0`$ and every positive $`\eta_n\to0`$ there is a real entire $`f`$ of order $`1/2`$ and type $`\tau`$ with $`f(0)=1`$, with $`f'(x)>0`$ for $`x\ge0`$ and with limit $`2`$, such that for all large $`n`$ each of $`R_n(1/f)`$, $`R_n(f)`$, $`R_n(1/(3-f))`$ and $`R_n(3-f)`$ is at least $`\eta_n`$.
- `theorem1_tendsto_zero` · these four errors tend to zero.
- `erdos_reddy_problem_nine` · for every $`\tau>0`$ one such $`f`$ satisfies, for each $`\varepsilon>0`$ and all $`n`$ large in terms of $`\varepsilon`$,

```math
R_n(1/f)\gt\exp\left(-\frac{n}{(\log n)^{1+\varepsilon}}\right).
```

- `not_erdos_reddy_problem_nine` · a counterexample to [Problem 9](https://www.renyi.hu/~p_erdos/1976-37.pdf#page=8) even among real entire functions that are positive on the ray and have a finite positive limit.
- `eq_const_of_bounded_ray` · an entire function bounded on $`[0,\infty)`$ with $`\log^+M_f(r)=o(\sqrt r)`$ is constant.

## Theorem 2

- `theorem2_upper` · let $`\rho>0`$, $`\alpha>0`$ and $`k\ge0`$. Suppose $`|f(z)|\le\exp(A(1+|z|^\rho))`$ for some $`A`$ and $`f(x)-L=O(x^{-\alpha})`$ on the ray. For $`k\ge1`$ suppose also that the $`k`$th derivative has one weak sign on a terminal ray. Then $`R_n(f)=O(n^{-k-\alpha/\rho})`$, and $`R_n(1/f)=O(n^{-k-\alpha/\rho})`$ if $`|f|`$ has a positive lower bound on $`[0,\infty)`$. The written theorem assumes $`\rho\ge1/2`$. The Lean proof does not need this.
- `theorem2_examples` · for all $`\rho\ge1/2`$, $`\alpha>0`$, $`k\ge0`$ and $`\tau>0`$ there is a single real entire $`F`$ of order $`\rho`$ and type $`\tau`$ with $`1\le F\le2`$ on the ray, $`F(x)-1\asymp x^{-\alpha}`$ and $`(-1)^j(F-1)^{(j)}(x)>0`$ for $`0\le j\le k`$ and $`x\ge0`$. Both $`R_n(F)`$ and $`R_n(1/F)`$ have exact order $`n^{-k-\alpha/\rho}`$ at every large degree. For $`k\ge1`$ also $`F(0)=2`$, and $`x^\alpha(F(x)-1)`$ has a positive limit.
- `theorem2_examples_increasing` · for $`k\ge1`$ there is a single $`f`$ of order $`\rho`$ and type $`\tau`$ with $`f(0)=1`$, with $`(-1)^{j-1}f^{(j)}(x)>0`$ for $`1\le j\le k`$ and $`x\ge0`$, and with $`x^\alpha(2-f(x))`$ tending to a positive limit. The errors of $`f`$, $`1/f`$, $`3-f`$ and $`1/(3-f)`$ all have exact order $`n^{-k-\alpha/\rho}`$, and $`(-1)^j(3-f)^{(j)}(x)>0`$ for $`0\le j\le k`$.
- `increasing_upper` and `increasing_sharp` · the increasing class of order $`1/2`$. A gap $`2-f(x)=O(x^{-\alpha})`$ gives $`R_n(1/f)=O(n^{-1-2\alpha})`$, and one member of the class with $`x^\alpha(2-f(x))`$ tending to a positive limit attains this order at every large degree. With $`\alpha=1`$ the order is $`n^{-3}`$.

## Lemma 3 and the other estimates

- `lemma3` · the local approximation estimate (10), with a constant depending only on $`k`$ and $`p`$.
- `gonchar_estimate` · the logarithmic integral estimate (7) with the bound $`\pi^2n`$.
- `obstruction` · the degree bound (8).
- `exists_newman` and `exists_weighted` · Newman's approximation of $`|u|`$ and the weighted estimate (11). The estimate (11) is stated for functions given as a finite sum of polynomials cut off at break points where they vanish, which is how the written proof represents a continuous compactly supported piecewise polynomial.
- `interior_bernstein` · the polynomial derivative estimate (18), with constant $`60`$.
- `tendsto_R_zero`, `R_inv_le`, `R_const_sub` and `R_comp_mul` · the reductions in Section 1, including (6).
- `not_monotone_example` · for $`f(x)=2+\sin(x)/x`$ the error $`R_n(1/f)`$ is at least a constant times $`1/n`$ for all large $`n`$.

## Differences from the written proof

- The asymptotic of the Mittag-Leffler function is obtained by Fourier inversion of a Laplace transform instead of a Hankel contour. The result is (20) with an error $`o(1)`$ in place of $`O(x^{-1})`$, which is all the later argument uses.
- The lower bound on the type uses the maximum principle after dividing out zeros instead of Jensen's formula.
- The examples assert that the limit in (23) exists and is positive. They do not record its value.

## Not covered

The alternative derivation for $`k\ge2`$ from Popov's theorem is not formalized, since `theorem2_upper` covers those $`k`$ directly. The earlier constructions of Almira, Dolženko and Borwein are cited for context and are not formalized.
