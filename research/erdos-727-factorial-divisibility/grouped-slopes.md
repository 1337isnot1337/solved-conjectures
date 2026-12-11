# A Fourier estimate with several shifted factors

**Research proof.** This extends the [single-shift argument](stable-slopes.md) to whole groups at the same prime. For instance one can use $`S(pt-1)S(pt+1)`$ in place of $`S(pt+1)`$. A constant main term for the former is unnecessary. The [application](relative-carries.md) removes the higher smoothness hypotheses from the earlier transfer.

Let $`F:\mathbb N\to\{0,1\}`$ be stable as in the [prime-slope theorem](stable-slopes.md), extended by zero on nonpositive integers. We use the same convergent process on any subsequence of logarithmic windows with $`X/Y\to\infty`$. Uniformity in short intervals is **not** needed below. For a fixed finite nonempty set $`J`$ of nonzero integers put

```math
Y_p(t)=\prod_{j\in J}F(pt+j).
```

## Continuity of mixed moments in the prime residues

For fixed $`r`$ there is a set $`\mathcal G`$ of primes with exceptional reciprocal sum $`o(R_B)`$ up to $`B`$, where $`R_B=\sum_{p\le B}1/p`$, such that the following holds. Given $`\epsilon>0`$, there exist $`d,P_0`$ so that whenever $`p_1,\ldots,p_r`$ and $`p'_1,\ldots,p'_r`$ are two lists of primes of $`\mathcal G`$ above $`P_0`$, distinct within each list and satisfying $`p_i\equiv p'_i\pmod d`$ for all $`i`$,

```math
\left|\mathbb E\prod_i Y_{p_i}
 -\mathbb E\prod_i Y_{p'_i}\right|\le\epsilon.
\tag{1}
```

Here $`\mathbb E`$ denotes the limiting process expectation. The statement allows the two lists to overlap.

**Proof.** We detail the changes to the [prime-slope proof](stable-slopes.md). Use $`f=F`$ throughout, without centering. Put $`A=\prod_i p_i`$ and use all the $`r|J|`$ shifts $`Aj/p_i`$. They are distinct for large minimum primes, as follows by clearing denominators and reducing modulo $`p_i`$. The entropy argument there, with weight $`A\mathbf{1}_{E_A}`$, uses stability and a finite alphabet only. The same substitution, coprime progression average and characteristic factor argument give

```math
\mathbb E\prod_i Y_{p_i}
 =\lim_{w\to\infty}\lim_{N\to\infty}
 \mathbb E_{n\le N,\ (n,W)=1}^{\log}
 \int\prod_i\prod_{j\in J} h(T^{jn}D_{p_i}x)\,d\mu(x)
\tag{2}
```

with $`W=\prod_{\ell\le w,\ \ell\ \mathrm{prime}}\ell`$, $`h`$ the componentwise projection of $`F`$ to $`Z_{r|J|}`$, and normalized logarithmic averages. The equality $`h\circ D_p=h`$ uses only stability and the projection rule for powers. Rational orthogonality was used in the single-shift proof after the passage to roots, and is not invoked here.

Use the approximation errors $`e_p(C)`$ in (5) of that proof and the same selection rule to choose $`\mathcal G`$ with $`\int e_p\,d\tau\to0`$ as $`p\to\infty`$ within it. Suppose (1) fails. Take counterexample pairs with minimum primes tending to infinity, respective primes congruent modulo $`v!`$ at stage $`v`$, and fixed discrepancy. By a subsequence make the sum over all stages and both lists of the integrated errors finite. Since $`\phi_p`$ preserves the distribution of the components, for almost every fixed starting component $`C`$ all $`e_{p_i}(\phi_{p_i} C)`$ and their primed versions tend to zero.

On each such component make the approximations of the prime-slope proof on each target component, choosing errors within $`1/v`$ of the infima. Pull their orbit factors back from the residue-zero classes by $`D_{p_i}`$. The resulting functions converge in $`L^2(\mu_C)`$ to $`h`$ on $`C`$, and a single root $`R_i`$ acts for the entire group $`j\in J`$. The change in (2) tends to zero in iterated upper absolute limit. Indeed both the residue-zero error and the global error are controlled, and the approximating orbit factor is independent of the residue. More explicitly, for the translate by $`jn`$ the error is bounded by the $`L^1`$ error on that residue after translation. Its **average** in $`n`$ on the reduced residues is bounded by $`p_i/(p_i-1)`$ times the global error for $`p_i>\max |j|`$. The error at the starting point uses the residue-zero bound.

Project each pulled-back function onto $`Z_{r|J|}(C)`$ on the starting component. Projection changes the functions by $`o(1)`$ in $`L^2`$ by convergence. On their respective factors the projections are intrinsic Host–Kra projections by item 1 of the [roots lemma](prime-roots.md), and the roots preserve those subfactors since they commute with $`T`$ there. We now have precisely the two arrays on a common ergodic inverse limit required in the [progression comparison](progression-roots.md). Thus the iterated upper limits of the difference vanish on almost every component. The original bounded averages in (2) are measurable on the component space, so bounded reverse Fatou for the successive upper limits gives the same conclusion on integration. This contradicts the discrepancy and proves (1).

## Center within each class

Use (1) for $`r=4`$, and fix the resulting $`\mathcal G`$. For a dyadic block $`P\le p<2P`$, let $`I`$ be any subset of its good primes. For $`p\in I`$ put

```math
M_{p,I}(t)=
\frac1{|I_p|}\sum_{q\in I_p}Y_q(t),
\qquad I_p=\{q\in I:q\equiv p\pmod d\},
\quad U_p=Y_p-M_{p,I}.
```

For every $`0<\epsilon<1`$ choose $`d,P_0`$ using (1). Uniformly in $`I`$, for $`P>P_0`$ sufficiently large,

```math
\mathbb E\sup_{\alpha\in\mathbb R}
\left|\sum_{p\in I}\frac{U_p(t)}p e(p\alpha)\right|
\ll \frac{\epsilon^{1/4}}{\log P}+O_d(P^{-1/4}),
\qquad e(x)=\exp(2\pi i x).
\tag{3}
```

The implied constant on the first term is absolute. Discard classes of size below $`P^{1/2}`$ at cost $`O_d(P^{-1/2})`$. For four distinct retained primes expand the expectation of the product of the four $`U_p`$. Each of the sixteen terms is a signed average of moments with some primes replaced by independent uniform primes from their classes. The probability that any two resulting indices coincide is at most $`6P^{-1/2}`$. Off these coincidences (1) compares the moment with the original uncentered one with error at most $`\epsilon`$. The sixteen copies of that original moment cancel, so the absolute centered moment is $`O(\epsilon+P^{-1/2})`$.

For the sum on the retained classes integrate its fourth power in $`\alpha`$. The additive prime quadruple estimate (3) of the [pair paper](pair-density.md) and the $`O(P^2)`$ tuples with a repeated prime give an upper bound of

```math
O\left(P^{-2}+\frac{\epsilon+P^{-1/2}}{P(\log P)^4}\right)
```

for the expected integral. Cauchy–Schwarz on the $`O(P)`$ coefficients of the square and Parseval give (3), absorbing $`P^{-1/2}\le\epsilon`$ for sufficiently large $`P`$.

The means $`M_{p,I}`$ can be highly dependent on $`t`$. They are constant in the prime within each class of a block, which suffices in the [phase argument](relative-carries.md).
