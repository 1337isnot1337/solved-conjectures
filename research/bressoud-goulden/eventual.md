# Eventual unimodality for every tournament and every multiplicity profile

**Partial theorem for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263), 12 December 2026.** There is an absolute $`N_0`$ such that the tournamented major-index polynomial of every multiset word profile of length $`N\ge N_0`$ is unimodal. Both the alphabet size and the multiplicities may vary arbitrarily with $`N`$. In particular this covers the whole coefficient sequence for every sufficiently large tournament with singleton letters.

This argument is non-effective. It leaves finitely many possible exceptions up to relabeling, with no numerical bound on their sizes. The all-length conjecture remains open here. The proof uses the recent written local limit theorems of Caleshu, detailed below. It has no independent review or Lean verification.

## The problem and the idea

Give each pair of distinct letters an orientation. In the subword on that pair add $`k`$ if the letter in position $`k+1`$ beats the one in position $`k`$. Sum over pairs, and let $`F`$ count words of the given multiplicities by this statistic. [Bressoud and Goulden, pp. 215–216](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=14) ask for unimodality. [The inversion counterexample](https://doi.org/10.5281/zenodo.24799614) concerns a different statistic.

The central limit estimates already give the signs of adjacent differences throughout any fixed number of standard deviations about the peak. They give no relative error estimate far out in the tails. We follow a putative wrong sign down the exact last-letter recurrence instead. After a short prefix of deletions, the retained factors include a sum with a normal local limit. Keep this part throughout the descent. For any fixed such smoothing polynomial we can minimize the size of a counterexample among all remaining tournaments and products of additional Gaussian factors. Minimality forces its wrong sign back into a bounded window, where local limits apply. The [Gaussian product appendix](gaussian-products.md) treats the case where these additional factors account for nearly all the variance.

## Notation and elementary bounds

Drop letters of zero multiplicity. Write $`r`$ for the alphabet size, $`a_i`$ for the counts, $`N=\sum a_i`$, $`s=N-\max a_i`$, and $`D=\sum_{i\lt j}a_i a_j`$. As in the appendix, normalize each polynomial by its value at one. Use $`\mu_P,\sigma_P`$ for mean and standard deviation, and $`p(k)`$ for the resulting probability mass of $`P`$, extended by zero. At the bond from $`k`$ to $`k+1`$ the centered coordinate is

```math
 x=k+1/2-\mu_P.
```

We call $`p(k+1)\gt p(k)`$ a rise. Reversing the tournament reflects the coefficients around $`\mu_F=D/2`$, so it suffices to exclude rises far to the right.

For $`a=a_i`$, $`b=N-a`$ and $`d_i=\sum_{i\to j}a_j`$, the polynomial identity before normalization is

```math
 F=\sum_i q^{d_i}G(a_i-1,N-a_i) F_{-i},
 \tag{1}
```

where $`F_{-i}`$ deletes that species. We use $`G(m,n)=G(n,m)`$ and $`G(0,n)=1`$. This is [Theorem 3.2 of the original paper](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=15) grouped by the latest last occurrence, as in [Caleshu's recurrence](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/RecurrenceAndSupport.md). The mean of the $`i`$-term differs from $`\mu_F`$ by $`d_i-b/2`$, of magnitude at most $`N/2`$. After normalization (1) is a positive mixture, so a rise survives in some summand, at a centered coordinate changed by at most $`N/2`$.

We need two variance bounds with absolute constants. When $`r\ge2`$,

```math
 N=O(\sigma_F),\qquad
 \sigma_{F_{-i}}^2+\sigma_{G(a-1,b)}^2\le \sigma_F^2+N^2/2 .
 \tag{2}
```

Indeed, [Caleshu's variance formulas](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/Equidistribution.md) give

```math
 \sigma_F^2-\sigma_{F_{-i}}^2
 =\frac{ab(N+1)}{12}-
 2\sum_{\{i,j,k\}\text{ cyclic}}
 \frac{a a_j a_k}{a+a_j+a_k}.
```

The subtracted quantity is at most twice the product of the masses beating and beaten by $`i`$, hence at most $`b^2/2`$. The new Gaussian variance is $`(a-1)bN/12`$, proving the second bound. For a largest letter with $`a\ge N/2`$, the same estimate gives $`\sigma_F^2\ge bN^2/24-b^2/2`$, sufficient for large $`N`$. Otherwise the major-index variance is at least the tournament inversion variance by the cited formulas. The latter is at least $`D/12\ge N^2/48`$. To see the first inequality, use independent uniform priorities for labeled tokens. Project each oriented comparison onto functions of its two individual priorities. Its residual has variance $`1/4-2/12=1/12`$ and zero conditional expectation given either priority, so all distinct residuals are orthogonal to one another and to all one-token terms. This argument also gives positive variance for the finitely many small profiles with $`r\ge2`$.

## Previously established inputs and their use

We use the following conclusions from the linked notes at revision `c19ef28d72c32e369e687a31e4e52c8afa03e30d` of `Caleshu/math-conjectures`.

- For $`s\to\infty`$, pass to subsequences. At scale $`\sigma_F`$ there is a first-order local limit in the sense of the [appendix](gaussian-products.md). The limiting density is either standard normal or of the form $`g*h`$, where $`g`$ is a smooth symmetric density, with bounded derivatives and $`g'(t)\lt0`$ for $`t\gt0`$, and $`h`$ is a compactly supported log-concave density or a point mass at zero. Every fixed standardized interval about the mean is eventually unimodal. See [CentralUnimodality, Sections 2–4](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/CentralUnimodality.md) and [SparseCentralShape, Sections 2–3](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/SparseCentralShape.md). Specifically the nonnormal alternative can arise with bounded total repeated mass. Its two independent terms are the [singleton limit](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/SingletonLocalLimit.md) and the [spacing projections](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/SparseLimit.md), with their scale factors absorbed. The estimates there give convergence of global modes to a finite standardized location along the subsequence, so a fixed interval about the mean fits inside a fixed larger interval about a mode.
- With $`s`$ fixed and $`N\to\infty`$ the whole polynomial is eventually unimodal by [OneGrowingMultiplicity](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/OneGrowingMultiplicity.md), since only finitely many minority profiles and tournaments occur up to relabeling.

We record two consequences needed for products.

**Smooth limits.** Convolving a density of the first kind above with a symmetric unimodal law still gives strictly negative derivative to the right of its unique mode. Indeed, convolve the symmetric $`g`$ first, using a normal for $`g`$ in the normal case. Its strict negative derivative on the positive half-line survives convolution with any symmetric unimodal law by the centered interval mixture representation and comparison of endpoint values. For the final convolution with $`h`$ use the strict curvature argument of [SparseCentralShape, Section 3](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/SparseCentralShape.md). Briefly, if $`h`$ is nondegenerate, a critical point $`u`$ is interior to its support. In the expression $`\int g'(u-t)\,dh(t)`$ for the second derivative, with $`g`$ now the smoothed symmetric density, subtract $`\lambda\int g'(u-t)h(t)\,dt=0`$ for a supergradient $`\lambda`$ of $`\log h`$ at $`u`$. The decreasing log slope makes the result nonpositive on each side. It is strictly negative unless $`\log h`$ is affine throughout the interior, in which case the endpoint jumps give strict negativity. Thus each critical point is a strict maximum and there is only one.

For a unimodal density of mean zero and variance at most one, every mode has absolute value at most $`\sqrt3`$. By horizontal levels, represent the density as a mixture of uniforms on intervals containing the mode $`m`$. Split these intervals at $`m`$, so a sample has the form $`m+UT`$ for $`U`$ uniform on $`[0,1]`$ and $`T`$ independent. Then $`m^2=(\mathbb E T)^2/4\le\mathbb E(T^2)/4`$, and $`\mathbb E(T^2)/3=\mathrm{Var}(m+UT)+m^2`$, giving $`m^2\le3\,\mathrm{Var}(m+UT)`$.

**Fixed minority.** When $`s\ge1`$ is fixed, every nonempty positive superlevel interval of $`F`$ has midpoint $`\mu_F+o(N)`$, uniformly in the level. For $`s=1`$ the polynomial is an interval. For $`s\ge2`$, divide the exponent by $`N`$. The support is in $`[0,s+o(1)]`$, and the weak limit is the sum of $`s`$ independent unit uniforms. Indeed the giant letter is deleted first with probability $`(N-s)/N`$ by (1) at one, and the resulting rectangle has height $`s`$ and width $`N-s-1`$. Use the multiset description in the appendix. The other terms in this conditional sum have bounded exponents. The limiting density is symmetric, continuous and strictly increasing up to $`s/2`$ on its support, by successive uniform convolution.

Here are details of the level-set inference. Take converging subsequences of scaled modes and interval endpoints. The limiting mode must be $`s/2`$, since a different limit would give the wrong monotonicity on an interior subinterval by comparing masses of disjoint intervals of equal length. The endpoint limits $`l,u`$ thus straddle $`s/2`$. If $`l+u\lt s`$, choose an interior point of $`(l,s/2)`$ near $`l`$ and an exterior point just right of $`u`$ that is strictly closer to $`s/2`$. Small equal-length neighborhoods give a larger limiting density outside the superlevel interval than inside, impossible by weak convergence. One can use equal numbers of consecutive lattice sites in the comparisons. Reflection handles $`l+u\gt s`$. As $`\mu_F/N\to s/2`$, the midpoint assertion follows. Decomposing $`F`$ into its superlevel intervals now shows that multiplying by any symmetric unimodal polynomial preserves the outward signs beyond $`o(N)`$ from the new mean. Each interval product is symmetric unimodal about a center within that band.

## A uniform tail lemma with one retained smoothing polynomial

For a product $`H`$ of rectangles let $`W(H)`$ be as in the appendix. Set $`L(1)=0`$. If some factor $`G(1,n_i)`$ has $`w_i\gt4W(H_i)`$, where $`H_i`$ omits that factor, put $`L(H)=w_i+L(H_i)`$. Otherwise put $`L(H)=W(H)`$. There is at most one qualifying index at each step. The elementary properties we need are

```math
 W(H)\le L(H)\le2W(H),\qquad L(HG)\le L(H)+w(G)
 \tag{3}
```

for any further rectangle $`G`$. The lower bound is the triangle inequality and the upper follows inductively from $`w_i+2W(H_i)\le 3w_i/2`$ when an index qualifies. For the last inequality, if no index qualifies in $`HG`$ use $`W(HG)\le W(H)+w(G)`$. If the new index qualifies the inequality is equality. If an old index qualifies it also qualified in $`H`$, so remove it from both sides and induct.

**Lemma.** Let $`Z_j`$ be any sequence of symmetric unimodal polynomials with $`\sigma_{Z_j}\to\infty`$ and a standard normal first-order local limit at their standard deviation scale. For all sufficiently large $`j`$, simultaneously for every $`F`$ and every rectangle product $`H`$, the product $`P=FZ_jH`$ has no rise at

```math
 x\ge4\tau+L(H)/2,\qquad \tau=(\sigma_F^2+\sigma_{Z_j}^2)^{1/2}.
 \tag{4}
```

**Proof.** Suppose there is a subsequence of failures. For each failing $`j`$, minimize first the number of letters of $`F`$, then the number of factors of $`H`$. Write $`Z=Z_j`$. The one-letter and empty cases are impossible by symmetry and unimodality of $`ZH`$.

No index qualifies for removal in $`H`$. Indeed a uniform factor $`G(1,n_i)`$ is a sum of monomials whose displacements from its mean are at most $`n_i/2\le w_i/2`$. A rise survives in a translate without that factor, still satisfying (4) by the definition of $`L`$. This contradicts the second minimality. Thus $`L(H)=W(H)=W`$.

Apply (1) to find a rise with $`F_{-i}`$ and $`HG`$, where $`G=G(a_i-1,N-a_i)`$. It must fail the distance condition (4) by the first minimality. By (2) and (3) we have, for an absolute $`C`$,

```math
 \begin{aligned}
 4\tau+W/2\le x
 &\lt N/2+4\sqrt{\sigma_{F_{-i}}^2+\sigma_Z^2}+L(HG)/2
 \\ &\le W/2+C\tau .
 \end{aligned}
 \tag{5}
```

Constant rectangles have weight zero here. The upper bound is where it matters that a single deletion costs only $`O(\sigma_F)`$, irrespective of the size of $`H`$.

Bounded $`N`$ is impossible, since the finite translates of $`ZH`$ by monomials of $`F`$ have centers within a bounded distance of the new mean and $`\tau\to\infty`$. With bounded $`s`$ pass to fixed $`s`$ and use the fixed-minority consequence above and (2). Thus we may assume $`s\to\infty`$.

Set $`v=\sigma_P=\sqrt{\tau^2+W^2/12}`$. Pass to limits of $`\tau/v`$ and $`x/v`$, which are bounded by (5). If $`\tau/v\to0`$, then $`x/W\to1/2`$. The third assertion of the appendix excludes a rise, since $`\max p_Z\to0`$.

If $`\tau/v\to\alpha\gt0`$, take converging scale ratios for the three factors and weak limits at scale $`v`$. At least one of $`F,Z`$ has a positive limiting scale ratio and a smooth first-order local limit. The remaining factors have weak limits, with zero-scale terms contributing zero after centering. In particular $`H`$ gives a symmetric unimodal limit by assertion 2 of the appendix or concentration. Averaging the uniform first-difference estimate for a positive-scale smooth factor over the other variables shows that $`v^2(p(k+1)-p(k))`$ tends to the derivative of the convolution at the limiting coordinate. Indeed the rescaled derivatives are bounded and continuous and the limiting scale ratio of the chosen factor is positive.

The resulting density has the smooth-limit form discussed above. Its mean is zero by uniform integrability from bounded second moments, and its variance is at most one by lower semicontinuity. Its derivative is strictly negative at the limiting coordinate, since

```math
 \lim x/v\ \ge\ 4\alpha+\sqrt3\sqrt{1-\alpha^2}\ \gt\ \sqrt3.
```

This contradicts the rise and proves the lemma.

## Producing the smoothing polynomial from a hypothetical dip

Suppose there are nonunimodal examples with $`N\to\infty`$. By the fixed-minority theorem we may assume $`s\to\infty`$. The central estimates imply that, after reflection if needed, we can find a rise with $`x/\sigma_F\to\infty`$. Otherwise outside a fixed standardized interval both sides are monotone toward it and the interval, enlarged by a margin, is itself unimodal. Equivalently one can take the maximum outward distance of a wrongly signed bond and pass to a subsequence. We also have $`r\to\infty`$, since full expansion of (1) gives symmetric unimodal products with centers differing from $`\mu_F`$ by at most $`rN/2`$, and (2) holds.

Choose integers $`l\to\infty`$ with $`l=o(r)`$ and $`l=o(x/\sigma_F)`$. Expand (1) for $`2l`$ successive deletions. Group consecutive deletions into pairs. Whenever a pair consists of two singleton species, sum its two possible internal orders. The remaining factors and all outside contributions are the same, and the mutual comparison adds either zero or one. Thus this pair supplies the factor $`1+q=G(1,1)`$. Grouping is independent across pairs. Retain one grouped summand with a rise, of the form $`q^d F' B`$, where $`B`$ is the product of its rectangles and the new pair factors.

Its centered coordinate $`x'`$ and variance satisfy

```math
 |x'-x|\le lN,\qquad
 \sigma_{F'}^2+\sigma_B^2\le \sigma_F^2+lN^2+l/4 .
```

The mean bound follows by averaging the bounds for the individual orders. The variance bound follows by iterating (2) on one order and adding $`1/4`$ per paired uniform. Hence $`x'/\sqrt{\sigma_{F'}^2+\sigma_B^2}\to\infty`$.

On a further subsequence $`B=ZH`$ with $`Z`$ satisfying the lemma.

- If the largest deleted multiplicity tends to infinity, take its rectangle. Both sides grow, since at least $`r-2l`$ species remain. Use assertion 1 of the appendix.
- Otherwise pass to bounded deleted multiplicities. If the number of deleted repeated species tends to infinity, take all their rectangles. Each has weight comparable to $`N`$, since only $`O(l)=o(N)`$ copies are deleted. The maximum weight divided by their quadratic norm tends to zero.
- In the remaining case only boundedly many pairs contain a repeated species. The product of the other pair factors has growing variance and again satisfies assertion 1.

In each case $`4\sqrt{\sigma_{F'}^2+\sigma_Z^2}+L(H)/2`$ is at most a constant times $`\sqrt{\sigma_{F'}^2+\sigma_B^2}`$ by (3). The rise therefore contradicts (4). This finishes the eventual theorem.

## Scope and checks

The [identity checks](check_eventual.py) test the grouped expansion, its mean and variance accounting, the weight inequality and the permutation-cycle description used in the appendix. Run `python3 research/bressoud-goulden/check_eventual.py`. This checked 62,136 words across 222 oriented profiles, 5,312 grouped terms, 39 cycle expansions and 20,020 one-factor weight comparisons. These checks are auxiliary. They give no estimate for $`N_0`$. The distinction between eventual and all-length unimodality is essential here. A single finite counterexample would still refute the original question.
