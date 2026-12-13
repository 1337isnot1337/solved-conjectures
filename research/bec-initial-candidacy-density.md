# Initial candidacy density at the exact BEC threshold

**Status:** Partial toward the large-degree packing method of Kim and Liu. This proves a one-bijection candidacy estimate for arbitrary graphs, not a packing theorem. Direct written self-audit only; no independent review, Lean certification, or priority claim.

[Kim–Liu v1, Definition 9.6 and Section 14.3](https://arxiv.org/html/2612.10346v1) show that at exact Bollobás–Eldridge–Catlin degree product an arbitrarily specified initial bijection can have very low candidacy degree. The following shows that a random initial bijection avoids that obstruction simultaneously on both sides in the logarithmic-degree range, even with arbitrary preassigned candidate boards of linear minimum degree. It does not replace their estimate for every later bijection.

Let H and F be n-vertex simple graphs with positive maximum degrees a and b and $`(a+1)(b+1)\le n+1`$. Let L be any fixed bipartite board between their vertex sets. For a bijection $`\phi:V(H)\to V(F)`$ let $`L_\phi`$ be the subgraph whose entries xu are in L and satisfy $`\phi(N_H(x))\cap N_F(u)=\varnothing`$. If a family of target subsets and a family of source subsets are specified in advance, the same estimate applies to any of their intersections with the corresponding fixed board neighborhoods.

**Estimate.** For any row x and a fixed set S of its candidate targets in L, let Y be the number of those targets retained in $`L_\phi`$ for a uniformly random $`\phi`$. Then $`\mathbb E Y\ge |S|/\mathrm e`$. When x has positive degree $`a_x`$, for every $`t>0`$,
$`\mathbb P(Y\le \mathbb E Y-t)
\le \exp\!\left(-\frac{2t^2}{a_x b^2}\right).`$
A degree-zero row retains all its entries. There is the symmetric column estimate with a and b exchanged.

In particular, if L has minimum degree at least $`\eta n`$ and
$`\min(a,b)\ge 8\mathrm e^2\eta^{-2}\log(2n),`$
then with probability at least $`1-(2n)^{-3}`$, every row and column of $`L_\phi`$ has degree at least its degree in L divided by $`2\mathrm e`$. The statement concerns the exact degree-product inequality, not fixed multiplicative slack.

## Proof

Fix x and u. If the degree of u is $`b_u`$, the uniform image of x's $`a_x`$ neighbors avoids the $`b_u`$ forbidden vertices with probability
$`\prod_{i=0}^{a_x-1}\left(1-\frac{b_u}{n-i}\right).`$
The BEC inequality is exactly $`ab+a+b\le n`$. Therefore $`b/(n-a+1)\le1/(a+1)`$. Each factor in the product is at least $`a/(a+1)`$. The number of factors is at most a, so the product is at least $`(a/(a+1))^a\ge\mathrm e^{-1}`$. Summing over u in S proves the expectation.

Expose the images of the neighbors one at a time. The count Y is $`|S|`$ minus the size of the union, inside S, of the F-neighborhoods of the exposed images. If one selected image is traded for another, the union size changes by at most b: remove the contribution of the old image and add the new one, each relative to the same union of the unchanged neighborhoods. With an initial prefix fixed, two different choices for the next image admit a bijective coupling of completions by transposing the two choices throughout the unrevealed positions. The completed unordered samples either agree or differ by one such trade. The conditional expectation after the next selection therefore ranges over an interval of width at most b. Applying the conditional Hoeffding lemma to the Doob increments and optimizing the exponential bound gives the stated one-sided tail. The inverse map is uniform as well, giving the column version.

For a set S of size at least $`\eta n`$, use $`t=|S|/(2\mathrm e)`$. The row failure probability is at most $`\exp(-\eta^2 a/(2\mathrm e^2))`$, since $`a_x\le a`$ and $`ab\le n`$. The column bound uses b. The displayed degree hypothesis makes each failure at most $`(2n)^{-4}`$, and a union bound over $`2n`$ rows and columns proves the minimum-degree statement. The same argument permits any polynomially many separately prescribed large tests if the constant in the logarithmic lower bound is increased to account for the number of tests.

## Stability under a limited local change

Let $`\psi`$ be another bijection which differs from $`\phi`$ on the source set D, and put $`D'=\phi(D)=\psi(D)`$. Each row x loses at most $`b|N_H(x)\cap D|`$ entries relative to $`L_\phi`$, also when restricted to its tested S. Only the images of changed neighbors can delete previously good targets; each deletes at most b. Likewise each column u loses at most $`a|N_F(u)\cap D'|`$ entries. In particular, starting from a full board and a bijection beating the random estimate, all perturbations with these two local losses at most $`n/(4\mathrm e)`$ preserve minimum degree at least $`n/(4\mathrm e)`$. This robustness holds simultaneously for all such perturbations, without a further probability bound.

## What the published one-round lemma already supplies

With all n vertices initially unfixed, [Kim–Liu Lemma 9.5](https://arxiv.org/html/2612.10346v1) can already freeze a constant fraction of vertices at the exact product threshold when # Initial candidacy density at the exact BEC threshold

**Status:** Partial toward the large-degree packing method of Kim and Liu. This proves a one-bijection candidacy estimate for arbitrary graphs, not a packing theorem. Direct written self-audit only; no independent review, Lean certification, or priority claim.

[Kim–Liu v1, Definition 9.6 and Section 14.3](https://arxiv.org/html/2612.10346v1) show that at exact Bollobás–Eldridge–Catlin degree product an arbitrarily specified initial bijection can have very low candidacy degree. The following shows that a random initial bijection avoids that obstruction simultaneously on both sides in the logarithmic-degree range, even with arbitrary preassigned candidate boards of linear minimum degree. It does not replace their estimate for every later bijection.

Let H and F be n-vertex simple graphs with positive maximum degrees a and b and $`(a+1)(b+1)\le n+1`$. Let L be any fixed bipartite board between their vertex sets. For a bijection $`\phi:V(H)\to V(F)`$ let $`L_\phi`$ be the subgraph whose entries xu are in L and satisfy $`\phi(N_H(x))\cap N_F(u)=\varnothing`$. If a family of target subsets and a family of source subsets are specified in advance, the same estimate applies to any of their intersections with the corresponding fixed board neighborhoods.

**Estimate.** For any row x and a fixed set S of its candidate targets in L, let Y be the number of those targets retained in $`L_\phi`$ for a uniformly random $`\phi`$. Then $`\mathbb E Y\ge |S|/\mathrm e`$. When x has positive degree $`a_x`$, for every $`t>0`$,
$`\mathbb P(Y\le \mathbb E Y-t)
\le \exp\!\left(-\frac{2t^2}{a_x b^2}\right).`$
A degree-zero row retains all its entries. There is the symmetric column estimate with a and b exchanged.

In particular, if L has minimum degree at least $`\eta n`$ and
$`\min(a,b)\ge 8\mathrm e^2\eta^{-2}\log(2n),`$
then with probability at least $`1-(2n)^{-3}`$, every row and column of $`L_\phi`$ has degree at least its degree in L divided by $`2\mathrm e`$. The statement concerns the exact degree-product inequality, not fixed multiplicative slack.

## Proof

Fix x and u. If the degree of u is $`b_u`$, the uniform image of x's $`a_x`$ neighbors avoids the $`b_u`$ forbidden vertices with probability
$`\prod_{i=0}^{a_x-1}\left(1-\frac{b_u}{n-i}\right).`$
The BEC inequality is exactly $`ab+a+b\le n`$. Therefore $`b/(n-a+1)\le1/(a+1)`$. Each factor in the product is at least $`a/(a+1)`$. The number of factors is at most a, so the product is at least $`(a/(a+1))^a\ge\mathrm e^{-1}`$. Summing over u in S proves the expectation.

Expose the images of the neighbors one at a time. The count Y is $`|S|`$ minus the size of the union, inside S, of the F-neighborhoods of the exposed images. If one selected image is traded for another, the union size changes by at most b: remove the contribution of the old image and add the new one, each relative to the same union of the unchanged neighborhoods. With an initial prefix fixed, two different choices for the next image admit a bijective coupling of completions by transposing the two choices throughout the unrevealed positions. The completed unordered samples either agree or differ by one such trade. The conditional expectation after the next selection therefore ranges over an interval of width at most b. Applying the conditional Hoeffding lemma to the Doob increments and optimizing the exponential bound gives the stated one-sided tail. The inverse map is uniform as well, giving the column version.

For a set S of size at least $`\eta n`$, use $`t=|S|/(2\mathrm e)`$. The row failure probability is at most $`\exp(-\eta^2 a/(2\mathrm e^2))`$, since $`a_x\le a`$ and $`ab\le n`$. The column bound uses b. The displayed degree hypothesis makes each failure at most $`(2n)^{-4}`$, and a union bound over $`2n`$ rows and columns proves the minimum-degree statement. The same argument permits any polynomially many separately prescribed large tests if the constant in the logarithmic lower bound is increased to account for the number of tests.

## Stability under a limited local change

Let $`\psi`$ be another bijection which differs from $`\phi`$ on the source set D, and put $`D'=\phi(D)=\psi(D)`$. Each row x loses at most $`b|N_H(x)\cap D|`$ entries relative to $`L_\phi`$, also when restricted to its tested S. Only the images of changed neighbors can delete previously good targets; each deletes at most b. Likewise each column u loses at most $`a|N_F(u)\cap D'|`$ entries. In particular, starting from a full board and a bijection beating the random estimate, all perturbations with these two local losses at most $`n/(4\mathrm e)`$ preserve minimum degree at least $`n/(4\mathrm e)`$. This robustness holds simultaneously for all such perturbations, without a further probability bound.

a+b\le n/3`$. Its hypotheses use # Initial candidacy density at the exact BEC threshold

**Status:** Partial toward the large-degree packing method of Kim and Liu. This proves a one-bijection candidacy estimate for arbitrary graphs, not a packing theorem. Direct written self-audit only; no independent review, Lean certification, or priority claim.

[Kim–Liu v1, Definition 9.6 and Section 14.3](https://arxiv.org/html/2612.10346v1) show that at exact Bollobás–Eldridge–Catlin degree product an arbitrarily specified initial bijection can have very low candidacy degree. The following shows that a random initial bijection avoids that obstruction simultaneously on both sides in the logarithmic-degree range, even with arbitrary preassigned candidate boards of linear minimum degree. It does not replace their estimate for every later bijection.

Let H and F be n-vertex simple graphs with positive maximum degrees a and b and $`(a+1)(b+1)\le n+1`$. Let L be any fixed bipartite board between their vertex sets. For a bijection $`\phi:V(H)\to V(F)`$ let $`L_\phi`$ be the subgraph whose entries xu are in L and satisfy $`\phi(N_H(x))\cap N_F(u)=\varnothing`$. If a family of target subsets and a family of source subsets are specified in advance, the same estimate applies to any of their intersections with the corresponding fixed board neighborhoods.

**Estimate.** For any row x and a fixed set S of its candidate targets in L, let Y be the number of those targets retained in $`L_\phi`$ for a uniformly random $`\phi`$. Then $`\mathbb E Y\ge |S|/\mathrm e`$. When x has positive degree $`a_x`$, for every $`t>0`$,
$`\mathbb P(Y\le \mathbb E Y-t)
\le \exp\!\left(-\frac{2t^2}{a_x b^2}\right).`$
A degree-zero row retains all its entries. There is the symmetric column estimate with a and b exchanged.

In particular, if L has minimum degree at least $`\eta n`$ and
$`\min(a,b)\ge 8\mathrm e^2\eta^{-2}\log(2n),`$
then with probability at least $`1-(2n)^{-3}`$, every row and column of $`L_\phi`$ has degree at least its degree in L divided by $`2\mathrm e`$. The statement concerns the exact degree-product inequality, not fixed multiplicative slack.

## Proof

Fix x and u. If the degree of u is $`b_u`$, the uniform image of x's $`a_x`$ neighbors avoids the $`b_u`$ forbidden vertices with probability
$`\prod_{i=0}^{a_x-1}\left(1-\frac{b_u}{n-i}\right).`$
The BEC inequality is exactly $`ab+a+b\le n`$. Therefore $`b/(n-a+1)\le1/(a+1)`$. Each factor in the product is at least $`a/(a+1)`$. The number of factors is at most a, so the product is at least $`(a/(a+1))^a\ge\mathrm e^{-1}`$. Summing over u in S proves the expectation.

Expose the images of the neighbors one at a time. The count Y is $`|S|`$ minus the size of the union, inside S, of the F-neighborhoods of the exposed images. If one selected image is traded for another, the union size changes by at most b: remove the contribution of the old image and add the new one, each relative to the same union of the unchanged neighborhoods. With an initial prefix fixed, two different choices for the next image admit a bijective coupling of completions by transposing the two choices throughout the unrevealed positions. The completed unordered samples either agree or differ by one such trade. The conditional expectation after the next selection therefore ranges over an interval of width at most b. Applying the conditional Hoeffding lemma to the Doob increments and optimizing the exponential bound gives the stated one-sided tail. The inverse map is uniform as well, giving the column version.

For a set S of size at least $`\eta n`$, use $`t=|S|/(2\mathrm e)`$. The row failure probability is at most $`\exp(-\eta^2 a/(2\mathrm e^2))`$, since $`a_x\le a`$ and $`ab\le n`$. The column bound uses b. The displayed degree hypothesis makes each failure at most $`(2n)^{-4}`$, and a union bound over $`2n`$ rows and columns proves the minimum-degree statement. The same argument permits any polynomially many separately prescribed large tests if the constant in the logarithmic lower bound is increased to account for the number of tests.

## Stability under a limited local change

Let $`\psi`$ be another bijection which differs from $`\phi`$ on the source set D, and put $`D'=\phi(D)=\psi(D)`$. Each row x loses at most $`b|N_H(x)\cap D|`$ entries relative to $`L_\phi`$, also when restricted to its tested S. Only the images of changed neighbors can delete previously good targets; each deletes at most b. Likewise each column u loses at most $`a|N_F(u)\cap D'|`$ entries. In particular, starting from a full board and a bijection beating the random estimate, all perturbations with these two local losses at most $`n/(4\mathrm e)`$ preserve minimum degree at least $`n/(4\mathrm e)`$. This robustness holds simultaneously for all such perturbations, without a further probability bound.

ab\le\rho n`$, not fixed BEC slack; take # Initial candidacy density at the exact BEC threshold

**Status:** Partial toward the large-degree packing method of Kim and Liu. This proves a one-bijection candidacy estimate for arbitrary graphs, not a packing theorem. Direct written self-audit only; no independent review, Lean certification, or priority claim.

[Kim–Liu v1, Definition 9.6 and Section 14.3](https://arxiv.org/html/2612.10346v1) show that at exact Bollobás–Eldridge–Catlin degree product an arbitrarily specified initial bijection can have very low candidacy degree. The following shows that a random initial bijection avoids that obstruction simultaneously on both sides in the logarithmic-degree range, even with arbitrary preassigned candidate boards of linear minimum degree. It does not replace their estimate for every later bijection.

Let H and F be n-vertex simple graphs with positive maximum degrees a and b and $`(a+1)(b+1)\le n+1`$. Let L be any fixed bipartite board between their vertex sets. For a bijection $`\phi:V(H)\to V(F)`$ let $`L_\phi`$ be the subgraph whose entries xu are in L and satisfy $`\phi(N_H(x))\cap N_F(u)=\varnothing`$. If a family of target subsets and a family of source subsets are specified in advance, the same estimate applies to any of their intersections with the corresponding fixed board neighborhoods.

**Estimate.** For any row x and a fixed set S of its candidate targets in L, let Y be the number of those targets retained in $`L_\phi`$ for a uniformly random $`\phi`$. Then $`\mathbb E Y\ge |S|/\mathrm e`$. When x has positive degree $`a_x`$, for every $`t>0`$,
$`\mathbb P(Y\le \mathbb E Y-t)
\le \exp\!\left(-\frac{2t^2}{a_x b^2}\right).`$
A degree-zero row retains all its entries. There is the symmetric column estimate with a and b exchanged.

In particular, if L has minimum degree at least $`\eta n`$ and
$`\min(a,b)\ge 8\mathrm e^2\eta^{-2}\log(2n),`$
then with probability at least $`1-(2n)^{-3}`$, every row and column of $`L_\phi`$ has degree at least its degree in L divided by $`2\mathrm e`$. The statement concerns the exact degree-product inequality, not fixed multiplicative slack.

## Proof

Fix x and u. If the degree of u is $`b_u`$, the uniform image of x's $`a_x`$ neighbors avoids the $`b_u`$ forbidden vertices with probability
$`\prod_{i=0}^{a_x-1}\left(1-\frac{b_u}{n-i}\right).`$
The BEC inequality is exactly $`ab+a+b\le n`$. Therefore $`b/(n-a+1)\le1/(a+1)`$. Each factor in the product is at least $`a/(a+1)`$. The number of factors is at most a, so the product is at least $`(a/(a+1))^a\ge\mathrm e^{-1}`$. Summing over u in S proves the expectation.

Expose the images of the neighbors one at a time. The count Y is $`|S|`$ minus the size of the union, inside S, of the F-neighborhoods of the exposed images. If one selected image is traded for another, the union size changes by at most b: remove the contribution of the old image and add the new one, each relative to the same union of the unchanged neighborhoods. With an initial prefix fixed, two different choices for the next image admit a bijective coupling of completions by transposing the two choices throughout the unrevealed positions. The completed unordered samples either agree or differ by one such trade. The conditional expectation after the next selection therefore ranges over an interval of width at most b. Applying the conditional Hoeffding lemma to the Doob increments and optimizing the exponential bound gives the stated one-sided tail. The inverse map is uniform as well, giving the column version.

For a set S of size at least $`\eta n`$, use $`t=|S|/(2\mathrm e)`$. The row failure probability is at most $`\exp(-\eta^2 a/(2\mathrm e^2))`$, since $`a_x\le a`$ and $`ab\le n`$. The column bound uses b. The displayed degree hypothesis makes each failure at most $`(2n)^{-4}`$, and a union bound over $`2n`$ rows and columns proves the minimum-degree statement. The same argument permits any polynomially many separately prescribed large tests if the constant in the logarithmic lower bound is increased to account for the number of tests.

## Stability under a limited local change

Let $`\psi`$ be another bijection which differs from $`\phi`$ on the source set D, and put $`D'=\phi(D)=\psi(D)`$. Each row x loses at most $`b|N_H(x)\cap D|`$ entries relative to $`L_\phi`$, also when restricted to its tested S. Only the images of changed neighbors can delete previously good targets; each deletes at most b. Likewise each column u loses at most $`a|N_F(u)\cap D'|`$ entries. In particular, starting from a full board and a bijection beating the random estimate, all perturbations with these two local losses at most $`n/(4\mathrm e)`$ preserve minimum degree at least $`n/(4\mathrm e)`$. This robustness holds simultaneously for all such perturbations, without a further probability bound.

\rho=1`$. The candidate board before considering the other unfixed vertices is the full board, and (Q1) gives a positive constant lower conditional success probability at every entry. Consequently the thinning matrix can have a constant positive entry everywhere, and (S1) gives a uniform per-pair fixing probability. The fourth-moment statements then control the number of vertices fixed and the corresponding aggregate errors. This is a published input, not a new first-round construction. The additional estimate above is for a single tentative candidate board and for its local perturbations. It does not show that the published multi-round proof can continue at exact equality.

## Scope and audit

The underlying group-free obstruction in Kim–Liu is for an arbitrary bijection. This repairs only the initialization of the pointwise degree bound, and only in the stated degree range. It does not control all large cuts, prove that a sequence of repairs stays in the permitted local radius, or make the authors' all-bijections rotation lemma applicable. Their asymptotic and bounded-degree results stand; their account of Kun's 2009 announcement has no verified full manuscript. The audit checked the precise threshold inequality, sampling without replacement, the conditional range rather than a two-sided increment bound, the two-sided union bound, and the inverse-domain accounting for perturbations. No priority is asserted for this elementary concentration application.
