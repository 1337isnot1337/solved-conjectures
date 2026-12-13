# Behzad–Vizing Total Colouring Conjecture: independently permuted core palettes

**Status: proved sufficient condition for a restricted family.** This is an ordinary total-colouring result. It does not resolve the unrestricted or list versions. Direct written self-audit only; no independent mathematical review, formal certification, or priority claim.

## Theorem

Let $`G`$ be a finite simple graph with maximum degree $`\Delta`$ and partition its vertices into $`X\sqcup Y`$, with $`Y`$ independent. Write $`H=G[X]`$, let $`Z`$ be its isolated vertices, and let $`F`$ be the bipartite graph of crossing edges. Fix a palette $`P`$ of size $`q`$, where $`2\le q\le\Delta+2`$. Assume:

1. Each nontrivial connected component $`C_i`$ of $`H`$ has a specified total colouring with colours in $`P`$. These specified colourings need not use the same number of colours.
2. There is a subgraph $`S`$ of $`F[Z,Y]`$ such that $`\Delta(F-S)\le\Delta+2-q`$ and $`\Delta(S)\le q-1`$. The choice $`S=\varnothing`$ is allowed.

Choose any $`\beta\in P`$, and edge-colour $`S`$ with colours in $`P\setminus\{\beta\}`$ by Kőnig's line-colouring theorem. For $`y\in Y`$ let $`B_y`$ be the set of incident $`S`$ colours, together with $`\beta`$ if $`y`$ has a neighbour in $`Z`$. Let $`k_i(y)`$ be the number of distinct specified vertex colours on $`N(y)\cap V(C_i)`$. Define
```math
\mu_y=(q-|B_y|)\prod_i(1-k_i(y)/q).
```
In the dependency graph on $`Y`$, join $`y,y'`$ when they both have a neighbour in the same $`C_i`$. Let $`D`$ be its maximum degree, taking $`D=0`$ when $`Y`$ is empty. If every $`y`$ satisfies $`\mu_y\ge 1+\log(D+1)`$, then $`G`$ has a total colouring with at most $`\Delta+2`$ colours. All logarithms here are natural.

## Proof

Edge-colour $`F-S`$ with at most $`\Delta+2-q`$ colours disjoint from $`P`$ by Kőnig's theorem. Give every vertex in $`Z`$ the colour $`\beta`$. Independently for each $`i`$, apply a uniformly random permutation of $`P`$ to the entire specified total colouring of $`C_i`$. This preserves every internal constraint.

Fix $`y`$. The set of colours seen on its neighbours in $`C_i`$ is a uniform $`k_i(y)`$-subset of $`P`$, independently over $`i`$. For $`c\in P\setminus B_y`$, the event that $`c`$ is absent from all these sets has probability $`p_y=\prod_i(1-k_i(y)/q)`$. These absence indicators, indexed by $`c`$, are negatively associated: for each $`i`$ the absence indicators have the law of a uniform subset of cardinality $`q-k_i(y)`$; independent unions preserve negative association; and the indicator of absence from all components is the product of indicators on a disjoint block for each $`c`$. This uses the standard closure properties of [Joag-Dev and Proschan](https://doi.org/10.1214/aos/1176346079); a direct verification for this application is below.

Write $`E_y`$ for the event that no available colour remains. Negative association, applied to the nonincreasing indicators that a colour is not absent, gives
```math
\Pr(E_y)\le (1-p_y)^{q-|B_y|}\le \exp(-\mu_y).
```
Only bad events joined in the stated dependency graph can share permutation variables; $`E_y`$ is independent of the joint family at all its nonneighbours. The hypothesis gives $`e(D+1)\max_y\Pr(E_y)\le1`$, and the symmetric Lovász Local Lemma avoids every bad event (for $`D=0`$, independence and individual probabilities below one suffice). If $`Y`$ is empty this step is unnecessary.

Give each $`y`$ any surviving colour. No two $`Y`$ vertices are adjacent. This colour avoids all neighbouring vertex colours and all incident $`S`$ colours. It also avoids every incident $`F-S`$ colour by palette separation. At $`Z`$ the reserved edges avoid $`\beta`$; at $`H-Z`$ no reserved edge is incident. The two edge palettes are disjoint and each is proper on its own edges. This checks all vertex, edge, incidence and crossing constraints.

### Direct check of the probability input

A vector of indicators of a uniform fixed-size subset is negatively associated. Indeed, for disjoint coordinate sets $`A,B`$ and increasing test functions $`f`$ on $`A`$ and $`g`$ on $`B`$, the conditional expectation of $`g`$ given the entire vector on $`A`$ depends only on its number $`t`$ of ones. It is nonincreasing in $`t`$: the subset outside $`A`$ is uniform of size total minus $`t`$, and uniform subsets of successive sizes can be coupled as prefixes of a uniform permutation. The conditional expectation of $`f`$ given $`t`$ is nondecreasing in $`t`$ by the same coupling inside $`A`$. The covariance of an increasing and a decreasing function of the same scalar is nonpositive, by expanding the expected product of their differences on two independent copies. This proves the asserted inequality for $`f,g`$.

For two independent negatively associated families, condition on the second. Apply the covariance inequality in the first family for each fixed second vector. The resulting two conditional expectations are increasing functions of disjoint coordinates of the second family, so another application gives the claimed inequality. Iterate over components. Increasing functions of disjoint coordinate blocks preserve the inequality by composition. The covariance inequality for two decreasing functions follows by negating both; the product of nonnegative decreasing indicators is decreasing, so the many-factor inequality follows by induction. Zero-sized samples or empty products give deterministic indicators and cause no exception.

## Odd clique core: logarithmic exposure

Suppose each $`C_i`$ is an odd clique $`K_q`$, $`S=\varnothing`$, and $`\Delta(F)\le\Delta+2-q`$. An odd clique has a $`q`$-total-colouring: on indices modulo $`q`$, give vertex $`x`$ colour $`2x`$ and edge $`xy`$ colour $`x+y`$. The vertex colours are distinct because $`q`$ is odd; at each vertex, the incident edge colours run through all colours except its own. Thus $`k_i(y)=|N(y)\cap V(C_i)|`$.

Fix $`0<\epsilon<1`$ and $`M>0`$. For all sufficiently large odd $`q`$, the following conditions suffice, with no bound on the number of vertices:
```math
\Delta\le q^M,\qquad
\sum_i-\log(1-k_i(y)/q)\le (1-\epsilon)\log q\quad(y\in Y).
```
A summand is infinite when $`k_i(y)=q`$. The product in $`\mu_y`$ is at least $`q^{-1+\epsilon}`$, and $`q-|B_y|\ge q-1`$. A vertex $`y`$ meets at most $`\Delta`$ cliques, each meeting at most $`q\Delta`$ vertices of $`Y`$, so $`D\le q\Delta^2`$. This implies the stated sufficient condition for large $`q`$. For example, for fixed $`0<\rho<1`$, the logarithmic condition follows from $`k_i(y)\le\rho q`$ for all $`i,y`$ and $`\sum_i k_i(y)\le(1-\rho)(1-\epsilon)q\log q`$, since $`-\log(1-x)\le x/(1-\rho)`$ for $`0\le x\le\rho`$. The theorem also allows a nonempty reserve whenever its explicitly measured forbidden-colour sets leave enough expected available colours.

The earlier edge-only gluing criterion uses one extra internal colour for a full odd $`q`$-clique: a total colouring of that clique with exactly $`q`$ colours must use all of them on vertices. Here $`Y`$ chooses colours individually, and the crossing bound in the no-reserve application is $`\Delta+2-q`$ rather than $`\Delta+1-q`$.

## A limit of this palette method

Fix $`0<\rho<1`$ and $`\epsilon>0`$. For arbitrarily large odd $`q`$, there are graphs with these same structural and crossing hypotheses, $`\Delta`$ polynomial in $`q`$, and with maximum logarithmic exposure $`(1+\epsilon)\log q+O(1)`$, for which **no** assignment of permutations on the odd cliques extends to a total colouring with the two disjoint palettes (one common $`q`$-palette for all cliques, the other for all crossing edges). This is not an obstruction to an ordinary $`(\Delta+2)`$-total-colouring without the palette restriction.

Set $`k=\lfloor\rho q\rfloor`$, $`\lambda=-\log(1-k/q)`$, and $`m=\lceil(1+\epsilon)\log q/\lambda\rceil`$. Start with $`m`$ disjoint cliques $`K_q`$. Each of $`r=\lceil2mq/\epsilon\rceil`$ independent vertices in $`Y`$ selects independently a uniform $`k`$-subset of vertices in each clique as neighbours. For any fixed choice of the $`m`$ vertex-colour permutations, the probability that a given $`y`$ misses some colour is at most $`q(1-k/q)^m\le q^{-\epsilon}`$ by a union bound. For fixed permutations the samples for distinct $`y`$ are independent, so the probability that every $`y`$ misses a colour is at most $`q^{-\epsilon r}`$. There are at most $`(q!)^m\le q^{mq}`$ permutations. The union bound over them is at most $`q^{mq-\epsilon r}<1`$. Fix an outcome with no successful permutations. The same conclusion holds for any $`q`$-total-colouring of the cliques, since their vertex colours always form bijections with the common palette.

Let $`b=1+\Delta(F)`$ for that outcome. Attach private leaves in $`Z`$ to each original $`y`$ until it has degree $`b`$. Add a disjoint extra $`K_q`$ with $`b-1`$ pendant leaves at one of its vertices, with these latter leaves in $`Y`$. Now $`\Delta(F)=b`$ and $`\Delta=b+q-2`$: the old clique vertices have crossing degree at most $`b-1`$, the new designated clique vertex attains it, and vertices outside the cliques have degree at most $`b`$. The crossing palette has exactly $`b`$ colours, all incident at each original $`y`$, so those vertices must use the clique palette. Adding leaves has not changed which clique colours they see. The new $`Y`$ vertices have exposure $`-\log(1-1/q)`$; the old ones have $`m\lambda=(1+\epsilon)\log q+O(1)`$. The maximum degree is $`O(q\log q)`$ for fixed $`\rho,\epsilon`$. This verifies the obstruction at equality in the crossing bound with $`S=\varnothing`$.

## Prior art and audit boundary

Molloy and Reed's [general probabilistic additive bound](https://doi.org/10.1007/PL00009820) is prior art for Local Lemma methods in total colouring. [Henderschedt–McDonald–Shan](https://arxiv.org/abs/2507.05548) address large minimum degree, and [Chen–Folz–Shan](https://arxiv.org/abs/2612.08238) give the target bound on sufficiently large graphs with maximum degree at least half the order, up to rounding. The component criterion here imposes neither condition; isolated or pendant vertices can be present, and the degree need not scale with the total graph order. [Recent work on total-colouring separating families and peel certificates](https://mathdiscoveries.org/results/vizing-total-coloring) also does not claim the unrestricted result. [Zhu–Zhou–Xu](https://arxiv.org/abs/2609.19503) discuss the ordinary conjecture, while [Noel](https://arxiv.org/abs/2609.38417) addresses the different, list version. The standard modular clique colouring, negative association and the Local Lemma are not claimed as new. A targeted search did not verify an earlier statement of this exact core-palette criterion or the near-threshold palette obstruction; this is not a priority finding. An alleged unrestricted proof by [Murthy](https://arxiv.org/html/2003.09658v3) has a specific unverified cancellation step, discussed separately; this does not prove no repair exists.

The proof audit checks that samples are uniform for **distinct** colour sets, that they are independent only across components (not colours), that the reserve is fixed first, and that every dependency arises from a shared component. The obstruction quantifies over all common-palette permutations but says nothing about colourings that mix the reserved clique colours onto crossing edges or use different palettes across cliques. Unrestricted ordinary Behzad–Vizing remains open in this work.
