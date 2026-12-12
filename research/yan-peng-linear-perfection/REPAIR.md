# Restoring positions from the reserve

[Embedding theorem](ROBUST.md) · [Primary conflict counts](COUNTS.md) · [Matching lemma](MATCHING.md)

Fix the trimmed primary options obtained in [the preceding step](COUNTS.md). We give every position in $`Z`$ a list of $`2q`$ distinct colors from $`W`$. Recall that $`|Z|\le t\exp(-c q)`$ and $`w=|W|\ge bt/3`$, so $`|Z|/w\le\exp(-c q/2)`$ for large $`t`$. In particular there is ample room even though the reserve is a vanishing fraction of the host.

## 1. Tests on a single list

For each $`u\in Z`$ begin with $`2q`$ uniform independent samples in $`W`$. Test that they are distinct and none is illegal at $`u`$ because of two fixed positions. Also test that no entry forms a conflict with one seed and one primary option. These tests pass with probability $`1-o(1)`$ uniformly, by the illegal fraction bound in [the initial choices](SEED.md) and (6) in [the list estimates](LISTS.md). Indeed at most $`2q^{-10}`$ of the color fraction is excluded in total, and repetitions cost $`O(q^2/w)`$ in probability.

For every pair of retained primary options in the other two positions of a triple through $`u`$, require that at most $`\gamma q`$ entries conflict with it. For colors $`y,z`$ in such a pair we have $`p(y,z)\le\theta`$ by the construction of the lists. Thus $`p_W(y,z)\le6(\theta+T)`$. The number of conflicting entries is binomial with mean $`2q p_W(y,z)`$. Applying the exponential moment at one, subtracting one in numerator and denominator as in the preceding note, bounds the failure probability by $`O(q p_W(y,z))\exp(-c' q)`$ with $`c'>0`$. By (2) of the preceding note the sum of the $`p_W(y,z)`$ here is at most $`500 B q^2`$. Thus all tests in this paragraph also pass together with probability $`1-o(1)`$.

Sample the lists independently with their own tests imposed. In particular, for any nonnegative function of one list the expectation is at most twice its expectation in the original independent samples.

## 2. Avoiding conflicts with a seed and two reserve choices

Whenever two positions $`u,v\in Z`$ have completion $`s\in S`$, forbid the event that some entries of their two lists form a missing triple with $`f(s)`$. By the preceding factor of two per list, its probability is at most

```math
4(2q)^2\,\frac1w\sum_{x\in W} p_W(x,f(s)).
```

For any one position the sum of these probabilities is at most $`16q^2 q^{-10}=o(1)`$ by the seed estimates, since each $`s`$ occurs at most once in its link.

Condition on avoiding all these events. This has positive probability. Moreover, for any event determined by $`j`$ specified lists, the probability after conditioning is at most $`2^j`$ times the probability before conditioning. Here are details. Join forbidden events sharing a list. Given avoidance of any subfamily of other events, each forbidden event of probability $`p`$ has conditional probability at most $`2p`$ by induction on the subfamily size. Indeed its nonneighbors are independent of it collectively, and given avoidance of the nonneighbors the remaining neighbors have conditional probabilities summing to at most $`2\cdot 2\cdot o(1)\lt1/2`$ by induction. This also proves positive avoidance at the next size. For a test event on $`j`$ lists avoid all disjoint events first. Avoidance of the rest has conditional probability at least $`\prod(1-2p)\ge\exp(-4\sum p)\ge 2^{-j}`$ by the small per-list sums. This proves the claim.

We record a consequence used throughout the rest of the proof. Write $`\mathbb E_0`$ for the original independent uniform samples with replacement, and $`\mathbb E_*`$ for the law after both stages of conditioning. A nonnegative function of $`j`$ lists has expectation at most $`4^j`$ times its original expectation. For functions $`Y_i\ge0`$ on **disjoint** groups of at most $`a`$ lists each, and $`\lambda>0`$,

```math
\begin{aligned}
\mathbb E_*\exp(\lambda\textstyle\sum_i Y_i)
&\le\prod_i\left(1+4^a(\mathbb E_0\exp(\lambda Y_i)-1)\right)
\\ &\le\prod_i\left(\mathbb E_0\exp(\lambda Y_i)\right)^{4^a}.
\end{aligned}
\qquad (1)
```

Expand the product of $`1+(\exp(\lambda Y_i)-1)`$ into nonnegative terms, apply the preceding bound and use independence under the original law. This permits concentration estimates without assuming the final lists independent.

A color of $`W`$ appears at most $`q`$ times with high probability simultaneously for all colors. Indeed if some fixed color occurs in at least $`q`$ lists, specify those lists. The probability for this color is at most

```math
\binom{|Z|}{q}(8q/w)^q\le(8\exp(1)|Z|/w)^q
=\exp(-\Omega(q^2))
```

as an upper bound when $`|Z|\ge q`$. The right side is superpolynomially small.

## 3. Pair bounds

A primary pair whose completion is in $`Z`$ has already been checked in Section 1. If a pair of choices has at least one reserve color $`x`$, then $`p(x,y)\le T`$ and $`p_W(x,y)\le12T`$ by [the initial choices](SEED.md). The number of conflicting options at a primary completion is at most $`L`$ by (5) of [the list estimates](LISTS.md). At a reserve position the probability of more than $`L`$ conflicting entries is superpolynomially small for any fixed pair of colors. Indeed the original law gives at most $`\binom{2q}{\lceil L\rceil}(12T)^{\lceil L\rceil}`$, and conditioning costs a factor of at most four. Since $`L=o(q)`$, all size-three conflict counts per pair are at most $`\gamma q`$ simultaneously with high probability.

## 4. Degree bounds

Fix any position $`u\in U`$ and color $`x\in X\cup W`$, irrespective of whether it will occur there. We bound contributions to the conflict count at this choice from the link of $`u`$. This uniformity lets us avoid conditioning on the occurrence of a particular slot.

**One other reserve position.** For each pair $`v\in Z,z\in U\setminus Z`$ in the link, let $`Y_v`$ count conflicting choices with the reserve list at $`v`$ and the retained primary options at $`z`$. For any given reserve entry $`y`$, its contribution is at most $`L`$ by (5) of the list estimates applied to $`M(x,y)`$. The total mean under the original law satisfies

```math
\sum_v\mathbb E_0 Y_v
=2q\sum_{\{v,z\}}\sum_{a\in P_z} p_W(x,a)
\le 2B q^2.
```

Indeed each $`z`$ occurs once at most, each primary color is used at most $`q`$ times, and (1) of the initial choices bounds the row sum. Within one list under the original law the contributions per entry are independent. At parameter $`1/L`$ the original exponential moment for each list is at most $`\exp((e-1)\mathbb E_0Y_v/L)`$ by convexity. By (1) here with $`a=1`$, the total exceeds $`100 B q^2`$ with probability at most $`\exp(-c' q^2/L)`$.

**Two other reserve positions.** For each pair $`v,z\in Z`$ in the link, let $`Y_{vz}`$ count conflicting ordered choices from the two lists. The original mean per pair is at most $`8 B q^2/t`$ by the bound on missing pairs inside $`W`$ through $`x`$ in (1) of the initial choices.

For every fixed pair, $`Y_{vz}>L`$ has superpolynomially small probability. To see this under the original law, view conflicting entry pairs as edges of a bipartite graph on $`2q+2q`$ slot indices. More than $`L`$ edges use at least $`2\sqrt L`$ nonisolated vertices, so a spanning forest of the nontrivial components contains at least $`\sqrt L`$ edges. A specified forest of $`h=\lfloor\sqrt L\rfloor`$ edges has probability at most $`(12T)^h`$ by revealing each tree from a root, since each parent color has at most $`12Tw`$ missing partners in $`W`$ through $`x`$. The number of choices is at most $`(4q^2)^h`$. The resulting bound is $`\exp(-\Omega(q^{1.15}))`$, and conditioning costs at most sixteen.

Truncate these variables at $`L`$. Their total original mean is at most $`8 Bq^2`$, and their list pairs are disjoint by linearity. Apply convexity and (1) with $`a=2`$ at parameter $`1/L`$. The probability their sum exceeds $`1000 Bq^2`$ is at most $`\exp(-c' q^2/L)`$. The truncation error remains superpolynomially small over all tests.

Both estimates hold simultaneously over $`u,x`$ by a union bound. For two other primary positions we already have bounds $`1000 B q^2`$ through each retained primary choice and $`500B q^2`$ for every reserve color at every position by [the primary conflict counts](COUNTS.md). The total is below $`K_0 q^2`$ in either case. This proves all the assertions used at the end of the [embedding proof](ROBUST.md).
