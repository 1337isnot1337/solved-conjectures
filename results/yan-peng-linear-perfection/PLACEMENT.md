# Two estimates for partial placements

[Spanning lemma and notation](NEAR.md) · [Placing the core](CORE.md) · [Completing the embedding](STARS.md)

## 1. Weighted loads in a product space

Work with finitely many independent random variables. Use a finite family of hard exclusions, each an event on specified variables. The **cost** of an event on $`j`$ variables is $`2^j`$ times its probability. If the sum of costs through any variable is at most $`1/16`$, avoidance has positive probability. After conditioning on avoidance any event on $`j`$ variables has probability at most $`2^j`$ times its original probability. This follows by the same induction as for [injections](QUADRATIC.md#3-a-conditional-bound-for-injections), now with independence from disjoint variables. Indeed after conditioning on the disjoint exclusions the loss in the denominator from the others is at most a factor $`\exp(2j/16)`$ by induction and the product rule.

Here is a useful way to add exclusions. A record consists of an event on between one and $`b`$ variables, a weight in $`(0,1]`$ and a bin. Let $`m`$ bound the sum of weight times probability in any bin, and let $`M`$ bound the same sum through any variable, over every bin. On outcomes avoiding the hard exclusions, suppose in each bin any variable belongs to at most $`d`$ realized records. We want realized weight at most $`a>0`$ per bin.

For fixed $`a,b,d`$ the new exclusions can have arbitrarily small total cost per variable in either of the following regimes.

* Both $`m`$ and $`M`$ are sufficiently small.
* Each individual weight is at most a sufficiently small $`\theta=\theta(a,b,d)>0`$, $`m=o(1)`$ and $`M=O(1)`$. The bound on $`M`$ may depend on the already fixed $`\theta`$.

**Proof.** In a bin use levels $`(2^{-i-1},2^{-i}]`$ for $`i\ge0`$. Let $`h_i`$ be the sum of record probabilities in level $`i`$ there. Put $`B=2^b`$, $`L=16B`$ and choose $`\eta>0`$ with $`2bd\eta<a/2`$. Forbid every simultaneous occurrence of

```math
s_i=\left\lceil L h_i+\eta\,2^i/(i+1)^2\right\rceil
```

records from that level on disjoint variable sets. In a hard-exclusion-free outcome a greedy disjoint selection removes at most $`bd`$ realized records per selection. Thus avoidance leaves total weight at most

```math
bd\sum_{i\ge0}2^{-i}\left(Lh_i+\eta\,2^i/(i+1)^2\right)
\le bd(2Lm+2\eta)\le a
```

for small enough $`m`$. For a particular record the sum of costs of new exclusions involving it is at most $`B`$ times its probability times

```math
\frac{(Bh_i)^{s_i-1}}{(s_i-1)!}\le 2^{-(s_i-1)}.
```

Indeed the remaining records are unordered and the probability of each disjoint choice factors. For $`s_i\ge2`$ use $`h_i\le s_i/L`$ and $`u!\ge(u/\exp(1))^u`$. The factor is one at $`s_i=1`$. At each variable the sum of record probabilities on level $`i`$ is at most $`2^{i+1}M`$. Since

```math
\sum_i 2^i\,2^{-\eta 2^i/(i+1)^2}<\infty,
```

this proves the first assertion. For the second choose $`\theta`$ so small that every occupied level requires at least two records. On fixed levels $`h_i\le2^{i+1}m=o(1)`$, so the factorial bound tends uniformly to zero there. The summable bound handles the tail. This proves the assertion, including the conditional probability guarantee if all exclusions together meet the cost bound.

## 2. Color loads from a random partial injection

Use the notation $`p,T_e`$ of the [spanning lemma](NEAR.md). A random partial injection $`f`$ has the following property for a fixed $`K\ge1`$,

```math
\Pr(g\subseteq f)\le(K/t)^{|g|}
\qquad\text{for every fixed partial injection }g.
\qquad (1)
```

Fix a positive constant $`\lambda`$. For a color $`y`$ with $`p(y)\le\lambda/t`$, consider also any prescribed map $`W`$ assigning distinct colors other than $`y`$ to at most $`r\lceil\log t\rceil`$ positions. We claim that with probability tending to one, **simultaneously** over such $`y,W`$ for which $`f,W,\{y\}`$ have disjoint colors and $`f,W`$ have disjoint positions, one has

```math
\sum_{e:\,|T'_e|\lt r}p(T'_e,y)\le H\lambda t,\qquad
T'_e=(f\cup W)(e\cap\mathop{\mathrm{dom}}(f\cup W)),
\qquad (2)
```

where $`H`$ depends only on $`K,r`$. In particular $`W`$ can be empty.

For a fixed test, expand an upper bound as a positive sum. On each edge take the entries of $`W`$ there and **any** partial injection from the other positions of the edge to colors disjoint from $`W,y`$, retaining at most $`r-1`$ entries in all. Use coefficient $`p`$ on these colors together with $`y`$, times the indicator of the requested random entries. All terms in (2) occur in this sum. In the $`l`$-th power with $`l=\lceil(\log t)^3\rceil`$, drop mutually inconsistent terms and bound the expectation by (1) on the union. Build a term one edge at a time, charging $`K/t`$ only for each **new** random assignment.

Here are uniform bounds for the sum of the next factors. There are $`O_r(l+\log t)`$ fixed positions, comprising both $`W`$ and previously requested random assignments. When a term uses some fixed positions, their colors are determined. It can omit previous random assignments, which only enlarges our bound. For a set of fixed entries with colors $`Z`$ actually used on the edge, summing over new assignments costs at most

```math
(1+K)^r p(Z,y)
```

by (1) of [the spanning lemma](NEAR.md). For zero fixed entries there are at most $`t^2`$ edges, giving $`O_{K,r}(\lambda t)`$. For one fixed entry, each position is in at most $`t`$ edges and the fixed colors are distinct. Hence the bound is again $`O_{K,r}(\lambda t)`$ by $`\sum_x p(x,y)=t p(y)`$. Two or more fixed entries leave only $`O_r((l+\log t)^2)`$ edges by linearity, with bounded cost each, including the choices of which fixed positions are used. The total is at most $`H\lambda t/2`$ for large $`t`$ and a suitable $`H`$. Iteration and Markov's inequality give probability at most $`2^{-l}`$ of exceeding the desired bound on a compatible test. There are only $`\exp(O_r((\log t)^2))`$ tests. This proves (2).

## 3. Adding groups of leaves

Suppose a fixed $`f`$ satisfies (2). Add groups of leaves, each group on at most $`r`$ colors, with disjoint groups outside the colors already used. A group has an independent random placement, injective within the group, with probability at most $`K'/t`$ for any specified member at a specified position. We condition on exclusions as in Section 1, so a test on $`j`$ groups loses at most a factor $`2^j`$ in probability. Assume that after conditioning the map is injective with disjoint new and old positions. For this estimate consider only edges meeting each new group in at most one position. For a free color $`y`$ with $`p(y)\le\lambda/t`$, the sum on the left of (2), now with the enlarged map in place of $`f\cup W`$ and only these edges, is at most $`H'\lambda t`$ simultaneously with high probability. Here $`H'`$ depends only on $`H,K',r`$.

To see this, expand the $`l'=\lceil\log t\rceil`$ power as before, taking all fixed $`f`$ entries of the edge and specifying arbitrary additional entries from distinct groups. When first using a group specify its **whole** placement and charge twice its unconditioned probability. Drop inconsistent specifications. This bounds each joint probability by Section 1. Previously used groups fix a map $`W`$ of at most $`r l'`$ entries. Include all those entries on the next edge, since the specification is counting the actual contribution there. Formally, each factor specifies the full set of new entries on its edge, and in estimating a product we retain only histories consistent with those exact sets, but ignore negative requirements for the probability bound. Every fresh group occurs just once on the edge, so summing over its possible placements at that occurrence costs at most $`2K'/t`$. By the same summation over new colors the next factor costs at most $`(1+2K')^r H\lambda t`$, using (2) for this $`W`$. This also covers the initial factor. Choosing $`H'=16(1+2K')^r H`$ gives a failure probability at most $`16^{-l'}`$ per color, as required.
