# Rank-dependent polynomial selectors on adjacent layers

Fix a finite ring $R$ and integers $d,b\ge0$. In each direction and at each edge rank, allow an arbitrary selector based on the values of $b$ multilinear polynomials of degree at most $d$ in the other bits, with coefficients in $R$. The polynomials and the selector can change with the rank, direction, and dimension. There is no restriction on the number of linear syndrome states used to define such polynomials.

**Proposition.** Fix $0<\eta<1/2$ and $\varepsilon>0$. If $w/n\in[\eta,1-\eta]$ and the two model densities at ranks $w,w+1$ sum to at least $1+\varepsilon$, a positive fraction of the ambient edges in those two ranks must be deleted to eliminate all full squares there. The fraction is uniform in the rank and the polynomials for sufficiently large $n$, depending only on the fixed parameters.

It follows that in any fixed central band of $q$ edge ranks, square-free selectors of this form have density sum at most $\lceil q/2\rceil+o(1)$. In particular they cannot realize the strict excess required by the [band criterion](weight-band-transplantation.md). The proof extends the [directional polynomial bound](directional-polynomial-selectors.md) to independent selectors on adjacent ranks.

## Two ordered count rules at fixed weights

Order the free coordinates of a cube. Say a selector is an ordered count rule when in direction $i$ it depends only on the numbers of ones before and after $i$. Allow one such rule on each of the two ranks. If the mean of their two rank densities exceeds $1+\varepsilon$, a positive proportion of directions $i$ have the sum of their individual densities at least $1+\varepsilon/2$, since each sum is at most two.

Choose two of those directions $i<j$ so that the blocks before $i$, between $i,j$, and after $j$ are all of sizes bounded below by a positive multiple of the dimension. This is possible by trimming the ends and choosing a sufficiently separated pair in the remaining positive fraction. In a square of bottom weight $w$ with these axes, the mean of each parallel indicator is its rank mean conditioned on the other axis taking bit zero for the lower edge and one for the upper edge. Each conditioning changes the mean by $O(n^{-1/2})$. Indeed the conditioned bit lies in a block of linear size $m$, and conditional on its block count $U$ the probability of that bit being one is $U/m$. The block count on the weight layer has variance at most $m$. Cauchy–Schwarz and the fact that the conditioning probabilities are bounded away from zero give the estimate. The union bound gives probability at least $\varepsilon/4$ for both parallel edges in either direction, for large dimension.

At fixed outside weight $w$, the survival event for direction $i$ depends only on the count $S$ before $i$, and for direction $j$ only on the count $T$ before $j$ excluding $i$. Restrict both to windows of fixed multiple of $\sqrt n$ about their means, retaining a positive marginal probability by Chebyshev's inequality. Write $a,c,e$ for the lengths of the three blocks. The joint law is

```math
\Pr(S=s,T=t)=\frac{\binom as\binom c{t-s}\binom e{w-t}}{\binom{n-2}w}.
```

On the two windows this joint probability is bounded below by a constant times the product of the marginals. This is the Stirling estimate in the [ordered count proof](directional-polynomial-selectors.md#rules-based-on-counts-on-either-side-of-a-coordinate). Each block has linear size and central proportion. The entropy expansion about $w/(n-2)$ has cancelling linear terms and uniformly bounded quadratic terms in these windows. Thus the joint mass is bounded below by a constant times $1/n$, and the marginal masses are each bounded above by a constant times $1/\sqrt n$. Summing over both surviving count sets gives a full square. This proves the needed exact half-sum bound for square-free ordered count rules on adjacent central ranks.

## Comparing the parallel-slice weights

Fix a block of $m$ directions in an $n$-cube. Choose a uniform edge of rank $w$ whose direction is in the block, and let $y$ be its bits outside the block. Their law, independent of the chosen direction in the block, is

```math
\mu_w(y)=\frac{\binom{m-1}{w-|y|}}{\binom{n-1}{w}}.
```

For central adjacent ranks, the total variation distance between $\mu_w$ and $\mu_{w+1}$ is $O_\eta(m^{-1/2})$, uniformly in $n\ge m$. Under $\mu_w$, put $U=w-|y|$. It has a hypergeometric distribution with mean $(m-1)w/(n-1)$ and variance at most $m$. Up to a set of probability $O_\eta(1/m)$ under either law, $U/(m-1)$ lies in $[\eta/2,1-\eta/2]$ for large $m$. For the second law, apply the same count estimate to $U+1$.

On this central interval the likelihood ratio is

```math
\frac{\mu_{w+1}(y)}{\mu_w(y)}
=\frac{m-1-U}{U+1}\frac{w+1}{n-1-w}.
```

At the mean of $U$ this differs from one by $O_\eta(1/m)$, and its derivative as a function of $U$ is $O_\eta(1/m)$. Thus the mean absolute discrepancy on the central set is $O_\eta(m^{-1/2})$. Adding the two tail probabilities proves the variation bound. In particular, except on the same small tail, the lower rank inside the block is itself central with a parameter depending only on $\eta$.

## Ramsey restrictions and the deletion bound

We first prove the exact adjacent-rank bound under the assumption that the model on the two ranks has no full square there. Call coefficients of degree $j$ ordered if, for each fixed direction and polynomial, the coefficient on a support of size $j$ depends only on how many of its coordinates precede the distinguished direction. Use this definition for the polynomial lists of both ranks. If all degrees above $j$ are ordered, that remains true after fixing some coordinates. The new coefficient on a support is the sum of its extensions by subsets of the fixed ones. Its number of coordinates before the direction is additive under this extension.

Induct down the degrees, in the form of a proof by induction on $j$ of the bound when degrees above $j$ are already ordered. At $j=0$ the selectors are ordered count rules, since active monomials of each ordered type can be counted from the two bit counts. Assume the bound is known at $j-1$, uniformly at each prescribed centrality parameter and error. Choose a block size $m$ large enough for that bound with centrality parameter $\eta/3$ and error $\varepsilon/4$. Increase $m$ so that the slice-weight tail and variation errors are small in terms of $\varepsilon$.

Color each $(j+1)$-set by the coefficients on the complements of each distinguished coordinate, in increasing order of the distinguished coordinate. Include all polynomials of both ranks in this tuple. The color set is finite independently of $n$. Hypergraph Ramsey gives homogeneous blocks of size $m$. Greedily remove such blocks, leaving at most a bounded number of directions. Inside a block the internal degree-$`j`$ coefficients are ordered by the distinguished coordinate's rank. Freeze any outside assignment. Higher-degree terms contribute ordered coefficients by the restriction rule above. The induction hypothesis applies to every resulting slice with central lower rank $U$.

For each block, its two original densities are the conditional rank means over the outside assignments with laws $\mu_w,\mu_{w+1}$. Use $\mu_w$ for both at cost $O_\eta(m^{-1/2})$ by the variation bound. The exceptional noncentral assignments cost $O_\eta(1/m)$. Averaging the induction bound now gives a sum at most $1+\varepsilon/2$ for the block, by the choice of $m$. A uniform edge at either rank has uniform direction. The leftover directions have a vanishing fraction, so the overall sum is at most $1+\varepsilon$ for sufficiently large $n$. This completes the induction.

For robustness choose a fixed dimension $L$ large enough for the exact bound with error $\varepsilon/2$ and central local rank $t=\lfloor(L-2)/2\rfloor$. Choose $L$ uniform free coordinates and a uniform outside assignment of weight $w-t$, which is feasible for large $n$. The mean densities of the model at local ranks $t,t+1$ are the original two rank densities, by permutation symmetry. If a square-free comparison differs by no deletions in those two ranks in the sampled face, their model restriction is square-free there and has sum at most $1+\varepsilon/2$. Since the sum is always at most two, if the original sum is at least $1+\varepsilon$ the probability of a face with a deletion is bounded below.

The expected number of deletions in the sampled ranks is the sum of their two finite ambient edge counts times the corresponding deletion fractions in the two original ranks, again by symmetry. It is at least the probability of any deletion. The original ranks have comparable ambient edge counts in the prescribed central range. This gives a positive fraction of deletions in their union and proves the proposition.
