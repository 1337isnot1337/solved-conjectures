# The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Letzter, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

[Reproducible checks](verify_endpoint_representatives.py).
