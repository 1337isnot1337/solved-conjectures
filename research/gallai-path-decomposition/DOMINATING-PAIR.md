# The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). Its bound is # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). \lfloor(N'+1)/2\rfloor=N'/2`$. The # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). N'`$ odd vertices exhaust all # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). N'`$ available path endpoints, so there are no cycles, every odd vertex has exactly one endpoint, and $`x`$ has none. Trim # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). Its bound is # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). \lfloor(N'+1)/2\rfloor=N'/2`$. The # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). N'`$ odd vertices exhaust all # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). N'`$ available path endpoints, so there are no cycles, every odd vertex has exactly one endpoint, and $`x`$ has none. w`$ from its paths and discard the dummy vertex, if present; it has no base edges. Every old vertex can gain at most one endpoint from its spoke, and $`x`$ has no spoke and no endpoint. This is the required partition.

Orient the endpoint multigraph as before, with the extra rule that if $`x`$ is an endpoint, orient its component towards $`x`$. This guarantees that no base path needs a starting spoke at $`x`$. The forced orientation causes at most one additional source in $`C`$. More precisely the number of sources in $`C`$ is at most $`\lfloor(c+1)/2\rfloor`$: except for possibly one source paired with $`x`$, every such source belongs to a component whose two ends are in $`C`$. Use the same labels on all other vertices and the same extensions. This gives $`f=0`$ and $`z\ge\lceil(c-1)/2\rceil`$. Here $`d_u+d_v=N-1+c`$, so the extra one-vertex term exactly pays for the weaker transit threshold. After splitting excess transits as before, the objective is at most $`N/2`$, with denominator at most two. 


## Arbitrarily many odd-degree undominated vertices

More generally, write $`U`$ for the private vertices adjacent to neither mark and $`u_0=|U|`$. The bound still holds if the private graph has a path partition with endpoint multiplicities at most two everywhere and at most one at every vertex of $`U`$. In particular this applies when all vertices of $`U`$ have odd degree in the private graph, by Bucić–Montgomery's endpoint corollary and parity. It also allows one even vertex of # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). Its bound is # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). \lfloor(N'+1)/2\rfloor=N'/2`$. The # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). N'`$ odd vertices exhaust all # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). N'`$ available path endpoints, so there are no cycles, every odd vertex has exactly one endpoint, and $`x`$ has none. Trim # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). Its bound is # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). \lfloor(N'+1)/2\rfloor=N'/2`$. The # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). N'`$ odd vertices exhaust all # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. Use an even number # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N'`$ of base vertices: if # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. N`$ is odd, include one dummy isolated vertex in the base for this auxiliary application. The old vertices other than # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. x`$, and also # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. If # The shared-terminal inequality for a dominating pair

**Partial result for [Gallai's path decomposition conjecture](README.md).** Let $`S=\{u,v\}`$ in the [shared-terminal model](SHARED-TERMINALS.md). Suppose every private vertex is adjacent to at least one of $`u,v`$. Neither one needs to be universal. Then the exact asymptotic rate satisfies $`\lambda\le N/2`$, where $`N=|V(H)\setminus S|`$. The graph induced by the private vertices is arbitrary.

For a local profile write $`f`$ for free paths and $`z`$ for transits. Let $`d_u,d_v`$ denote the numbers of private neighbors of the two marks. The ray counts are $`d_u-z,d_v-z`$, since every spoke is used on exactly one piece and the marks are never internal. Thus the two-mark pattern objective is
```math
f+\max\left\{z,\ d_u/2,\ d_v/2,\ (d_u+d_v)/2-z\right\}.
```
This equality also holds for averaged profiles. Put $`C=N_H(u)\cap N_H(v)\setminus S`$ and $`c=|C|`$, so $`d_u+d_v=N+c`$. It is enough to build a local partition with $`f=0`$ and $`z\ge c/2`$: if necessary split transits at private vertices and average to lower $`z`$ to $`N/2`$. Since $`c\le N`$ and splitting does not create free pieces, the resulting objective is at most $`N/2`$.

Apply [Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), the Lovász endpoint corollary, to the private graph. It partitions its edges into paths whose endpoint multigraph has maximum degree two. Orient the paths in that multigraph so each vertex has at most one incoming and one outgoing path. Orient each nontrivial path component to start outside $`C`$ if either end is outside $`C`$. Orient cycles cyclically. There are at most $`\lfloor c/2\rfloor`$ vertices of $`C`$ that have an outgoing but no incoming path: each such vertex uses a component with two distinct ends in $`C`$.

At each private vertex $`x`$ choose a label $`\ell(x)\in\{u,v\}`$ adjacent to $`x`$. A vertex outside $`C`$ has a forced label. Along each directed run in $`C`$, carry the label of its predecessor into the run if there is one, otherwise choose either label. On a directed cycle entirely in $`C`$ use a constant label. Thus whenever an oriented base path runs from $`y`$ to $`x\in C`$, its endpoints have equal labels. Extend every oriented base path at its start $`y`$ by the spoke from $`\ell(y)`$. If it ends at $`x\in C`$, extend it at that end by the spoke from the other mark. The latter is free: the only possible outgoing path from $`x`$ uses $`\ell(x)=\ell(y)`$, not the other spoke. The result is a simple transit; no added spoke is repeated. Every vertex of $`C`$ with an incoming path contributes one such transit. For each isolated vertex of the endpoint multigraph in $`C`$, use its two still unused spokes as one transit. Count all remaining spokes singly as rays.

Every nonempty private path received at least its starting spoke, so $`f=0`$. The only vertices of $`C`$ not producing a transit are the at most $`\lfloor c/2\rfloor`$ sources identified above. Therefore $`z\ge\lceil c/2\rceil`$, which proves the objective bound. In particular a counterexample to the shared-terminal inequality with exactly two marks must have a private vertex adjacent to neither. The argument uses no hypothesis on the private edge structure or its degrees.

This is a statement about the amplified rate. It does not assert the exact finite Gallai count for a single graph with a dominating pair. Nor does it handle larger non-uniform marked sets.

## An exact finite consequence at even copy counts

The construction uses a local mixture with denominator dividing two. If the chosen transit count is at most $`N/2`$, no mixture is needed. Use integral counts of transits with rays attached at either end up to capacity, then pair the remaining same-mark rays fractionally, with denominator at most two. If the transit count must be lowered to a half-integer $`N/2`$, mix the two adjacent counts. Now each side's ray count is at most the transit count, so every ray attaches and doubling the counts gives integral template coefficients. Thus in both cases the slot-matching template can be built with just two local copies.

For every even $`r\ge6`$, take $`r/2`$ cyclic replicas of this template. Each pattern uses at most three local pieces, so the [cyclic lift](SHARED-TERMINALS.md#an-exact-asymptotic-rate) makes them simple. This gives at most $`rN/2`$ paths before restoring the optional shared edge $`uv`$. Put that edge in a singleton path if present. The whole graph has $`rN+2`$ vertices, so this proves the ordinary Gallai ceiling for these amplified hosts. The proof does not give the one-copy statement.

## Allowing one undominated private vertex

Suppose exactly one private vertex $`x`$ is adjacent to neither mark. The same conclusion, including the finite even-copy result, holds unconditionally.

First find a path partition of $`B`$ with endpoint multiplicities at most two and at most one at $`x`$. If $`x`$ is odd, the usual Lovász–Bucić–Montgomery corollary gives this by endpoint parity. x`$ is even, take the parity augmentation in that corollary but omit the spoke from the added vertex $`w`$ to $`x`$. w`$, are all odd: the number of odd vertices must be even. Apply [Lovász's path-cycle theorem, as stated by Bucić–Montgomery](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20). N'`$ available path endpoints, so there are no cycles, every odd vertex has exactly one endpoint, and $`x`$ has none. w`$ from its paths and discard the dummy vertex, if present; it has no base edges. Every old vertex can gain at most one endpoint from its spoke, and $`x`$ has no spoke and no endpoint. This is the required partition.

Orient the endpoint multigraph as before, with the extra rule that if $`x`$ is an endpoint, orient its component towards $`x`$. This guarantees that no base path needs a starting spoke at $`x`$. The forced orientation causes at most one additional source in $`C`$. More precisely the number of sources in $`C`$ is at most $`\lfloor(c+1)/2\rfloor`$: except for possibly one source paired with $`x`$, every such source belongs to a component whose two ends are in $`C`$. Use the same labels on all other vertices and the same extensions. This gives $`f=0`$ and $`z\ge\lceil(c-1)/2\rceil`$. Here $`d_u+d_v=N-1+c`$, so the extra one-vertex term exactly pays for the weaker transit threshold. After splitting excess transits as before, the objective is at most $`N/2`$, with denominator at most two. 


## Arbitrarily many odd-degree undominated vertices

More generally, write $`U`$ for the private vertices adjacent to neither mark and $`u_0=|U|`$. The bound still holds if the private graph has a path partition with endpoint multiplicities at most two everywhere and at most one at every vertex of $`U`$. In particular this applies when all vertices of $`U`$ have odd degree in the private graph, by Bucić–Montgomery's endpoint corollary and parity. U`$, by the preceding parity augmentation.

Orient the endpoint multigraph as follows (its edges represent whole base paths):
- If a path component has no end in $`U`$, orient as before, starting outside $`C`$ when possible. Cycles orient cyclically; they cannot meet $`U`$.
- If exactly one end is in $`U`$, orient towards it.
- If both ends are in $`U`$ and some internal vertex is in $`C`$, orient both arms out of one such pivot. Give the pivot's two outgoing paths different starting labels. Each of its spokes is used once.
- If both ends are in $`U`$ and no vertex is in $`C`$, remove the first path of either orientation and leave it as a free piece. Orient the rest towards the opposite end.

Thus only $`f`$ components of the final kind produce a free piece, with $`2f\le u_0`$. On the directed arms, choose labels and attach spokes as before, following the starting label of the arm from a pivot. A vertex of $`C`$ supplies a transit whenever it receives an incoming path or is isolated in the endpoint multigraph. The exceptions are: one source for each component ending twice in $`C`$, one source for each component ending in $`C`$ and $`U`$, and one pivot for each two-$`U`$ component that uses a pivot. If the three counts are $`b_1,b_2,b_3`$, these groups use at least $`2b_1+b_2+b_3`$ distinct vertices of $`C`$ and $`b_2+2b_3+2f`$ distinct vertices of $`U`$. Therefore
```math
z\ \ge\ c-(b_1+b_2+b_3)\ \ge\ (c-u_0)/2+f.
```
Now $`d_u+d_v=N-u_0+c`$ and $`\max(d_u,d_v)\le N-u_0`$. If needed, split transits and average to reduce $`z`$ to $`N/2-f`$. This does not move below the necessary lower bound: $`4f\le2u_0\le N+u_0-c`$. The four terms of the two-mark objective are then all at most $`N/2`$. The same two-copy denominator works: in the half-integer mixing case each mark degree is at most $`N-u_0\le N-2f=2z`$, so no leftover rays need pairing after attaching to transits. The $`f`$ free pieces go to patterns individually. Hence the finite even-copy bound survives too. This leaves open the obstruction from several undominated even-degree vertices, which may have to appear twice in the endpoint multigraph.

[Reproducible checks](verify_endpoint_representatives.py).
