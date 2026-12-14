# Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion claim, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call the common-predecessor property $`S_q`$: each set of $`q`$ vertices has a common predecessor outside it (Schütte's property). For fixed $`q\ge2`$ and every sufficiently large odd $`n`$ there is a regular circulant tournament on $`n`$ vertices in which deleting any proper set of at least $`q`$ vertices lowers minimum out-degree by at least $`q`$. The same construction can handle a logarithmically growing $`q`$. Thus even at the exact Bermond–Thomassen degree there need not be a cycle that can be deleted at a cost of only two outgoing edges per remaining vertex.

## Random regular circulants

On $`\mathbb Z/n\mathbb Z`$, choose independently one of each pair $`\{a,-a\}`$ of nonzero differences, uniformly, and send an arc $`u\to v`$ if $`v-u`$ is chosen. This is a tournament of constant out-degree $`d=(n-1)/2`$.

Fix a $`q`$-set $`T`$. Exclude its members and the solutions to $`2u=t+t'`$ for distinct # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion claim, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call the common-predecessor property $`S_q`$: each set of $`q`$ vertices has a common predecessor outside it (Schütte's property). For fixed $`q\ge2`$ and every sufficiently large odd $`n`$ there is a regular circulant tournament on $`n`$ vertices in which deleting any proper set of at least $`q`$ vertices lowers minimum out-degree by at least $`q`$. The same construction can handle a logarithmically growing $`q`$. Thus even at the exact Bermond–Thomassen degree there need not be a cycle that can be deleted at a cost of only two outgoing edges per remaining vertex.

## Random regular circulants

On $`\mathbb Z/n\mathbb Z`$, choose independently one of each pair $`\{a,-a\}`$ of nonzero differences, uniformly, and send an arc $`u\to v`$ if $`v-u`$ is chosen. This is a tournament of constant out-degree $`d=(n-1)/2`$.

Fix a $`q`$-set $`T`$. Exclude its members and the solutions to $`2u=t+t'`$ for distinct $`t,t'\in T`$. This rules out at most $`q+\binom q2`$ candidates, since $`n`$ is odd. For each remaining $`u`$, its $`q`$ demands use distinct sign variables, and it dominates $`T`$ with probability $`2^{-q}`$. For a fixed candidate $`u`$ the variables overlap those of at most $`2q^2`$ other candidates: each overlap has the form $`t-u=\pm(t'-w)`$ with $`t,t'\in T`$ and determines $`w`$. Greedily select at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates with no overlaps. Their trials are independent. The union bound gives failure probability at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
This tends to zero for fixed $`q`$. For $`q=\lfloor\log_2 n-5\log_2\log_2 n\rfloor`$, the log of the binomial factor is $`O((\log n)^2)`$ and the negative log of the second factor is at least a positive constant times $`(\log n)^3`$. This follows from $`2^{-q}\ge (\log_2 n)^5/n`$ and the displayed independent-family bound. So this growing choice also works with probability tending to one. A tournament with $`S_q`$ has $`S_j`$ for all $`1\le j\le q`$ by extending each smaller set.

## Loss after deleting a proper vertex set

Let the deleted set $`U`$ have size $`s\ge q`$. The number of arcs entering $`U`$ from outside is $`sd-\binom s2=s(n-s)/2`$ by regularity. For $`s\ge2q-1`$, some remaining vertex loses at least $`q`$ neighbors by averaging. For $`q\le s\le2q-2`$, choose a vertex in $`U`$ with induced out-degree at least $`\lceil(s-1)/2\rceil`$. Take this vertex and all vertices of $`U`$ it does not beat. This set has at most $`q`$ elements, and no vertex of $`U`$ outside it can beat the chosen vertex. Extend it to a $`q`$-set in $`U`$. Its common predecessor must be outside $`U`$ and loses at least $`q`$ outgoing edges on deletion.

Choose orders $`n\equiv3\pmod4`$, so $`d=2k-1`$ for an integer $`k`$. In the growing construction, simultaneously for $`1\le t\le\lfloor(q-1)/2\rfloor`$, any proper union of $`t`$ disjoint cycles has size at least $`3t\ge2t+1`$ and the preceding argument with $`S_{2t+1}`$ shows loss at least $`2t+1`$ at some surviving vertex. This defeats precisely the raw residual-degree induction. These tournaments still have the requested packing by [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740).

## Many witnesses to the degree loss

In the same random construction each triple has an independent candidate family of size at least $`(n-6)/19`$. The successful trials, each with probability $`1/8`$, have mean at least $`(n-6)/152`$. By the binomial Chernoff bound the chance of fewer than half the mean is exponentially small; half the mean exceeds $`n/400`$ for large $`n`$. A union bound over the triples and intersection with the growing-parameter event gives one tournament with both properties.

For $`s=3`$ or $`s=4`$, a fixed triple in $`U`$ has at least $`n/400-1`$ common predecessors outside $`U`$, since at most one vertex of $`U`$ is outside the triple. For $`s\ge5`$, if $`h`$ remaining vertices each lose at least three outgoing arcs, the same exact cut count gives
```math
s(n-s)/2\le 2(n-s)+(s-2)h,
\qquad h\ge (n-s)(s-4)/(2(s-2))\ge(n-s)/6.
```
In all cases at least $`(n-s)/500`$ surviving vertices lose three or more outgoing arcs for sufficiently large $`n`$. Allowing only a bounded number of exceptions after deleting a fixed-length cycle therefore does not repair this induction.

The common-predecessor property and earlier constructions are due to Schütte's tournament problem and the work of Erdős and [Graham and Spencer (1971)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F6DDB2DE033EE8AD7B5E9BE0EBEDE0D6/S0008439500057842a.pdf/div-class-title-a-constructive-solution-to-a-tournament-problem-div.pdf). The argument here uses independent signs on circulant differences and exact regular cut counts. No priority is asserted for the degree-loss obstruction.
