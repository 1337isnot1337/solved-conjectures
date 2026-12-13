# Bollobás–Eldridge–Catlin: mean degree deficit certifies the part budget

**Status:** Proved new exact structured packing criteria using total degree deficit, rather than a count of vertices separated from the cap by a fixed fraction. Direct written self-audit only; no independent review, Lean, priority claim or unrestricted resolution.

For degree caps plus one $`A,B`$ and order $`n\ge AB-1`$, define

~~~math
D_H=\sum_{v\in V(H)}(A-1-d_H(v)),\qquad D_F=\sum_{v\in V(F)}(B-1-d_F(v)).
~~~


Assume every source neighborhood misses at most $`CA`$ pairs for fixed $`C`$, with the analogous $`CB`$ bound on F when stated below. Both caps are sufficiently large.

1. **Asymmetric criterion.** For comparable caps, assume F is additively near-regular at cap $`B-1`$ and has the stated fixed linear defect. Then $`D_H\ge K n`$ for a sufficiently large fixed K suffices for packing. There need not be any population separated by a fixed fraction from the source cap. Thus under these local hypotheses a counterexample must have **bounded mean source degree deficit**, no matter how far individual degrees fall below the cap.
2. **Two-sided criterion.** If both inputs have the fixed linear defect bound, there are fixed $`K,K_0`$ such that $`D_H\ge K(n+A^2 r)`$ and $`D_F\ge K(n+B^2s)`$ suffice, for $`r,s\ge K_0`$ and $`rs\ge K_0(A+B)`$. No cap ratio or additively near-regular side is needed.

## Charge the average deficit to part sizes

Run the same [pivot extraction](bec-near-clique-pivot-no-degree-gap.md) as in the asymmetric and symmetric proofs. Use fixed $`\mu,\lambda`$ and a fixed positive core threshold (for instance a tenth). The choice of threshold no longer needs to recognize a population at a specific degree deficit. Core and satellite estimates give regular extracted sizes in $`[\kappa A,A+u]`$ for fixed $`\kappa>0`$ and bounded u. Each extracted block has at most $`J A`$ missing internal pairs for a fixed J: at most $`CA`$ among the core, and at most a constant number of satellite endpoints, each with $`O(A)`$ potential pairs. The total number of extracted blocks is at most $`n/(\kappa A)`$. Group leftover vertices into pieces of order $`\lfloor A/2\rfloor`$ and one remainder, considering it special only if smaller than half that chunk. This satisfies the weighted exposure requirements exactly as in the other proofs. There is at most one special part.

For an extracted part of order m, summing $`A-1-d_H(v)`$ there gives at most $`m(A-m)+2JA`$, since the internal edges account for all but the missing internal pairs and exterior edges can only reduce the deficit. This is at most $`A(A-m)_++2JA`$. For a residual part with $`m\le A/2`$, even the trivial bound $`m(A-1)`$ is at most $`A(A-m)`$. Thus if the full list of parts has orders $`m_i`$ and count $`P'`$,

~~~math
D_H\le A\sum_i(A-m_i)_+ + (2J/\kappa)n .
~~~


Every oversized part has at most u surplus vertices, and there are at most $`n/A`$ oversized parts. The total positive deficit in the displayed sum equals $`AP'-n+\sum_i(m_i-A)_+`$. Therefore, with a fixed constant $`C_0`$,

~~~math
D_H\le A^2P'-An+C_0 n
 \le A^2(P'-B)+A+C_0 n .
~~~


The second inequality uses $`n\ge AB-1`$. Passing to the regular count P loses at most one part. Transposing gives the corresponding inequality for the F partition. These estimates require no relation between $`A`$ and $`B`$.

## Use the certified counts

For the asymmetric assertion, the [directional method](bec-directional-source-pin-balancing.md) applies to the above partitions, irrespective of how their surplus count was obtained. In particular its forward-cut bound does not require the degree distribution. Its [cap-scale extension](bec-asymmetric-cap-scale-moderate-population.md) proves that only a sufficiently large *fixed* regular surplus $`P-B\ge P_0`$ is needed, since this is enough for both the simple-grid interval cut and the residual deletion product. Choose $`K>C_0`$ so that $`(K-C_0)n`$ dominates $`A^2(P_0+1)+A`$; this is possible uniformly under comparability and $`n\ge AB-1`$. The deficit inequality gives the required count, and packing follows.

For the two-sided assertion, apply the [simple-grid surplus calculation](bec-two-sided-sublinear-moderate-populations.md). Its prescribed counts are $`P\ge B+w+r`$, $`Q\ge A+u+s`$ for the fixed upper order errors $`u,w`$. The two deficit lower bounds and the previous inequalities imply these counts for K sufficiently large, since $`r,s\ge K_0`$ and the fixed count offsets and the one special part fit in the coefficient of $`A^2r`$ or $`B^2s`$. The condition $`rs\ge K_0(A+B)`$ then supplies the same interval-flow margin and pin placement. The case of order above the product of the upper piece sizes has the direct simple-grid cut and is also covered.

**Audit and sources.** This transfers a single bounded total of missing pairs inside each extracted block, not an assumption of minimum degree or an inference from numerical data. The important term for deeply subcap pieces is $`A(A-m)_+`$; residual pieces are cut at half cap precisely to pay for their possible lack of internal edges. All constants are chosen before the caps, and no unrestricted claim is made. BEC attribution: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. See [Kim–Liu](https://arxiv.org/html/2612.10346v1) for the general asymptotic and exact bounded-cap results, and linked proofs for the probabilistic audit of this structured case. No priority claim.
