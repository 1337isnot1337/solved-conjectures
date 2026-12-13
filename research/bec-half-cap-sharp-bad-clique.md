# Exact half-cap recognition with a sharp bad-clique threshold

**Status.** Written exact packing corollary and sharp recognition threshold. Direct self-audit only; no independent mathematical review, Lean verification, priority claim, or unrestricted BEC resolution.

For a graph $`H`$ with maximum degree at most $`A-1`$, let $`b_H(x)`$ count missing unordered pairs in the open neighborhood of $`x`$. Fix $`0\le\tau\lt1/2`$. There is a small fixed $`\delta_H>0`$ (chosen after the desired exterior tolerance) such that the following assumptions suffice for recognition into pieces of size at most $`A`$ and exterior degree at most any prescribed $`\varepsilon A`$:
- Every vertex of degree at least $`\delta_H A`$ satisfies $`b_H(x)\le A/2`$.
- Among those vertices of degree at least $`\delta_H A`$, the induced graph on vertices with $`b_H(x)>\tau A`$ has clique number at most $`\lfloor A/2\rfloor`$.

The clique cutoff is optimal for this recognition guarantee: admitting one more in the cutoff permits infinitely many obstructions. They are not packing counterexamples.

There is also a robust form. For every fixed $`0\le\beta\lt1/2`$ there exists $`\xi>0`$ such that one may replace the first upper bound by $`(1/2+\xi)A`$ if the second condition is strengthened to clique number at most $`\beta A`$. Both statements require sufficiently large $`A`$ after all constants are fixed.

**Exact BEC implication.** Let $`H,F`$ have order $`n\ge AB-1`$ and degree caps $`A-1,B-1`$. If $`H`$ meets either recognition criterion and the neighborhoods in $`F`$ miss at most $`CB`$ pairs at vertices of degree at least $`\delta_F B`$, then they pack for sufficiently large caps. Here $`C`$ is any fixed constant; $`\delta_H`$ and $`\delta_F`$ are sufficiently small fixed constants, chosen in the order below. No condition on the defects of low-degree vertices, no cap ratio, supplied partition, or moderate population is needed.

## Truncating the vertexwise hypotheses

Choose the stopping and satellite fractions $`\mu,\lambda`$ of [original-pivot extraction](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/PIVOT-RECOGNITION-NO-DEGREE-GAP.md) according to the desired exterior tolerance. Then choose the degree cutoff $`\delta\lt\lambda\mu/2`$. Every pivot used in the proof has degree at least $`\mu A`$ in the current graph, hence is above the original cutoff. The bound on the core's missing pairs and the maximum-degree estimate of the core boundary therefore hold. A satellite is selected only if it has at least $`\lambda\mu A`$ neighbors in the core, so it too is above the cutoff. Core vertices have linear internal degree at least $`\lambda\mu A`$ for sufficiently large caps, so every extracted vertex is above the cutoff. In particular the per-extracted-vertex forward-neighbor bound still uses a valid linear neighborhood-defect estimate.

In bounding the number of earlier neighbors of a vertex left over or currently extracted, keep the original missing-pair argument if its original degree is above the cutoff. Otherwise its total degree itself is below $`\delta A`$, which is smaller than $`\lambda A`$. Thus the earlier-neighbor bound $`\lambda A+O(1)`$ is unchanged, and the residual-degree stopping rule does not need a neighborhood-defect bound. The extracted pieces still have $`O(A)`$ missing internal pairs and linear minimum internal degree, and their exterior degrees and all residual exposure bounds are the same as before. Most importantly, every vertex used as a witness within an extracted piece is above the original cutoff, even if its degrees later in the algorithm would become small.

## Recognition at the sharp half-cap endpoint

Use the $`t=1`$ case of [sharp pivot overflow and rigidity](https://github.com/1337isnot1337/solved-conjectures/blob/be9b087832e20d512ad053ba8bed8403fff99959/research/bec-sharp-pivot-overflow.md#boundary-rigidity). It only uses the defect bound at vertices inside the piece (and the pivot properties just proved). Any oversized piece has order exactly $`A+1`$ and is one of the two forms there.

In the matching form the complement on the piece is a perfect matching if $`A+1`$ is even, or a matching together with one three-vertex path if $`A+1`$ is odd. Every vertex has at least $`(A-2)/2`$ missing pairs in its original neighborhood restricted to the piece: for a matching edge one deletes only its two endpoints and one complement edge; for the path one loses at most the two path edges. Thus every vertex of the piece is bad for the fixed $`\tau`$ at large $`A`$. The clique number in the original graph on the piece is $`\lceil(A+1)/2\rceil=\lfloor A/2\rfloor+1`$: take one vertex from every matching edge, and two independent endpoints of the path in the complement when the path is present.

In the two-hub form the rigidity proof supplies a clique of $`A-O(1)`$ good leaves, where “good” means no complement neighbor other than its one opposite hub, not small neighborhood defect. Each such leaf sees exactly one hub in the original graph. That retained hub has at least $`A/2-O(1)`$ complement neighbors among nonhubs in the entire piece. The leaf sees every other nonhub, so these missing pairs are all inside its open neighborhood. All these leaves are therefore bad in the sense $`b_H(x)>\tau A`$. They form a clique larger than $`\lfloor A/2\rfloor`$ for large $`A`$.

An oversized piece in either case contradicts the assumed clique bound. Grouping the residual into capped parts keeps the exterior bound. This proves recognition without changing its tolerance.

### Sharpness

For each large $`A`$, construct the matching form on $`A+1`$ vertices. If $`A`$ is odd take the complement of a perfect matching. If $`A`$ is even take the complement of a matching and one three-vertex path. The complement has minimum degree one and maximum degree two, so the original graph has cap $`A-1`$ and all vertices have degree at least $`A-2`$. Its open-neighborhood missing-pair counts lie between $`(A-2)/2`$ and $`A/2`$. Indeed one loses at least one and at most two complement edges on restricting to any open neighborhood; in the odd-$`A`$ pure matching form one loses exactly one. All vertices are therefore bad and its bad clique number is exactly $`\lfloor A/2\rfloor+1`$.

A partition into parts of size at most $`A`$ must use at least two parts. A smallest nonempty part has order at most $`(A+1)/2`$, and any vertex in it has exterior degree at least $`(A+1)/2-2`$. This exceeds a fixed sufficiently small fraction of $`A`$. A larger clique cutoff thus cannot force the stated capped sparse-interface partition by any construction, not just this particular extraction.

## Robust form just above half

Put $`\rho=1/2+\xi`$ with $`\xi\lt1/6`$. Applying the same [sharp overflow bound](https://github.com/1337isnot1337/solved-conjectures/blob/be9b087832e20d512ad053ba8bed8403fff99959/research/bec-sharp-pivot-overflow.md#the-overflow-bound), a hypothetical oversized pivot piece again has order $`A+1`$. Let $`g`$ be the number of its vertices with defect at most $`\tau A`$. With $`U,V`$ counting typical-typical and typical-atypical complement edges in that proof, $`2U+V\ge A-O(\sqrt A)`$, and the total number of pair charges is at least $`(1-\rho)A^2-O(A^{3/2})`$. On the other hand, the actual charges in the piece are at most $`\rho A(A+1)-(\rho-\tau)Ag`$. Each charged pair lies inside the neighborhood of its witness. Therefore
~~~math
g\le \frac{2\rho-1}{\rho-\tau}A+O(\sqrt A).
~~~
The number of typical-typical complement edges also satisfies $`U\le\rho A+O(\sqrt A)`$, by counting their common neighbors alone. Discard the $`O(\sqrt A)`$ atypical vertices and the $`g`$ vertices with defect at most $`\tau A`$. Delete one endpoint from each remaining complement edge. This leaves an original clique of bad vertices of order at least
~~~math
\left(1-\rho-\frac{2\rho-1}{\rho-\tau}\right)A-O(\sqrt A).
~~~
The coefficient tends to $`1/2`$ as $`\xi\downarrow0`$ with $`\tau`$ fixed. Choose $`\xi`$ with the coefficient strictly above the desired $`\beta`$. The resulting clique rules out oversize. This robust form does not claim an optimal cutoff above half.

## Consequences and verification boundary

The [asymmetric exact theorem](https://github.com/1337isnot1337/solved-conjectures/blob/efdb666130a9e593f4b13de092360655b8bfd2a2/research/bec-underfilled-target-prescribed-quotas.md) requires only a capped sparse-interface source and the target pivot properties. On the target side, choose its special-pool, stopping, and satellite tolerances first, then choose $`\delta_F`$ below the satellite-degree threshold as in the truncation argument. Pair placement, deletion cuts, and the filling proof depend only on these supplied pivot properties, so the target estimate is needed only above $`\delta_F B`$. Fix the resulting allowed source exterior tolerance, then choose its pivot parameters and $`\delta_H`$. This avoids any circular choice. Applying source recognition above gives the stated exact packing corollary.

The truncation observation also applies to the [two-sided mean-deficit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/9400eb2b908795e86d5228370dc22f75c46b2af1/research/bec-two-sided-average-deficit.md): its degree-deficit count uses the internal missing-pair estimate only for extracted pieces, and its residual count needs none. Both fixed linear defect envelopes in that theorem may consequently be imposed only above sufficiently small fixed positive fractions of the caps.

Audit: the exceptional low-degree vertices are not assumed to have small missing-pair counts; all uses of those counts are either within extracted pieces or explicitly restricted in the earlier-neighbor argument. The endpoint clique size is an integer bound, not the limit of the above-half estimate. The examples prove the recognition cutoff only. Compare the earlier [small bad-clique theorem](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/HALF-CAP-BAD-CLIQUE-NUMBER.md), which works with a general fixed defect envelope but needs a sufficiently small clique fraction.

BEC is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The scope comparison with [Kim–Liu v1](https://arxiv.org/html/2612.10346v1) and [Kun's large-order announcement](https://www.math.princeton.edu/events/proof-bollobas-catlin-eldridge-conjecture-2009-12-10t193012) does not establish priority or an unrestricted resolution.
