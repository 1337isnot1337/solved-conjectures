# Bollobás–Eldridge–Catlin: remove the source defect-coefficient limit by directional pin balancing

**Status:** Proved an exact BEC subcase for asymmetric locally clique-like inputs at comparable growing caps. One graph has a fixed positive moderate-degree fraction and an arbitrary fixed linear neighborhood-defect bound; the other has the stated additive near-regularity and bounded-error recognition. There is no degree gap or supplied partition. Direct written self-audit only; no independent review, Lean, priority claim or unrestricted resolution.

This extends the automatic corollary of [asymmetric pivot packing](HYBRID-PIVOT-OVERSIZE.md) from per-neighborhood source defect $`CA`$ with $`C<1`$ to any fixed $`C\ge0`$. All other hypotheses remain. Explicitly, let the degree caps plus one $`A,B`$ be comparable and sufficiently large, and the order satisfy $`n\ge AB-1`$. For every H vertex the missing unordered pairs in its open neighborhood are at most $`CA`$. At least a fixed positive fraction of H vertices have degree at most $`(1-\tau)A`$ for fixed $`\tau>0`$. On F, every vertex has degree at least $`B-1-D`$ and at most $`B-1`$, with at most $`C_F B`$ missing pairs in its open neighborhood, for fixed $`D,C_F`$. Then H and F pack.

The restriction $`C<1`$ in the previous automatic proof addressed a real parameter dependence: its maximum allowed carrier load depends on the maximum source part oversize, which in general depends on the pivot cutoff parameters. It is not enough to demand that the exterior degree fraction be small compared with that load after the parameters are fixed. We replace that step.

The proof is given first at the equality order and extends to all larger orders in the last subsection.

## A directional bound independent of the satellite cutoff

Use [moderate-degree extraction](MODERATE-DEGREE-NEAR-CLIQUES.md) with pivot core threshold $`\theta=\tau/8`$, stopping threshold $`\mu A`$, and satellite threshold $`\lambda d`$, with $`\lambda\ll\mu`$ to be chosen. Let $`S`$ be the core at a step, $`d\ge\mu A`$ its residual maximum degree, and $`P`$ its extracted block. At most $`2CA/(\theta d)`$ neighbors of the pivot are omitted from $`S`$. Therefore the boundary of $`S`$ in the residual graph is at most

~~~math
|S|(d+1-|S|)+2CA\ \le\ (4C/\theta+2C)A.
~~~

Here $`|S|\le d+1\le2d`$, and nonedges of $`S`$ are among the pivot's missing neighborhood pairs. There are only $`O(1)`$ satellites and each has $`O(1)`$ later neighbors, with constants that may depend on $`\lambda,\mu`$. Hence the *total* forward cut of $`P`$ is at most $`K_0 A+O(1)`$, with $`K_0=4C/\theta+2C`$ **independent of** $`\lambda`$. Since $`|P|\ge\mu A/2`$ for large A, the cut divided by the order is at most $`L_0=2K_0/\mu+1`$ for sufficiently large A, again independent of $`\lambda`$. By contrast the individual forward degree bound need only be $`O(1)`$ with unrestricted dependence on those fixed parameters.

Every vertex has at most $`\lambda A+O(1)`$ neighbors in all earlier extracted pieces collectively, as in the pivot analysis. This supplies both H exposure estimates of the asymmetric framework, of size $`O(\lambda/\mu+\mu)+o(1)`$. All part orders are as required there: regular parts between $`\kappa A`$ and $`A+u`$, with $`u=O(1)`$ allowed to depend on $`\mu,\lambda`$; the regular part count is at least $`(1+\gamma)B`$; the special remainder if any has order at most $`A/2`$. The F recognition supplies part sizes $`B\pm w`$ and exterior degree E, with fixed $`w,E`$. H oriented pairs can occur only in above-cap parts, so every H pair object comes from an extracted piece.

## Balance later pins into each earlier piece

Use exactly the two orientations, the special-row prescription, the F routing, and the single deletion layer of [asymmetric pivot packing](HYBRID-PIVOT-OVERSIZE.md). Its simple-grid case needs no change. In the double-cell case the number of target columns is $`Q=A+O(1)`$. Source pair objects are routed by the greedy algorithm, with its original constant load cap $`K_H`$ on the number of pair objects per column. No size-independent bound on $`K_H`$ is asserted.

For an H object in extracted row i and an earlier extracted row r, give the object a weight equal to the number of edges from its two endpoints to r, divided by $`m_r`$. For a fixed column and row r, track the sum of such weights of **later** H objects assigned to that column. Insist that each such sum be at most a small fixed $`L>0`$, to be chosen independently of $`\lambda`$. The total available weight into one r over all objects is at most $`L_0`$: all objects have disjoint endpoints across the entire H graph, so every counted edge belongs to the forward cut of r. An incoming object contributes $`O(\lambda/\mu)+o(1)`$ into any affected r and touches at most $`2\lambda A+O(1)`$ earlier rows. Reject colors in which one of those coordinates is already above $`L/2`$. For each affected r at most $`2L_0/L`$ colors are rejected, since the total load is at most $`L_0`$. Choose $`\lambda`$ sufficiently small after $`\mu`$ and L. Then the new forbidden colors number less than $`Q/4`$ for large caps, and each incoming weight is at most $`L/2`$.

The original greedy conditions reject fewer than $`Q/2`$ full colors and at most $`u+O(\eta A)`$ colors for same-row, exterior-edge, or special-pin conflicts, where $`\eta=O(\lambda/\mu+\mu)+o(1)`$. Taking $`\mu`$ small and then $`\lambda`$ small leaves a valid color. Thus all H pins in a column are independent and each load into an earlier row is at most L. The remaining F-pair placement works as before: quantities involving $`K_H`$ and u are fixed constants, so the large-supply swap and small-supply distinct-column fallback are unchanged for sufficiently large caps. The deletion proof uses these same constants only in its $`O(A+B)`$ error.

## Audit the asymmetric pin probabilities without a load-size factor

At a fixed free H position, consider all H pins in its opposite F column. Their total exterior adjacency into its H row, normalized by the free H pool size, is at most $`2L+O(\eta)+o(1)`$:
- Pins from later objects are controlled by the load just balanced. There are no later H pair objects at all if the current row is residual.
- Each earlier pair object has $`O(1)`$ later neighbors, so the contribution of the $`O(K_H)`$ earlier pins into a free regular row is $`o(1)`$ as both caps grow. Pins from the same row are not exterior.
- The possible H special pin in the F column has small exterior free-neighbor weight by the ordinary H exposure bound. A special H row has no free H positions and needs no such estimate.

Replacing part size by free pool size costs at most a factor two for large caps because each regular part has only a bounded number of its own labels pinned. At a fixed H label, its own exterior degree divided by its pool size is $`O(\eta)`$ as before. The F pin ban bound is $`o(1)`$: each opposite H row receives only a bounded number of F pins, and F exterior degree is at most E with pools of order $`B`$. Internal–internal collisions are excluded by oriented doubles. Mixed internal/exterior collisions with pins are excluded by independence of opposite-carrier pins and the unary bans; those with two free exterior endpoints are charged by the small exterior free-neighbor weights.

For both-exterior collisions, anchor one occupied position with labels $`x`$ in H and $`y`$ in F, and inspect the other:
- If both labels there are free, their available label weights give at most twice the product of the exterior free-neighbor sums.
- If its H label is pinned, there are at most $`d^{\rm ext}_H(x)=O(\eta A)`$ choices of such a neighbor, each prescribing one position. At each position the total available exterior free-neighbor weight of $`y`$ is at most $`O(E/B)`$. This is $`O(\eta E A/B)`$, with no factor $`K_H`$.
- If its F label is pinned, there are at most E choices, each prescribing a position with H exterior free-neighbor weight at most $`O(\eta)`$. No position is doubly pinned.

These are uniform anchored estimates and pass to each free label/position coordinate by the inverse pool cancellation in the [forced-carrier audit](TWO-SIDED-FORCED-CARRIERS.md). Choose L and $`\mu`$ small in terms of the fixed E and cap ratio, then choose $`\lambda`$ small in terms of $`L,L_0,\mu`$, and finally take $`A,B`$ large. The canonical-injection local lemma applies with the resulting small dependency sums; all parameter choices are acyclic.

## Orders above the exact-product endpoint

The moderate population still gives at least $`(1+\gamma)B`$ regular source parts for a suitable fixed $`\gamma>0`$, since $`n\ge AB-1`$ and the pivot part-count estimate is proportional to $`n/A`$. The exposure estimates do not depend on the overall order. In the simple-grid case $`Q\ge M=A+u`$, write $`N=B+w`$. If $`n\ge MN`$, for row subsets of size $`k<N`$ the total column capacity is at least $`kn/N\ge kM`$; for $`k\ge N`$ the full order is available. If $`AB-1\le n<MN`$, the same interval proof applies, since $`\sigma=MN-n>0`$ and its sufficient inequality after division by $`\sigma`$ is unchanged.

In the double-cell case $`Q<M`$, so $`AB-1\le n\le Q(B+w)=AB+O(A+B)`$ and $`q=A-Q`$ remains bounded. The H quotas, F upper cell multiplicity, and bounded loads remain as before. For $`q>0`$, the F supply is at least $`n-BQ`$, whereas the required integer total is at most $`qn/A`$. At the endpoint use the earlier floor; for $`n\ge AB`$ use $`n-BQ-qn/A=Q(n/A-B)\ge0`$. If the F supply is small enough for the distinct-column fallback, the number of positive F columns still grows linearly since $`n-BQ\ge Bq-1`$. Finally the remaining deletion mass is at least $`P'Q-n-Q=pQ-Bq+(AB-n)-Q`$. Subtracting the product of the maximum residual row and column degrees leaves $`\kappa A p-O(A+B)>0`$ as before. These are the only order-sensitive steps; the weighted pin calculation is unchanged.

**Sources and scope.** The pivot framework is related to [Harris–Schneider–Su](https://groups.csail.mit.edu/tds/papers/Su/coloralg50.pdf), and the random placement uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). See [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin for the conjecture, and [Kim–Liu](https://arxiv.org/html/2612.10346v1) for unrestricted asymptotic and bounded-cap exact packing. This proof retains its genuinely asymmetric local hypotheses and comparable caps. The direct audit checks the earlier/later orientation of the charged cut, the sizing order, the extra greedy exclusions, and both one-pin cases. No priority claim or unrestricted resolution.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/aaea0b29cf0c144ccf37f6d9d1c68f9452767557/research/bec-directional-source-pin-balancing.md). [Audit](AUDIT.md#directional-pin-balancing).
