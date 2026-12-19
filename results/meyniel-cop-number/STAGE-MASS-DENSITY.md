# Meyniel’s conjecture: residual stage-mass density

**Status: finite structural partial; unrestricted Meyniel remains open.** Direct written self-audit. No independent mathematical review, formal verification or priority claim.

## Certificate

Use the game, guarded territory, stage vertices, and horizon of the [preceding staging theorem](PROOF.md). Fix an integer horizon $`\ell\ge2`$ and nonnegative weights summing to one at each territory vertex. Stage $`i`$ may get weight only within ambient distance $`\ell`$ of its stage vertex. Write $`m_i(X)`$ for the total weight at stage $`i`$ on $`X`$. For each stage choose a positive real $`\lambda_i`$.

For every residual set $`U`$ in the territory, vertex $`v\in U`$, and stage $`i`$, put $`B=B_{G[U]}(v,\ell-1)`$ and $`k_i(U)=\lceil\sqrt{2\lambda_i m_i(U)}\rceil`$. Impose the following condition only when $`m_i(B)>k_i(U)`$: there are $`d\ge1`$ ambient vertices whose closed neighborhoods collectively cover at least $`d\,m_i(B)/\lambda_i`$ stage-$`i`$ mass in $`U`$. The covered mass need not be contained in $`B`$; domination of the entire ball is not required. Then
```math
\sum_i \left\lceil\sqrt{2\lambda_i m_i(R)}\right\rceil
```
additional cops suffice for capture within $`\ell`$ cop turns after guarded setup.

In particular, if at most $`g_i`$ ambient vertices can dominate a fraction $`\beta_i>0`$ of the stage-$`i`$ mass in each such ball, use $`\lambda_i=g_i/\beta_i`$. Both the cost and the fraction can depend on the stage. In the special case of full domination this also replaces the stage budget rounded up to a multiple of $`g_i`$ by rounding only to an integer.

## Proof and check

Given an overloaded ball, place cops on the $`d`$ witness vertices and delete from $`U`$ all vertices they dominate. Let $`k=k_i(U)`$ and $`b=m_i(B)>k`$. The removed stage mass is at least $`db/\lambda_i`$. Since it is no more than the total $`m_i(U)\le k^2/(2\lambda_i)`$, we have $`d<k/2`$; in particular $`k-d`$ is a positive integer. For the new residual $`U'`$,
```math
2\lambda_i m_i(U')\le k^2-2db< k^2-2dk < (k-d)^2.
```
The ceiling drops by at least $`d`$, paying for the added stationary cops. Other stage masses cannot grow. The deletion removes positive mass, hence at least one vertex. At termination the remaining cops are placed at their stages in numbers $`k_i(U)`$ and all residual balls fit those capacities. Integral flow assigns one cop to each vertex in the residual $`(\ell-1)`$-ball about the robber's actual start. Each target is within distance $`\ell`$ of its assigned stage. After $`\ell-1`$ robber moves, a surviving robber is still inside this ball: visiting a deleted vertex or leaving the guarded territory allows capture on the next cop turn. The assigned cop captures the robber on cop turn $`\ell`$, if earlier guards have not already won. A zero-mass stage needs no cops. Coverage, and not the sum of individual neighborhood masses, is essential when witnesses overlap.

## Strict separation of hypotheses

Take a star with $`t`$ rays, each subdivided once, put the common stage at the center, give it all mass and use horizon three. The full radius-two ball about the center needs at least $`t`$ vertices to dominate: the closed neighborhoods of the $`t`$ leaves are disjoint. Yet for every residual set and every radius-two residual ball, one vertex covers at least half its mass. An isolated vertex is its own witness. Any ball in the center component has the parent in the ball for each leaf it contains, and the ambient center covers all such parents and itself. If the center is absent all residual components have size at most two. Thus $`g=1,\ \beta=1/2`$ works uniformly. This example separates the certificates, not cop-number bounds for trees (one cop already suffices).

## Attribution and boundary

The finite response uses the classical possible-location ball cover of [Scott–Sudakov](https://arxiv.org/abs/1004.2010) and the degree-removal strategy of [Wagner](https://arxiv.org/abs/1312.7555v3) in its two-turn setting. [Neuwirth’s tree-ball analysis](https://levineuwirth.org/essays/branch-based-local-capture-in-tree-balls/index.html) studies exhaustive path-tube occupation from a specified root and explicitly does not give a global starting placement. The present density hypothesis instead pays for each deletion by the *actual* number of fixed guards and permits partial coverage. The bounded search did not verify an earlier statement of this certificate. Bounding the stage-mass density parameters for arbitrary graphs or substituting a fundamentally slower capture strategy remains open; the path obstruction to universal rapid capture still applies.

## A linear obstruction for this certificate on bounded-degree graphs

This is a limitation of the numerical certificate, not a lower bound for the usual cop number. The [sharp follow-up](SHARP-STAGE-MASS-OBSTRUCTION.md) improves the constant and proves tightness. With the whole unguarded graph as territory and maximum degree $`\Delta`$, its output is always at least $`n/(\Delta+1)`$, even with arbitrarily many stages, arbitrary fractional weights, and an arbitrarily chosen common horizon.

Indeed, fix stage $`i`$ of positive total mass $`M_i`$. Its support lies in the ambient radius-$`\ell`$ ball about $`z_i`$. That ball is the union of the radius-$`(\ell-1)`$ balls centered at the at most $`\Delta+1`$ vertices of $`N_G[z_i]`$: for a positive-length shortest path from $`z_i`$, use its first neighbor, and the center itself is covered. With $`U=V(G)`$, at least one of those residual balls has stage weight $`b_i\ge M_i/(\Delta+1)`$. Let $`k_i=\lceil\sqrt{2\lambda_i M_i}\rceil`$. If $`k_i\ge b_i`$, this stage budget is already at least $`M_i/(\Delta+1)`$. Otherwise the certificate demands a witness with $`d`$ closed neighborhoods covering stage mass at least $`d b_i/\lambda_i`$. Every vertex has weight at most one at stage $`i`$, so their union covers at most $`d(\Delta+1)`$ stage mass. Thus $`\lambda_i\ge b_i/(\Delta+1)\ge M_i/(\Delta+1)^2`$, which gives $`k_i\ge \sqrt{2}M_i/(\Delta+1)`$. Summing either case, and using $`\sum_i M_i=n`$, proves the bound. No expansion, regularity, or positive minimum degree is used.

The obstruction concerns the initial stage-mass potential and its stated witnesses. It does not apply to multiscale strategies that move their staging configuration in response to the robber, or to a genuinely pre-guarded subterritory where the support-cover balls may no longer be residual balls. For the general $`n`$-vertex problem, [Erde v2](https://arxiv.org/abs/2611.36721v2) and [Geneson’s multiscale formal source](https://github.com/jgeneson/weak-meyniel/blob/1e9a3da2cfde870e4ab0849f6a6aa5fd6b6eb9b3/Meyniel/TwoThirds.lean) give weaker exponents than the full conjecture, namely $`3/4`$ with a logarithm and $`2/3+o(1)`$, respectively. The [external check receipt](https://isitsolved.com/lean/receipts/f64ed38b8172) concerns the latter weak result, while the [full Open Proof Network statement](https://openproofnetwork.org/problems/meyniel-conjecture/) is still listed open. No full resolution is claimed here.
