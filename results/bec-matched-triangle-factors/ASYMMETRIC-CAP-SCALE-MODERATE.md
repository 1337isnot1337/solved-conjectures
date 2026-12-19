# Bollobás–Eldridge–Catlin: only cap-scale many moderate vertices in asymmetric packing

**Status:** Proved an exact structured packing extension. The source now needs only a sufficiently large constant times its cap-plus-one in moderate-degree vertices, rather than a fixed positive fraction of the order. Both caps grow comparably; all other asymmetric local hypotheses remain. Direct written self-audit only; no independent review, Lean, priority claim or unrestricted resolution.

Fix $`C,C_F,D\ge0`$, $`0<\tau<1`$, and a cap-ratio bound. Let H and F be $`n`$-vertex graphs with degree caps plus one $`A,B`$ sufficiently large, with $`AB\le n+1`$. Suppose every H open neighborhood misses at most $`CA`$ pairs, and every vertex of F has degree between $`B-1-D`$ and $`B-1`$ and misses at most $`C_F B`$ pairs in its open neighborhood. There is a constant $`K`$ depending only on these fixed data such that it suffices for H to have at least $`KA`$ vertices of degree at most $`(1-\tau)A`$. Then H and F pack. In particular at comparable caps and near the exact product, $`KA=O(\sqrt n)`$.

## Only a fixed surplus of source parts is needed

Follow [asymmetric pivot packing](HYBRID-PIVOT-OVERSIZE.md) and [directional source pin balancing](DIRECTIONAL-PIN-BALANCING.md). Choose the exposure and load parameters first, defining the extraction parameters $`\mu,\lambda`$ and the resulting lower regular size fraction $`\kappa>0`$ and source oversize bound $`u=O(1)`$. The source carrier load, the F swap threshold and the F order errors $`w`$ and exterior degree E are then fixed. None of these choices uses a lower bound on the fraction of moderate-degree vertices. Put $`M=A+u`$ and $`N=B+w`$.

If $`n\ge MN`$, a simple grid is automatic: for row subsets of size $`k<N`$, the total column capacity is at least $`kn/N\ge kM`$, and at $`k\ge N`$ the whole order is available. Pin a possible small terminal H row. The simple-grid weighted audit applies. Hence assume $`AB-1\le n<MN`$, so $`n=AB+O(A+B)`$.

For the rest of the proof it suffices to have at least $`B+P_0`$ regular source parts for a sufficiently large **fixed** integer $`P_0`$. To see this:
- In the simple-grid case $`Q\ge M`$, writing $`P`$ for the number of regular source parts and $`\sigma=MN-n>0`$, the sufficient cut inequality reduces to $`(P-N)\kappa A+\sigma\ge(M-\kappa A)(N-(B-w))`$. The right side is at most $`2w(A+u)`$. Choose $`P_0>w+4w/\kappa`$. The row demand envelope permits one H terminal part of order at most $`A/2`$.
- If $`Q<M`$, then $`q=A-Q`$ is bounded in absolute value. Let $`P'=B+p`$ count all source parts. Each column's deletion demand is in $`[p-w,p+c]`$ where $`c`$ is fixed, since H and F double loads are bounded as in the two-orientation proof. Take $`P_0>w`$ so every column can service the prescribed special row. After its removal, total deletion demand is at least $`P'Q-n-Q=pQ-Bq+(AB-n)-Q`$. Regular row demands are at most $`Q-\kappa A`$ and column demands at most $`p+c`$. The excess of this lower bound over their product is at least $`\kappa A p-C_0 A`$ for a fixed $`C_0`$: use bounded q, $`Q=A+O(1)`$, comparable caps and $`n=AB+O(A+B)`$. Choose $`P_0>C_0/\kappa`$. The same Gale–Ryser argument gives the deletion layer. Pair quotas, directional exposure balancing, and the permutation proof do not use $`p=\Omega(B)`$.

The orientation proof here also applies when $`n>AB-1`$: for $`q>0`$ the F supply is at least $`n-BQ`$ and the required total is at most $`qn/A`$, bounded by that supply for $`n\ge AB`$ because the difference is $`Q(n/A-B)`$. The endpoint $`n=AB-1`$ uses the integer bound $`Bq-1`$. For $`q\le0`$ no F supply is needed.

## Obtain the fixed part surplus from a cap-scale population

Use the [moderate-degree extraction](MODERATE-DEGREE-NEAR-CLIQUES.md) with threshold $`\theta=\tau/8`$. In any extraction step of residual maximum degree at least $`(1-\tau/2)A`$, no moderate vertex is in the core: its degree there is above $`(1-\tau)A`$. Each such step takes $`\Omega(A)`$ vertices and can contain only a fixed number of moderate vertices as satellites. Thus the number of moderate vertices captured early is at most $`K_1 n/A`$ for a fixed $`K_1`$ after the pivot parameters are chosen.

The remaining moderate vertices go to parts of size at most $`(1-\tau/3)A`$ (late pivot blocks and grouped residual vertices). Write $`S`$ for the number of such moderate vertices. Since $`n=AB+O(A+B)`$ and the caps are comparable, $`S\ge(K-K_2)A`$ for fixed $`K_2`$. All other vertices lie in parts of size at most $`A+u`$. Consequently the total number of parts is at least

~~~math
\frac{n}{A+u}
+S\left(\frac{1}{(1-\tau/3)A}-\frac{1}{A+u}\right).
~~~

The first term is at least $`B-O(1)`$ since $`n\ge AB-1`$ and $`u,B/A`$ are bounded. The coefficient of S is at least $`\tau/(3A)`$. Subtract at most one special part to count regular parts. Choosing K large, after all the constants above, ensures at least $`B+P_0`$ regular parts. This proves the theorem. In the regime $`n\ge MN`$ no moderate-population count was required at all.

**Audit and sources.** Checked the two places that formerly used a proportional part-count surplus (simple-grid crossing and residual deletion demand), the monotone choice of constants, and the cap-scale satellite loss. Original conjecture: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. Compare [Kim–Liu](https://arxiv.org/html/2612.10346v1) for general asymptotic and bounded-cap exact packing, and the cited repository proofs for the [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) injection method and the prior-art limits. No unrestricted proof or priority claim.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/26166b11a5bf762fa4787364ae9302705bec445f/research/bec-asymmetric-cap-scale-moderate-population.md). [Audit](AUDIT.md#sublinear-moderate-vertex-counts).
