# The obstruction also excludes hexagonal matching support without a planar block

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Written conditional strengthening of [the planar-block elimination](NO-PLANAR-BLOCK-ODD-RESIDUAL.md). Direct audit; no independent review, priority claim, or full resolution.

Consider the fully supported odd **two-block** residual. Call its blocks $K,L$. On either side a double-deletion matching family retains one of its three ports of each color and deletes the other four. Suppose the following hold, after ordering seam labels consistently:
1. In $L$, the double-deletion families have exactly the hexagonal support: all six off-diagonal families are nonempty and the three diagonal ones empty. The nonempty families are determinant-saturated, and the product of their six normalized response signs is positive.
2. In $K$, the three port pairs indexed diagonally are not actual edges, and $K$ is nonplanar.

Then the residual cannot avoid both an ordinary 4-/8-cycle in the unmarked part and a conformal four-divisible cycle avoiding the marks. The second hypothesis is automatic for the original case with an actual planar $C_6$ block and three length-three marked chains; it is **not** claimed automatic for a general hexagonal response block.

## 1. The sign comparison depends on the hexagon, not its lengths

The nonzero determinant of each all-port-deleted graph follows from the saturated all-marked stratum. Take its Schur complement on the ports, yielding response matrices $X,Y$ with paired terms indexed $X_{ui}Y_{iu}$. The six nonzero entries of $Y$ have sign product positive around the six-edge bipartite support cycle. Therefore row/column changes make them all positive: propagate vertex signs around the cycle and close consistently. Apply these changes as simultaneous label gauges on the two responses if desired; the products across cut signatures are unchanged up to an affine function of the marked labels. Consequently exceptional subset and cubic interaction are unchanged. The result is a matrix $Y$ with positive off-diagonal entries and zero diagonal entries.

The determinant of $Y$ is positive (both remaining permutation terms have positive sign), and its cofactor signs are negative diagonal and positive off-diagonal. These are exactly the facts about the planar response used in the [full-exception sign proof](PLANAR-BLOCK-FULL-EXCEPTION.md). More explicitly: singleton seam choices all extend, making every $X$ single-deletion minor saturated; doubleton products are supported on the six off-diagonal cells, with one or more per row. Normalize their signs by row flips of $X$. The same cofactor inequalities exclude one or two negative singleton-row signs, and the all-positive case has even interaction. Thus the full subset is exceptional; $\det X>0$, all entries of $X$ are positive by the adjugate argument, and $X$ has positive diagonal and negative off-diagonal cofactors. In particular the six off-diagonal double-deletion families in $K$ are all saturated.

## 2. Both derangements are realized in the hexagonal-support block

No empty/full overlay in $L$ can route a diagonal port pair: switching that path would construct a matching with just that pair retained, contradicting empty diagonal support. The only possible routing permutations are the two derangements.

Fix a second-color column $i$ and its two remaining indices $j,k$. Use the unsigned-overlay notation in [the planar-block elimination](NO-PLANAR-BLOCK-ODD-RESIDUAL.md#1-the-unsigned-identity-with-one-fixed-column), but allow the odd path to route to $b_i$ from either $a_j$ or $a_k$. Let $R_{ui}$ count the empty/full overlays having that route, and $t_{jk}$ count the even same-color exchange class between the types $j,i$ and $k,i$. The type $i,i$ is empty, so the only even-exchange classes are between $j$ and $k$. Therefore
```math
p_{ji}q_{ji}+p_{ki}q_{ki}=R_{ji}+R_{ki}+2t_{jk}=fg+2t_{jk}.
```
Signed column expansion, with both positive cofactor-response products saturated, gives the same positive sum equal to $fg$. Thus $t_{jk}=0$ and both $R_{ji},R_{ki}$ are positive, since the two off-diagonal products are nonzero. The two distinct routes for that column certify both derangements in $L$.

## 3. The other block then has a forbidden signed cap

By the full exceptional signature, every empty/full composite permutation over the two blocks is a 3-cycle. Both derangements in $L$ force every full overlay in $K$ to be identity in these coordinates. Since all six off-diagonal factors and all single-deletion factors there are saturated, the unsigned versus signed column identity of [the planar elimination](NO-PLANAR-BLOCK-ODD-RESIDUAL.md#2-compare-with-the-signed-identity) now forces all three diagonal double-deletion families in $K$ to be saturated. Equivalently $p_{ii}(d_{ii}-q_{ii})=2t_{jk}$ in $K$, so both sides vanish.

Add the three diagonal port edges to $K$. This is simple and nonplanar by hypothesis 2. Its entire matching sign table is affine by the response and cofactor sign pattern just established, so its Pfaffian signing is supported on the three added edges. The [nonplanar signed-cap avoidance theorem](THREE-MARK-AFFINE-COMPLETION.md#2-why-the-affine-completion-forces-a-short-cycle) gives an ordinary 8-cycle missing the new edges, in $K$ itself. This contradiction proves the generalization.

The sign product in hypothesis 1 is essential to the argument: without it the two nonzero permutation terms of $Y$ can have opposite sign, and the signed column identity no longer forces two realizable derangements. No claim is made that a nonplanar block must have such sparse support.
