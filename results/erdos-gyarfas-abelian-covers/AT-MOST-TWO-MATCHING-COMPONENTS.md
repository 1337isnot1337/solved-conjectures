# The fully supported three-track chain has at most two components

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Written partial; direct audit only. No independent review, priority claim, or conjecture resolution.

Under the hypotheses of [the exact three-track chain theorem](THREE-TRACK-FULL-SUPPORT-CHAIN.md), there are at most **two** allowed matching components. The new step is to force balanced cofactor signs by varying indices on an internal seam. A two-component chain is not excluded.

## 1. All single crossing choices exist locally

Suppose the chain has $m\ge3$ components. In any component $K$, deleting any port $a$ of one color and any port $b$ of the other leaves a perfect matching. In fact $K$ is matching-covered and connected. Fix a matching $M$ of $K$. If $a,b$ are matched together, delete their edge from $M$. Otherwise contract $M$ and direct the off-matching edges from first color to second. The directed graph is strongly connected: every off-matching edge is allowed and hence lies on a directed cycle, and its underlying graph is connected. The arc corresponding to the added edge $ab$ can be completed to a directed cycle by taking a simple directed return path. Flipping that cycle makes a matching using $ab$; removing it gives the desired matching of the deleted graph. The same argument works whether or not $ab$ was already an edge.

Label three choices at each seam, and choose one edge on each seam, including the marked return. By the preceding paragraph, for every such choice all components can be independently matched after deletion of their two chosen ports. Stitching gives a perfect matching of $H$. Thus for any pair of specified ports in any component, matching terms of its single-deletion minor must have the same sign; otherwise alternating exchange with the fixed other components and seam choices would give a conformal four-divisible cycle inside that component. All these minors are nonempty. Let $S_r(u,v)$ be the sign of the cofactor for deleting the incoming port of label $u$ and the outgoing port of label $v$ at component $r$.

## 2. Varying one unmarked seam forces every local sign matrix to have rank one

Use a row order and column order grouping each component into consecutive blocks, in the same cyclic order. At each seam a single chosen edge matches the chosen outgoing row of a block to the chosen incoming column of the next block. In a determinant term, move the chosen row and column to the front of their own blocks, introducing exactly the within-block cofactor signs. Then collect those chosen rows and columns to the front of the full matrix: the two move parities cancel because the paired block sizes are equal. The crossing permutation on these positions is the fixed $m$-cycle; all other positions are matched internally. Consequently the sign of a stitched perfect matching is
```math
(-1)^{m-1}\prod_{r=1}^m S_r(t_{r-1},t_r),
```
where $t_0=t_m$ labels the chosen marked return edge. In particular for each fixed $t_0$, the displayed product is independent of the other seam labels, since the exact singleton marked stratum has uniform sign.

Vary an unmarked seam $r$ from $x$ to $y$ while holding its two neighboring labels $u=t_{r-1}$ and $v=t_{r+1}$ fixed. Cancellation gives
```math
S_r(u,x) S_r(u,y) S_{r+1}(x,v) S_{r+1}(y,v)=1.
```
When $m\ge3$ the neighboring seams are distinct and $u,v$ are independently choosable. If one of them is the marked return, the comparison remains valid separately for each of its values. Therefore $S_r(u,x)S_r(u,y)$ is independent of $u$, and $S_{r+1}(x,v)S_{r+1}(y,v)$ is independent of $v$. This makes each of the two matrices a product of a row sign and a column sign. Every component borders at least one unmarked seam. When $m=2$ the two neighbor labels of the only unmarked seam coincide, so this conclusion does not follow; one merely gets that the transpose sign patterns of the two blocks cancel up to factors depending on the marked index.

## 3. The two-star cap contradicts an interior no-8-cycle assumption

Choose any component. Add a new vertex of each color adjacent to all three ports of the opposite color. Every matching of the new simple cubic bipartite graph chooses one edge in each star, and the remaining choices are exactly its nine saturated local minors. The factorization from §2 lets signs on the two stars align all terms (the additional global cofactor factor is common). Switch either full star as necessary to leave at most one reversal per new vertex. By [the two-vertex avoidance lemma for signed cubic caps](FIVE-SIX-CUT-CONFORMAL.md#3-avoiding-both-new-vertices), the new graph has an ordinary 8-cycle avoiding both new vertices. It is an 8-cycle in the old component, the contradiction.

This proof does not assume any constraint on two-edge or three-edge crossing choices beyond the earlier chain theorem. In particular it does not infer the two-component case from a product with independent seam indices. The latter case and the single-component non-Pfaffian witness remain separate. The block determinant sign factor and the two-star sign switches were directly checked; no independent review or Lean verification was performed.
