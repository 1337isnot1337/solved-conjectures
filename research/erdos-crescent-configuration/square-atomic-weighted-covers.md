# Weighted-cover constraints on atomic square profiles

**Erdős #217, issue #1188. Partial, without diagonal cap assumptions.** A single first-order offset on one square cross band defines a graph of possible packet-to-packet edges. A weighted vertex cover gives a rank ceiling. Applying the square's *global* rank prefix to both bands forces a positive product mass of offsets with multiple geometric witnesses. In particular a profile whose first-order bands have only isolated cloud-pair offsets (or only star-shaped sharing) cannot survive, even if all the projections are atomic.

## Possible partners and cover capacity

Use four balanced separated clouds at the square centers, their common tight normalization $`s`$, and assume each cloud limit $`\mu_i`$ is purely atomic as a planar probability law. Treat sides and diagonals as separate coarse bands. Partition the pairs in each band into groups $`H`$ according to whether differences of their center lengths are bounded in units of $`s`$. Pass to a subsequence where all pairwise differences converge in the extended reals. For each oriented pair $`e=(i,k)`$ in a group let $`b_e`$ be its limiting center offset from a chosen reference length, and $`u_e`$ its limiting unit direction.

For a fixed limiting offset $`d`$ within a group, make a graph $`G_H(d)`$. Its vertices are the labelled atoms $`(i,x)`$ of the four laws, each of weight $`\mu_i(\{x\})`$. An edge joins $`(i,x)`$ and $`(k,y)`$ precisely when the pair $`e=(i,k)`$ is in $`H`$ and
```math
 b_e+u_e\cdot(y-x)=d.
```
Let $`C_H(d)`$ be three times the infimum weight of a vertex cover of this countable graph. The set of offsets with nonempty graph is countable. In particular $`C_H`$ is Borel, even though the infimum involves arbitrary vertex subsets. For a finite atomic model, these graphs are bipartite (a subgraph of the side cycle or the two diagonals with each cloud expanded into packets), so their cover bounds can be computed by a weighted min-cut. No min-cut computation is needed for the theorem.

**Claim.** Any sequence of original cross-band colors tending to a finite offset $`d`$ in a group, with normalized rank $`j/m\to r`$, satisfies $`r\le C_H(d)`$.

At those colors the other groups have $`o(m)`$ edges: at least one endpoint must escape every fixed bounded normalized set, and the number of such vertices controls edge count by the degree-three cap. Outlier edges likewise contribute $`o(m)`$. Other coarse bands are disjoint. Extract weak limits of the oriented endpoint-edge measures in this group, divided by $`m`$, using tightness from the degree cap. Their summed mass is $`r`$, and their first-order support is given by the offset equations defining the graph. For each cloud separately, the *sum* of its incident edge marginals is dominated by $`3\mu_i`$. This uses the original degree cap across all incident pairs, not a separate degree-three allowance for each pair. Hence all mass is on possible atom edges, and charging it to any vertex cover bounds it above by three times the cover weight. Taking the infimum proves the claim.

## Global prefix constraint

Let $`\nu_H`$ be the sum of the original independent endpoint product offset laws for the pairs in $`H`$, scaled so each pair has mass one. For every $`t\in[0,4]`$,
```math
 \sum_H\nu_H\{d:C_H(d)\le t\}\le t^2/2.
```
Here the sum includes both cross bands. To prove it, for each group take the joint subsequential limit of normalized offset and original rank $`j/m`$, with each pair's edges divided by $`m^2`$. The offset marginal is $`\nu_H`$, by tightness and the first-order distance expansion; the rank variable is bounded. Every point of the joint support can be approximated by actual colors by selecting an edge in successively smaller neighborhoods. The claim therefore implies $`r\le C_H(d)`$ almost everywhere. So the displayed left side is bounded by the total limiting cross-edge mass with normalized rank $`\le t`$. Across all groups collectively this mass is at most $`t^2/2`$: for any $`t'>t`$, the open rank condition $`r<t'`$ has finite mass at most the global prefix sum $`\sum_{j<t'm}j/m^2`$ in the limit. Let $`t'\downarrow t`$. This argument does not require continuity of $`C_H`$, and no rank is counted twice in the original sum: each actual edge belongs to one cloud pair.

## Shared offsets are necessary

There are six cross pairs, giving total product mass six in these units. Setting $`t=3`$ leaves mass at least $`6-9/2=3/2`$ on offsets with weighted cover strictly above one. If all edges at an offset involve a single common cloud, its atoms give a cover of weight one. Therefore at least $`3/2`$ of cross product mass is on offsets with two **disjoint** compatible cloud pairs: for the side cycle any nonempty collection without two disjoint edges is a star, and for the diagonals there are only two disjoint possibilities. This also rules out a first-order model in which every observed offset has just one compatible cloud pair, even if its endpoints are highly atomic and color degrees are three.

The two diagonal pairs alone have product mass two, so this particular bound does not by itself force positive sharing between opposite *sides*. It also does not exclude atomic models with extensively aligned spectra, nor derive a square degeneration from an arbitrary crescent. The weighted prefix condition keeps the actual shared endpoint capacities for testing such models and uses no hypothesis that a specific rank is in the side or diagonal band.
