# Exact gluing across two shared vertices

For [Gallai’s path decomposition conjecture](README.md), the [cut-vertex formula](README.md#exact-composition-across-the-block-cut-tree) counts endpoints only. With two shared vertices that is insufficient: concatenating two paths can repeat the other shared vertex. Moreover, two paths in the same side can intersect away from the boundary. There is nevertheless a finite profile giving exact composition through two shared vertices, with a polynomial splice optimization for supplied local decompositions.

## Interface data

Let $`G=H_1\cup H_2`$ be simple, with edge-disjoint sides intersecting in exactly the two vertices $`u,v`$. If the graph has an edge $`uv`$, assign it to one side only. Fix decompositions $`\mathcal P_1,\mathcal P_2`$ into nonempty simple paths. A path that has a boundary endpoint is one of these types:

- $`U_0,V_0`$: it ends at just one port and avoids the other.
- $`U_1,V_1`$: it ends at the named port and uses the other internally.
- $`T`$: its two endpoints are $`u,v`$.

All other paths are inert for splicing at endpoints. Let $`t_i`$ count the $`T`$ paths on side $`i`$. For side $`i`$ form a bipartite graph between its $`U_0`$ and $`V_0`$ paths, with an edge when the two paths are vertex-disjoint in that side. Let $`b_i`$ be its maximum matching size. The profile consists of the path count, the five type counts, and $`b_i`$.

## Exact maximum savings for a fixed pair of decompositions

Every simple merged path has at most two side changes, because each change uses one of the two ports and a simple path visits each port at most once. A two-change path is a triple: one central path of type $`T`$ on one side and two exterior paths on the other. The latter must be of types $`U_0,V_0`$ and vertex-disjoint. These conditions also suffice, since the two sides intersect only in the specified ports.

Choose integers $`x_1,x_2`$ with
```math
0\le x_1\le \min(t_1,b_2),\qquad
0\le x_2\le \min(t_2,b_1).
```
Use $`x_i`$ triples centered on side $`i`$. The two directions can be realized simultaneously: centers use $`T`$ paths while exterior pairs use only $`U_0,V_0`$. Select any required number of pairs from a maximum matching for the opposite side. Vertex-disjointness is required **within** each triple, not between distinct output paths. Subtract the used paths from each type inventory.

Now a one-change path uses one remaining path from each side. Join at a common endpoint port precisely when at least one of the paths avoids the other port. This condition is necessary and sufficient for simplicity, since all possible shared vertices belong to $`\{u,v\}`$. In particular a remaining $`T`$ path may join a clean single-port path at either of its ports, but cannot be used twice in a one-change join. Make the bipartite compatibility graph on the remaining paths and let $`M(x_1,x_2)`$ be its maximum matching size.

The exact maximum saving from $`|\mathcal P_1|+|\mathcal P_2|`$ is
```math
\max_{x_1,x_2}\big(2x_1+2x_2+M(x_1,x_2)\big).
```
For the upper bound, classify the final paths according to whether they make zero, one, or two side changes. The triples consume the stated resources and the one-change paths form a compatibility matching on what remains. For the lower bound realize the triples and extend by a maximum matching of remaining paths. The value of $`M(x_1,x_2)`$ depends only on the type counts, not on which feasible triples were chosen, because its compatibility test is exactly the same for all paths of a given type. Without the exchange below, one can enumerate quadratically many choices of $`x_1,x_2`$ in the input path count; each evaluation is a bipartite matching (or a constant-size capacitated flow on the types). The maximizing splices can be reconstructed from the two initial disjoint-pair matchings and the final compatibility matching.

To obtain the exact unrestricted path number $`p(G)`$, minimize the two local counts minus this saving over all attainable local profiles. For necessity, cut an optimal global decomposition at each side change: the resulting contiguous fragments are simple local paths that partition the appropriate edges. The optimal global decomposition is among the valid mergers of those fragments. Sufficiency is the direct construction. This does not claim that local profiles of arbitrary sides can themselves be computed in polynomial time.

### Maximizing both triple counts is optimal

The displayed grid maximum always has a maximizer at x₁ = min(t₁,b₂) and x₂ = min(t₂,b₁). In particular only one residual matching value is needed.

Fix x₂ and increase x₁ by one while it is below its maximum. The residual inventory loses one center T on side 1 and one clean path at each port on side 2. Since all single-join adjacencies depend only on type, use arbitrary representatives of those three types to compare the two residual matching values. The larger triple inventory is independently realizable by its disjoint-pair capacity, even if these representatives would not themselves form a triple.

Start with a maximum matching in the old residual graph. Deleting the three representatives breaks at most three matching edges. If three break, the old partner of T is a surviving clean side-2 path at some port p. The deleted clean side-2 path at p had a surviving side-1 partner ending at p; this is distinct from T because all three lost edges were different. Both partners are now free. Join them at p, which is legal because the surviving side-2 path is clean. The loss is at most two after the repair. This is also the bound if at most two edges were broken. The extra triple saves two paths, so the total saving cannot decrease. Axis symmetry gives the same result for increasing x₂. The argument compares successive optimal residual inventories and does not require preserving a specific old triple witness.

Let Lᵢ,Rⱼ be the residual left and right type counts at the two maxima. Put N(S) for the right types compatible with at least one left type in S. The residual matching value is

~~~text
min over S ⊆ {U0,V0,U1,V1,T} of [ sum(i not in S) L_i + sum(j in N(S)) R_j ].
~~~

Indeed the type flow has capacity Lᵢ from the source, Rⱼ to the sink, and effectively infinite capacity on compatible type arcs. For a cut whose source side contains exactly S of the left types, all types in N(S) must be on that side in any finite cut, and adding other right types cannot improve it. This is a fixed 32-cut calculation once both profiles are known. A capacitated flow recovers a matching witness on the actual remaining pieces. Obtaining the disjoint-pair capacities b₁,b₂ still takes the separate geometric matching calculations.

For a repair fixture, label the ports 0 and 1. Use side-1 pieces (0,2,1), (0,3,1,4), (1,5,0,6), and side-2 pieces (0,7), (0,8), (1,9), (7,9). Initially join the center to (0,8) and the other two side-1 paths to (0,7) and (1,9) respectively. Using the center with (0,7) and (1,9) breaks all three old joins. The freed (0,8) and (0,3,1,4) join at 0, retaining total saving three.

The [checker](verify_two_port_gluing.py) compares the maximal-triple, 32-cut evaluation on 12,000 generated profiles against the full count-grid reference and on 5,003 path collections against direct simple concatenation and exact cover, including the repair fixture.

## Why the disjoint-pair statistic matters

Take $`H_1`$ with its one path $`u-e-v`$. In the first version of $`H_2`$ choose the three paths $`u-a-c`$, $`v-b-d`$ and $`c-d`$. In the second choose $`u-a-c`$, $`v-b-c-d`$ and $`a-b`$. Here a dash means a consecutive edge and all seven vertex names are distinct. Both sides are connected and the two versions have identical type counts and path counts. But only in the first version do the clean $`u,v`$ paths on side two avoid each other. The first admits a triple saving two paths; the second has no triple and saves only one. This is a separation for supplied decompositions, not a claim about the optimally redrawn local decompositions in these two small graphs.

Previous separator methods in [Botler et al.](https://doi.org/10.1016/j.disc.2019.01.020) and [Zhang–Liu–Hong](https://arxiv.org/html/2611.21673v1) use local path modifications in restricted classes. The formula here keeps the local path pieces fixed and separates all legal concatenations from the harder problem of obtaining suitable local profiles. It does not show that every two-separator supplies enough saving for the Gallai bound; the conjecture remains open.

## Boundary deficits near the Gallai ceiling

The 32-cut minimum reduces to nine explicit linear forms. Write the residual counts in order (U0,V0,U1,V1,T) as (a,b,c,d,t) and (A,B,C,D,T). In the table, S is the source-side set of left types.

| S | Cut value |
| --- | --- |
| ∅ | a+b+c+d+t |
| U1 | a+b+d+t+A |
| V1 | a+b+c+t+B |
| U0,U1 | b+d+t+A+C+T |
| V0,V1 | a+c+t+B+D+T |
| U1,V1,T | a+b+A+B |
| U0,U1,V1,T | b+A+B+C+T |
| V0,U1,V1,T | a+A+B+D+T |
| All five | A+B+C+D+T |

To derive the table, enlarge S by every type whose neighbor set is contained in N(S). This leaves N(S) unchanged and can only lower the cost outside S. The five neighbor sets, in order, are {U0,U1,T}, {V0,V1,T}, {U0}, {V0}, {U0,V0}. Their closed subsets under the stated enlargement are exactly the nine rows: with neither U0 nor V0 selected, the closure is one of ∅, {U1}, {V1}, {U1,V1,T}; with one selected, its corresponding single-port dirty type is automatically selected, and the other two dirty/transit types are either both present or both absent. With both clean types selected the closure is the full set. The minimum of these values is therefore exact for every residual inventory.

A particularly small version applies when the supplied side partitions already satisfy their respective Gallai ceilings. Put nᵢ = |V(Hᵢ)| and let sᵢ = ceil(nᵢ/2) − |Pᵢ| be the nonnegative slack. Because two vertices are shared, the number of joins needed for the global ceiling is

~~~text
max(0, 1 + [n₁ odd and n₂ odd] − s₁ − s₂).
~~~

This follows by separating the parity cases in the three ceilings. At most two joins are needed. A feasible triple therefore suffices immediately. With no feasible triple, success for demand one is exactly the presence of a compatible pair. For demand two, success is exactly the presence of two disjoint compatible pairs. Equivalently, failure for demand two means the compatibility graph is empty or all of its edges meet one actual piece. Indeed, fix any compatible edge. If there is no disjoint edge, every other edge meets one of its ends; an edge meeting only its left end and one meeting only its right end would themselves be disjoint. This also explains why one nonempty compatibility type does not by itself imply a single bottleneck: it may contain several actual pieces.

Even optimal local path counts do not force that required saving for arbitrary chosen profiles. Take two 4-cycles sharing exactly their opposite vertices u,v. Each has path number two and can be partitioned into its two u–v arcs. These supplied profiles contain only T paths, hence no triple or single join. The union is the complete bipartite graph with parts {u,v} and {a,b,c,d}; redraw it as a–u–b–v–c and c–u–d–v–a. It thus obeys the Gallai ceiling despite the total failure of the chosen merger. This obstruction is about **choosing** local profiles, not a counterexample to Gallai or a computational special-case claim.

The checker compares the nine cuts against all 32 cuts for all 59,049 profiles with counts at most two on each side, repeats the triple-count tests at larger counts, and verifies the two-cycle obstruction and redrawn edge cover.
