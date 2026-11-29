# Endpoint representatives and the universal-vertex case

**Partial result for [Gallai's path decomposition conjecture](README.md), Erdős #583.** The sharp shared-apex rate is equivalent to an integral endpoint assignment problem. That assignment is settled by the published Lovász–Bucić–Montgomery endpoint theorem; the finite one-copy problem is distinct. The equivalence includes a finite certificate of failure. The published endpoint theorem rules out this type of counterexample; the useful consequence is an exact construction for shared universal marks.

Let $`B`$ be a simple graph, let $`A\subseteq V(B)`$, and add a vertex $`w`$ adjacent to exactly $`A`$. For an edge partition $`\mathcal D`$ of $`B`$ into nonempty simple paths, let $`\nu_A(\mathcal D)`$ be the maximum number of paths that can be assigned distinct vertices of $`A`$, each an endpoint of its assigned path. Let $`q_w`$ be the minimum number of paths avoiding $`w`$ in a path partition of the augmented graph. Then
```math
q_w=\min_{\mathcal D}\bigl(|\mathcal D|-\nu_A(\mathcal D)\bigr).
```
For the lower bound, cut any path partition of the augmentation at $`w`$ and discard singleton spokes. Each resulting nonempty piece from a path through $`w`$ has a distinct neighboring endpoint, identified by its original spoke. All remaining pieces are paths avoiding $`w`$. Conversely, match a maximum set of base paths to their endpoints in $`A`$ and attach each of the assigned spokes. Make unused spokes single-edge paths. Exactly the unassigned base paths avoid $`w`$, proving equality. No same-copy join is required.

For $`A=V(B)`$, call the common deficit $`\delta(B)`$. Form the **endpoint multigraph** of a path partition: its vertices are those of $`B`$, and each path contributes an edge between its two ends. Distinct representatives exist exactly when every connected component of this multigraph is a pseudoforest, meaning it has at most one cycle. Indeed a representative assignment orients the multiedges towards distinct vertices. Trees can be oriented away from a root and unicyclic components can orient their cycle cyclically and their trees away from the cycle. The same construction after deleting cycle edges shows, exactly,
```math
\delta(B)=\min_{\mathcal D}\sum_C\bigl(|E(C)|-|V(C)|\bigr)_+,
```
where $`C`$ ranges over components of the endpoint multigraph. To see that the deletions suffice, keep a spanning tree in each component and at most one extra edge. Conversely any set of represented edges of one component has size at most its vertex count.

## Finite counterexample amplification

For the cone $`G=B+w`$ with universal $`w`$ and $`t=|V(B)|`$, the single-root outside-endpoint minimum is
```math
c_w(G)=t+2\delta(B).
```
Every path through $`w`$ uses either two spokes internally, contributing two exterior endpoints, or one spoke at an end, contributing one. Paths avoiding $`w`$ contribute two more exterior endpoints each. Equivalently one can use the [exact branch replacement identity](BRANCH-REPLACEMENT.md).

Identify the universal vertices of two copies of $`G`$. By the [wedge formula](PENDANT-PROBES.md#uncapped-budget-and-repetition), the resulting cone on $`2t+1`$ vertices has path number exactly $`t+2\delta(B)`$. Thus any positive deficit in a simple base graph immediately gives a full Gallai counterexample, on twice the base order plus one. Conversely the Gallai bound for all cones implies $`\delta(B)=0`$ for every simple base, since the two-copy host is itself a cone.

This is a necessary condition for the universal-vertex restriction of Gallai and exactly determines the repeated-base cone rate. A zero deficit alone does not exhibit a sharp partition of one unamplified cone: joining two paths at their common apex may create a repeated private vertex.

## The assignment exists by a published theorem

[Bucić–Montgomery, Corollary 22](https://rhmontgomery.warwick.ac.uk/papers/28cyclepacking.pdf#page=20), deduced from Lovász's path-cycle theorem, supplies an edge partition in which each vertex is an endpoint at most twice. The endpoint multigraph of this partition has maximum degree two. Hence orient it with indegree and outdegree at most one and take one end of each oriented edge. In particular $`\delta(B)=0`$ for every simple base. The distinct-endpoint statement is a consequence of the published theorem, not a new conjecture resolution. [Li's perfect path double-cover theorem](https://doi.org/10.1002/jgt.3190140604) gives the related statement for double covers; the Bucić–Montgomery deduction supplies the required single cover.

If a cone has base components of sizes $`t_1,\ldots,t_j`$ and each $`t_i\le\lceil t/2\rceil`$, the same argument gives its exact path number $`\lceil t/2\rceil`$. After assigning representatives, every component contributes $`t_i`$ spoke paths, including unused spokes as single-edge paths. Pair all but at most one across components, which is possible by maximum matching in the complete multipartite graph of component sizes. The branch sets are disjoint, so those joins are simple. The apex degree gives the matching lower bound. This includes the repeated-base hosts, but the one-copy cone over a connected base need not have such a cross-component matching. The full finite cone problem is not resolved here; see [Chu–Fan–Zhou, Theorem 1.5](https://www.sciencedirect.com/science/article/pii/S0012365X25003334) for a published bound.

## The exact finite obstruction is a compatibility matching

For arbitrary $`A`$ and any supplied base partition, choose a partial endpoint assignment $`M`$ to distinct neighbors of $`w`$. Attach its assigned spokes to those paths. Include every unassigned spoke as a singleton ray. Define the **compatibility graph** on these $`|A|`$ rays by declaring two compatible if they have no common base vertex. Write $`\mu`$ for its maximum matching size, and $`q`$ for the number of unassigned base paths. The exact one-copy path number is
```math
p(B+w)=\min_{\mathcal D,M}\left(q+|A|-\mu\right).
```
Every compatible matching can be joined at $`w`$, saving one path per pair. Conversely, cut the paths at $`w`$ in any global optimum. The resulting rays can be represented by such a base partition and partial assignment, and each two-spoke original path gives a compatible pair. This proves equality.

For a cone with odd base order $`t`$, the Gallai bound is therefore equivalent to an assignment with $`q=0`$ and a matching of size $`\lfloor t/2\rfloor`$. For even $`t`$ it permits either $`q=0`$ with a matching of size at least $`t/2-1`$ or $`q=1`$ with a perfect matching. In contrast to the shared-apex case, endpoint multiplicity at most two does **not** by itself imply enough compatibility for a supplied partition. For example, take the base consisting of the edge-disjoint paths $`0,1,2,3,4`$ and $`0,2,4,1,3`$. Whatever distinct starts are selected, each nontrivial ray contains all five base vertices and has no compatible partner. This supplied assignment needs four paths after joining spokes. The cone nevertheless admits a three-path partition (checked directly by the verifier). Thus proving the one-copy conjecture needs a choice or adjustment of the base decomposition, not only a Hall certificate on its endpoints.

## Several universal marks, with arbitrary edges in the private base

Let $`S`$ consist of $`s\ge2`$ vertices, all adjacent to every private vertex of an arbitrary $`t`$-vertex simple graph $`B`$. Ignore edges within $`S`$ in the shared-terminal template. Then the [exact rate](SHARED-TERMINALS.md#an-exact-asymptotic-rate) is **exactly** $`t/2`$, even with arbitrary internal edges of $`B`$.

Take Bucić–Montgomery's path partition of $`B`$ and orient its endpoint multigraph with indegree and outdegree at most one. Use two fixed marks for starts and ends respectively. Extend each path by the corresponding spoke at each end. Each extended path is a transit between the two marks, and no spoke is used twice. At each private vertex pair its unused spokes arbitrarily into two-edge transits, leaving at most one ray. This produces a local partition with no free pieces and at most $`t`$ rays. A transit can be split at a private interior vertex to add two rays; by splitting enough and, if necessary, averaging two adjacent choices, make the mean number of rays exactly $`t`$. Since the number of spoke edges is $`st`$, the mean number of transits is then $`(s-1)t/2`$.

Average these local profiles over all $`s!`$ mark permutations. Every ray type has the same mean and every transit type has the same mean. A pattern that visits every mark in a uniformly random order with one ray at either end has exactly this mean profile when taken at total rate $`t/2`$. The lower bound follows because each shared mark has $`rt`$ incident private edges and a path uses at most two of them. Thus the rate is exact. This uses the published endpoint theorem but the symmetric template also has a finite consequence.

The averaging uses denominators dividing $`2s!`$: the only preliminary mixture is an equal mix, and the pattern coefficients are $`t/(2s!)`$ before consolidating identical patterns. The cyclic template lift therefore produces exactly $`rt/2`$ paths on the amplified host without mark edges whenever $`r`$ is a positive multiple of $`2(s+1)s!`$. If the graph on the marks itself has a partition within its Gallai ceiling, cover its fixed edges separately to get the ordinary Gallai bound for the combined host. This covers complete marks, for example, by the classical complete-graph path partitions. It asserts neither the same exact rate without full adjacency to the marks nor a sharp finite count at every copy count.

[Reproducible checks](verify_endpoint_representatives.py).
