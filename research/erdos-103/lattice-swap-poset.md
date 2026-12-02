# A matching and a poset enumerate all lattice swaps at a strict jump

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This generalizes the [singly leaking component swap](lattice-defect-components-and-swaps.md): it detects tight subclusters even inside one connected shadow component and also allows the hull to change.

Let $`X`$ be an exact $`n`$-point optimizer at a strict jump $`D(n+1)>D(n)`$, with convex hull $`K`$ and $`m`$ true hull vertices. Fix a unit triangular lattice pose $`\Lambda`$. Let $`B=X\setminus\Lambda`$, and let $`L=(K\cap\Lambda)\setminus X`$ be the inside lattice holes. Make the bipartite graph with edges $`z\,x`$, $`z\in L`$, $`x\in B`$, whenever $`|z-x|<1`$. Let $`h(n)`$ count the isometry classes of all exact optimizers for this order.

**Theorem.** Match all of $`L`$ to distinct members of $`B`$ in this graph. If $`x`$ is matched to $`z`$, put a directed arc from $`x`$ to each blocker of $`z`$. Delete all unmatched vertices of $`B`$ and all vertices that can reach one of them along arcs. Condense the remaining strongly connected components into a partial order by reachability. If its number of order ideals is $`Q`$, then
```math
                            h(n)\ge Q/(4m).
```
In particular $`Q\ge 2^w`$ for width $`w`$, and $`Q\ge 1+s`$ for $`s`$ strongly connected components. For all sufficiently large $`n`$, if $`|B|\le (3/7-\epsilon)n`$ for fixed $`\epsilon>0`$, then $`h(n)\ge Q/12`$. These conclusions are about the unrestricted optimum, because every counted swap preserves exact optimality and uses the same given optimum $`D(n)`$.

## Strict-jump Hall condition and closed sets

For $`T\subseteq B`$, let $`L(T)`$ be the set of holes all of whose blockers lie in $`T`$. Every hole has at least one blocker; an unblocked lattice site could be added immediately, since $`K`$ has diameter $`D(n)`$. Replacing $`T`$ by $`L(T)`$ is unit separated and remains within $`K`$. Hence $`|L(T)|\le |T|`$, by strictness of the jump. For any subset $`Z\subseteq L`$, use $`T=N(Z)`$ to deduce $`|Z|\le |N(Z)|`$. Hall's theorem supplies the required matching.

In an inside-lattice-only swap, removing $`T`$ can only insert holes from $`L(T)`$. Consequently this yields an equal-size swap precisely when $`|L(T)|=|T|`$, and all of $`L(T)`$ must then be inserted. The matching injects $`L(T)`$ into $`T`$. Equality holds precisely if every $`x\in T`$ is matched and, for every such $`x`$, all blockers of its matched hole belong to $`T`$. This is exactly forward closure under directed arcs and avoidance of unmatched vertices. Since a forward-closed set cannot contain a vertex reaching an unmatched vertex, the deleted portion cannot occur in any swap. Conversely the remaining vertices form a forward-closed set, and the allowed $`T`$ are unions of strongly connected components closed under reachability. Taking the direction of the partial order with arc targets lower, this is the poset of order ideals (the number does not depend on the matching, since the tight sets did not).

Distinct ideals yield distinct $`n`$-point sets since the removed off-lattice sites recover $`T`$ exactly. They are feasible at diameter at most $`D(n)`$, so they attain the exact optimum. In a poset of width $`w`$, distinct subsets of a maximum antichain generate distinct ideals: intersect the generated ideal with that antichain to recover the subset. A linear extension supplies $`s+1`$ distinct initial ideals. As a finite sanity check on the matching characterization, 170,834 subsets across 2,208 randomly generated bipartite graphs admitting such a matching were checked against the direct tight-set condition, with no disagreement. The argument here is exact and does not depend on these checks.

## Congruences among varying hulls

Any pair in $`K`$ at distance $`D(n)>0`$ consists of original true hull vertices. In fact the squared distance to either endpoint is strictly convex, so a point that is a proper convex combination of different points in $`K`$ cannot attain $`D(n)^2`$ to any point of $`K`$. All possible target diameter pairs of swaps thus belong to the planar diameter graph on the original $`m`$ hull vertices, with at most $`m`$ edges by [Erdős's diameter graph bound](https://users.renyi.hu/~p_erdos/1946-03.pdf#page=2). For any fixed source optimizer in the swap family, an isometry taking it to another is determined up to two choices by the target ordered image of one fixed diametral pair. This bounds the number of congruent outcomes by $`4m`$.

There is also a diameter pair shared by *all* outcomes. The largest ideal (all surviving components) produces an exact optimizer, hence contains a diameter pair. This pair must consist of original true hull vertices, which cannot be newly inserted at holes; both were thus retained after the maximal swap. Every other swap removes a subset of those same removed sites. In particular one shared true hull vertex $`v`$ has two linearly independent outward supporting normals $`u_1,u_2`$ for $`K`$, and all outcomes, lying inside $`K`$ and retaining $`v`$, have the same support values $`v\cdot u_i`$ in those directions.

For the improved bound, we use that two distinct triangular lattice poses of unit mesh sharing at least one point have direction-lattice intersection of index at least seven in each (or infinite index). To check this, if the intersection shared a nonzero direction vector of squared length less than seven, its squared length would have to be $`1,3,`$ or $`4`$. This follows by checking $`a^2+ab+b^2<7`$ for integral $`a,b`$ with $`|a|,|b|\le2`$. Each of those distances has one orbit under the sixty-degree rotations, so a shared vector at that distance implies the two direction lattices are the same, even if one pose was reflected (reflection is a symmetry of the unit triangular lattice). Given a common point the poses would then agree. Otherwise the intersection, if rank two, is $`\sqrt7`$-separated, so its period-cell area is at least $`7q`$, where $`q=\sqrt3/2`$, by the [planar periodic packing bound](lattice-defect-components-and-swaps.md) after scaling. The infinite-index case needs no bound on cell area.

For different poses $`\Lambda,g\Lambda`$ sharing a site, choose seven different coset representatives of the direction-lattice intersection in the direction lattice of $`\Lambda`$, each of length at most six. One can do so because the quotient is generated by the two unit basis steps and their negatives; the radius-six ball in a connected graph with at least seven vertices contains at least seven vertices. Shifting $`(\Lambda\cap g\Lambda)\cap K`$ by these seven vectors gives disjoint subsets of $`\Lambda`$ in the outer width-six offset of $`K`$. Thus
```math
 \#((\Lambda\cap g\Lambda)\cap K)\le \frac{|K|}{7q}+O(D(n))
                                  \le n/7+O(D(n)).
```
Here the elementary $`O(D)`$ bound is from counting cells in the bounded-width boundary strip. Use also the isodiametric bound and the translated triangular lattice comparison on disks of diameter tending to $`D(n)`$ from below. An isometry $`g`$ between two outcomes requires at least $`n-2|B|`$ points in that intersection by counting sites that are on-lattice at both source and target. Since $`D(n)\asymp\sqrt n`$, the hypothesis $`|B|\le(3/7-\epsilon)n`$ contradicts the intersection bound for sufficiently large $`n`$. Hence every congruence between outcomes preserves $`\Lambda`$.

There are at most twelve possible orthogonal linear parts $`O`$ of an isometry preserving $`\Lambda`$. For fixed source $`Y`$ and such $`O`$, if $`OY+t`$ is a target outcome, then
```math
                u_i\cdot t=v\cdot u_i-h_Y(O^\mathsf{T}u_i)
                \qquad (i=1,2),
```
where $`h_Y`$ is the support function. The independent normals determine $`t`$ uniquely, even though the outcome hulls need not agree. Thus at most twelve outcomes can lie in any one isometry class.

This reduces a concrete strict-jump route to forcing enough *tight* inside shadow sets. The previous finite-shadow expansion controls outside plus inside holes, but does not bound the width or size of the surviving poset. It is possible in an abstract Hall graph for every matched vertex to reach an unmatched one, making the poset empty; nothing here excludes that pattern for actual optimizers.
