# Capturing whole hyperedges by rotating a longest Berge path

**Partial structural theorem for Erdős #642, Erdős worker 22.** Let $`P=(v_0,e_1,v_1,\ldots,e_p,v_p)`$ be a longest Berge path in a finite hypergraph, with $`p\ge1`$. Its base points $`S=\{v_0,\ldots,v_p\}`$ are distinct and its hyperedges are distinct. There is a nonempty set $`A\subseteq S`$ of endpoints reachable with $`v_0`$ fixed. Set $`U=A\cup A^-\cup A^+`$, with predecessors and successors taken in the original base-point order of $`P`$. Then $`|U|\le3|A|`$, and **every hyperedge meeting $`A`$ is entirely contained in $`U`$, except possibly the at most $`2|A|`$ original path hyperedges immediately incident with $`A`$ along the path**. The statement includes edges used elsewhere in the original path. No uniformity, degree bound or linearity is needed for the capture.

## Two rotations

In any reached path write the current endpoint as $`a=v_p`$, using its current order in the following rules.

* If an unused hyperedge $`e`$ contains $`a`$, every point of $`e`$ already lies in $`S`$ by maximality. For any $`v_i\in e`$ other than $`a`$, replace $`e_{i+1}`$ by $`e`$ to go from $`v_i`$ to $`a`$, then follow the reversed tail to $`v_{i+1}`$. The new endpoint is $`v_{i+1}`$.
* If a used hyperedge $`e_j`$ contains $`a`$, keep its prefix through $`v_{j-1}`$, use $`e_j`$ to go directly to $`a`$, and reverse the remaining tail to $`v_j`$. The new endpoint is $`v_j`$. The terminal hyperedge gives the unchanged path.

Take $`A`$ over all finite sequences of these rotations. All reached paths have base set $`S`$ and remain longest. Each rotation can remove just one consecutive base-point pair, and one endpoint of that pair becomes active. More precisely, even if the pair stays consecutive but its representing hyperedge changes, one endpoint becomes active. Thus an original consecutive pair with neither end in $`A`$ persists with its original representing hyperedge throughout every sequence, up to direction.

Whenever an unused hyperedge $`e`$ meets the *current* endpoint, it lies in $`U`$. Indeed, a point $`b\in e\setminus U`$ would have every original path adjacency at $`b`$ still present, with all such neighbors outside $`A`$. Rotating with $`e`$ at $`b`$ makes its neighbor in the direction of the current endpoint active, a contradiction. At the root there is just one such original neighbor. In particular any hyperedge inserted for the first time during a rotation sequence lies wholly in $`U`$.

Now take any hyperedge $`e`$ meeting $`A`$, and reach an endpoint $`a\in e`$. If $`e`$ was absent from the original path, it was either inserted earlier, or is unused in the reached path. Both cases put it in $`U`$. If $`e`$ was an original path edge between two points outside $`A`$, it persists with both those points. The used-edge rotation would make one of them active. This excludes that case and proves the theorem.

Moreover, the set of *partially contained* path hyperedges, those with a point outside $`S`$, is identical on every reached path. Only the first rotation can exchange hyperedges, and the incoming hyperedge is contained in $`S`$. The outgoing one contains the new endpoint; if it had an outside point the new path could be extended through it.

## Consequences in the transversal reduction

In a linear $`k`$-uniform family, each $`a\in A`$ has degree at most $`k|A|/(k-1)`$. In a reached path ending at $`a`$, each of its $`u`$ used incident hyperedges yields a distinct active endpoint by its position. Its $`w`$ unused incident hyperedges have mutually disjoint sets of $`k-1`$ other points. Rotating at those distinct positions on the current path yields $`(k-1)w`$ distinct active endpoints. Consequently $`u\le|A|`$ and $`w\le |A|/(k-1)`$.

In a [degree-separated transversal family](GRADED-TRANSVERSALS.md) with minimum point degree $`T`$ and consecutive degree ratio at least $`M`$, let $`A_1=A\cap V_1`$ in the most abundant class. The transport from all classes above $`V_1`$ used in that reduction gives
```math
|A\setminus A_1|\le \frac{|U\cap V_1|+2|A|/T}{M-1}
                \le \frac{3+2/T}{M-1}|A|.
```
Indeed each higher active point splits one unit over its incident hyperedges. An edge contained in $`U`$ sends its part to $`U\cap V_1`$, whose total capacity per point is at most $`1/(M-1)`$ by degree separation. Each exceptional edge with first point $`z`$ contributes at most $`\sum_{h=1}^{k-1} M^{-h}/d(z)\le1/((M-1)T)`$ higher active mass.

For $`M\ge11`$ this gives $`|A_1|\ge |A|/2`$. When retaining just the hyperedges wholly contained in $`U`$, the total number of incidences lost at $`A_1`$ is at most $`2|A|\le4|A_1|`$, because every exceptional hyperedge contains only one first-class point. At least half of $`A_1`$ therefore retain all but at most eight of their original hyperedges **in full**. All of their surviving neighbors in every other class lie on one Berge path. After restricting to edges at those chosen first-class points, the degrees of the higher points may drop substantially. Also these complete hyperedges need not themselves be used by the path. Those are the obstacles to obtaining a chord-rich cycle from this capture.

[Ordinary lollipop rotations](README.md) · [Full conjecture](https://www.erdosproblems.com/642) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)

## A size bound from full terminal edges

Among longest paths choose one maximizing the sum of the class indices of its base points. Any reached path uses the same points and has the same optimum. If its endpoint is in $`V_1`$, its terminal hyperedge is wholly in $`S`$. Indeed any point of that edge outside $`S`$ is in a higher class, and replacing just the endpoint by it improves the sum at the same length.

Put $`\epsilon=(3+2/T)/(M-1)`$. At least $`(1-3\epsilon)|A|`$ active first-class points have no neighbor in $`A`$ on the original base-point order. In fact every point of $`A\setminus V_1`$ excludes at most two first-class neighbors, and two first-class points cannot be consecutive. For each such first-class point $`a`$, at least one of its original incident path hyperedges is fully contained in $`S`$. This holds immediately for the original endpoint if it is $`a`$. Otherwise take a rotation sequence first reaching $`a`$ at its last step. Until that step neither original adjacency at $`a`$ can have changed, since such a change would have activated $`a`$ or one of its two original neighbors. The last rotation retains one of those original incidences at $`a`$ as the terminal incidence. Its hyperedge is therefore full. The selected original hyperedges for distinct first-class points are distinct.

The original incidence-graph path has $`2p+1`$ vertices. Its induced graph contains at least $`k(1-3\epsilon)|A|`$ edges contributed by these fully contained path labels. In an admissible graph the [path edge bound](TRACEABLE.md) caps this at $`12p`$. For example, $`M\ge61`$ and $`T\ge2`$ imply $`|U|\le45p/k`$. This also bounds the size of the support receiving the complete hyperedges from the preceding reduction. It gives no uniform lower bound on the degrees at the higher points after restriction.
