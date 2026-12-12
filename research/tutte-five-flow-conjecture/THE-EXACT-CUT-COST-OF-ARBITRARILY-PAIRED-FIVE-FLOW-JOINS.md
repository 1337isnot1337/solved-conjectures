# The exact cut cost of paired five-flow joins

Take a connected loopless cubic graph $`K`$, subdivide $`2k`$ distinct edges and pair their new vertices by $`k`$ joining edges. Fix signs $`\chi_v\in\{-1,1\}`$ on the old vertices with sum zero. An integer lift with these signs has divergence $`5\chi_v`$ at each old site, using odd currents in $`\{-3,-1,1,3\}`$. Its reduction modulo five is a physical nowhere-zero flow. Conversely these four integers represent the four nonzero residues uniquely, and a cubic vertex conserving modulo five necessarily has lifted divergence $`\pm5`$.

For an old vertex set $`X`$ write $`d(X)=|\delta_K(X)|`$, $`\chi(X)=\sum_{v\in X}\chi_v`$, and $`q(X)`$ for the number of prescribed pairs whose four old edge ends meet both shores. Repeated owners are counted as ends. **Every assignment of currents $`\pm3`$ on the joins extends at these old signs exactly when**
```math
            3d(X)-5|\chi(X)|\ \ge\ 2q(X)\qquad\text{for all }X.
```
This criterion has no restriction on girth, width, number of pairs, or adjacency among the marks. Scaling the resulting flows gives the other common nonzero magnitude. The [unspaced reconnection theorem](ALL-PRESCRIBED-JOINING-SIGNS-WITHOUT-SPACING-BETWEEN-MARKED-EDGES.md) proves existence under native width and defect hypotheses. Here we retain every original cut and also give an exact tensor for the successful subset of sign choices.

## Eliminating the subdivision sites

Write $`\sigma_e=1`$ at the tail of a join carrying $`3`$ outward and $`\sigma_e=-1`$ at its mate. The two other arms must have total outward divergence $`2\sigma_e`$, since the full cubic star has divergence $`5\sigma_e`$. Remove the joins and prescribe these residual divergences and $`5\chi_v`$ at old vertices. Integral currents in $`\{-3,-1,1,3\}`$ exist exactly when the absolute demand on every shore is at most three times its boundary. Indeed in fixed reference directions substitute $`-3+2y`$ with integral $`0\le y\le3`$; the shifted demands are even before division by two, and the integral transshipment cut theorem applies.

Write $`r_e(X)`$ for the number of ends of a marked edge in $`X`$, and $`h(X)`$ for the number of marked edges with exactly one end in $`X`$. With the old shore fixed, the optimal choice of a subdivision site in the upper-demand inequality contributes $`\sigma_e r_e(X)+\mathbf1_{r_e(X)=1}`$ beyond the old expression $`5\chi(X)-3d(X)`$. If both ends are inside or both outside, putting the new site on the opposite side costs six units of capacity and can save at most two units of demand. If exactly one end is inside, both placements have the same boundary cost and the larger demand is selected. Complements supply the lower inequality. Hence a particular sign vector extends precisely when
```math
       \left|5\chi(X)+\sum_{e\ \mathrm{marked}}\sigma_e r_e(X)\right|
                 \le 3d(X)-h(X)\qquad\text{for all }X.
```
For a pair $`f,g`$, maximizing over its two signs adds $`|r_f-r_g|`$. Together with its contribution to $`h`$ this equals two on any split of its ends, and zero when its ends all lie together. Maximizing the absolute value independently across all pairs proves the stated criterion.

## A tensor on the marked terminals

Suppose there is an ordinary native lift with the old signs $`\chi`$. Such a lift exists exactly when $`5|\chi(X)|\le 3d(X)`$ on every old shore. Carry each native integer value unchanged through the subdivision of its edge, giving zero at the new sites. On every reference edge of the subdivided graph with value $`a`$ give the forward arc capacity $`(3-a)/2`$ and its reverse $`(3+a)/2`$. In this directed network a unit transfer changes an old current by two. The new joining signs extend exactly when it can route one unit from each positive subdivision to the negative subdivisions, allowing the paths to reach any sinks in that set. Adding these integral adjustments to the old currents is sufficient, and subtracting two admissible lifts and dividing by two proves necessity. For a single join some orientation succeeds exactly when its two subdivisions are comparable by directed reachability. This recovers the [one-join residual reachability criterion](TERMINAL-REACHABILITY-AT-ZERO-FIVE-FLOW-SLACK.md) and its [fixed-signing formulation on two marked subdivisions](ALL-SIGNING-SECTORS-FOR-RESTORING-AN-EDGE-BETWEEN-TWO-SUBDIVISIONS.md#exact-inequalities-for-all-old-signings). In a failure on both signs their forward reachable sets have no outgoing residual capacity. Across each of these native subdivided cuts every edge carries a saturated outward old current. In particular its width is a multiple of five by the old divergence equation.

The whole prescribed-sign support is encoded by a $`2k`$ by $`4k`$ matrix over a rational-function field. Make a directed vertex for each unit slot of each residual arc. A slot may lead to each next slot based at its head. At each subdivision $`z`$ add two entrance vertices and one exit vertex. Join each entrance there to its exit and to the slots starting there, and each slot ending there to its exit. The exit vertices have no outgoing arcs. Select both entrance vertices at each positive subdivision. Vertex-disjoint paths from these $`2k`$ entrances to all $`2k`$ exits are equivalent to the required transfer. One may keep one unit locally at each positive site and send the other along its transfer path. Conversely the paths supply two units at every positive and remove one at every site, hence give net demand of the required signs. The slots enforce the capacities even when several paths go through the same old site.

Give every directed adjacency in this new graph a separate indeterminate, let $`A`$ be the weighted adjacency matrix, and take the entrance-to-exit block of $`(I-A)^{-1}`$. Transpose it and call its two columns at $`z`$ the vectors $`u_z,v_z`$. The minor on any $`2k`$ selected entrances is nonzero precisely when they admit disjoint paths to the exits. By the complementary minor identity its numerator, up to sign, is the determinant of $`I-A`$ with the exit rows and the selected entrance columns deleted. The permutation expansion decomposes into disjoint entrance-to-exit paths, ordinary directed cycles, and fixed sites. A family of paths without cycles gives a monomial with coefficient $`\pm1`$, unique because its individual adjacency variables identify the paths. Conversely a nonzero term supplies the paths. The common denominator has constant coefficient one.

For ordered pairs $`(f_i,g_i)`$, writing the marked subdivision by its edge name, the top exterior power
```math
  \bigwedge_{i=1}^k
     (u_{f_i}\wedge v_{f_i}+t_i\,u_{g_i}\wedge v_{g_i})
```
has one coefficient per sign word, and that coefficient is nonzero exactly for a physical realization with the old signs. The dimension $`2k`$ depends only on the number of joins. In particular, if this polynomial vanishes for an ordinary row, every coefficient for that row fails. A general proof needs positivity on at least one suitable signing of a smaller graph, or a way to realize the joins while changing the old signs.

[Exact replay of the quartet inequalities, physical cotree flows and exterior-power coefficients](verify_quartet_cut_cost.py).
