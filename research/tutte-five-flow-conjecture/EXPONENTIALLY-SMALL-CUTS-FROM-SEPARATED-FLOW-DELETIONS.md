# A deletion core below five forces a cut with exponentially small expansion

Let $`G`$ be a simple cubic three-edge-connected graph with no nowhere-zero five-flow and girth at least $`2m+2`$. Delete a nonempty set $`R`$ of edges such that endpoints of different deleted edges have distance at least $`2m+1`$ in $`G`$. Keep the degree-two endpoints as marks in $`H=G-R`$. Suppose $`H`$ admits a circular $`r`$-flow with $`r<5`$. Subdividing an edge preserves its circular flow number, so this tests the suppressed deletion core whenever it is bridgeless. Put $`p=r/(5-r)`$. If $`m>\lceil p\rceil`$, there is a connected set $`S`$ in $`H`$ of at most half the vertices of $`G`$, containing $`k\ge2`$ marks, such that
```math
 \begin{gathered}
 |\partial_H S|\lt pk,\qquad |\partial_G S|<(p+1)k,
 \\ |S|>k\big(2^{m-\lceil p\rceil}-1\big),\qquad
 \frac{|\partial_G S|}{|S|}<\frac{p+1}{2^{m-\lceil p\rceil}-1}.
 \end{gathered}                                                     \tag{1}
```
The sets $`S`$ for different deletions can differ. A fixed gap below five on one core forces an exponentially sparse cut in the original graph as $`m`$ increases.

## Finding a cut from a failed extension

Fix an orientation and an $`r`$-flow on $`H`$ with currents in $`[1,r-1]`$. Orient each deleted edge with prescribed unit current. If $`H`$ could meet the compensating demands with integral currents in $`[1,4]`$ in its given orientation, these edges would restore a five-flow on $`G`$. Thus the integral transshipment cut criterion gives a violated inequality. On a side with $`a`$ edges outward and $`b`$ inward the two directional capacities are $`4a-b`$ and $`4b-a`$. Both are at least $`(a+b)/p`$ by conservation of the given $`r`$-flow. Complementing a cut interchanges these capacities, so use the side with at most half the vertices. Its demands and directed capacities add over its connected components in $`H`$. Choose a component $`S`$ still violating the corresponding inequality. If it has $`k`$ marks its absolute net demand is at most $`k`$, hence $`|\partial_H S|<pk`$. A zero-mark set cannot violate an inequality. A one-mark set has nonempty boundary by three-edge-connectivity of $`G`$, and both its integral capacities are therefore at least one. This proves $`k\ge2`$. Deletion loses at most one boundary edge per mark, giving the bound on $`|\partial_G S|`$. [Integral cut criterion and circular-flow capacity](CIRCULAR-FLOW-NUMBERS-AFTER-SIMULTANEOUS-SEPARATED-DELETIONS.md#the-cut-capacity-of-a-circular-flow).

## Counting side branches of marked paths

For every connected set $`S`$ in $`H`$ with $`k\ge2`$ marks and every $`1\le\ell\le m`$, one has
```math
             k(m-\ell+1)\le |\partial_H S|+\frac{|S|}{2^\ell-1}.     \tag{2}
```
Any two marks have distance at least $`2m+1`$ in $`H`$. For the ends of one erased edge, a shorter path would close a cycle of length at most $`2m+1`$ in $`G`$. The radius-$`m`$ balls in $`H`$ centered at the marks are thus disjoint. Each is a tree by the girth bound. Its root has two children and every other vertex at depth less than $`m`$ has two children because it is an unmarked cubic vertex.

From each mark take the first $`m`$ edges of a shortest path in $`H[S]`$ to another mark. This initial segment is also a root path in the ambient radius-$`m`$ tree. At every path vertex at depths $`0,\ldots,m-\ell`$, one child continues the path and another starts a side branch. Keep the latter child and its descendants through distance $`\ell`$ from the path vertex. These $`2^\ell-1`$ vertices lie in the ball. The branches for distinct path vertices and distinct marks are disjoint. If a whole branch belongs to $`S`$, charge its $`2^\ell-1`$ vertices to $`S`$. Otherwise follow a path from its attachment vertex, which lies in $`S`$, to a missing vertex. Charge the first edge leaving $`S`$ to the boundary. Distinct branches use distinct charge edges, including their attaching edges. Counting the $`k(m-\ell+1)`$ branches proves (2).

Take $`\ell=m-\lceil p\rceil`$. Then $`m-\ell+1=\lceil p\rceil+1`$, whereas $`|\partial_H S|/k<p`$. This proves (1).

## Simultaneous restrictions on all deletion cores

Write $`h`$ for the edge expansion of $`G`$. For $`1\le\ell\le m`$ put $`b_\ell=2^\ell-1`$. Every connected set with $`k\ge2`$ marks and $`|S|\le |V(G)|/2`$ satisfies
```math
 \frac{|\partial_H S|}{k}\ge c_\ell,\qquad
 c_\ell=\frac{h b_\ell(m-\ell+1)-1}{1+h b_\ell}.                   \tag{3}
```
Indeed $`h|S|\le|\partial_H S|+k`$. Substitute into (2) and solve for $`|\partial_H S|/k`$. If $`c_\ell\ge1`$, this bound and three-edge-connectivity on sets with at most one mark exclude a component or a bridge with a smaller shore in $`H`$. Thus every such deletion core is connected and bridgeless. Suppression preserves the flow number. Applying the violated-cut argument above whenever $`r<5`$ gives
```math
 \phi_c(H)>5-\frac{5}{1+c_\ell}
         =5-\frac{5(1+1/(h b_\ell))}{m-\ell+2}.                     \tag{4}
```
If $`\phi_c(H)\ge5`$ this already holds. Otherwise use a flow attaining the minimum, which exists by closedness of the bounded feasible intervals in each of finitely many orientations. A maximal separated choice of edges has at least $`|V(G)|/(8\cdot4^m)`$ members. Formula (4) applies at once to every nonempty subset of that choice whenever $`c_\ell\ge1`$. Minimum order of a counterexample would give the complementary upper bound five for each suppressed core. [Packing and suppression details](CIRCULAR-FLOW-NUMBERS-AFTER-SIMULTANEOUS-SEPARATED-DELETIONS.md#applying-the-criterion-to-the-original-graph).

For example, fix $`0<\theta\le1`$ and suppose $`h\ge2^{-(1-\theta)m}`$. Take $`\ell=\lceil(1-\theta)m+\log_2(m+1)\rceil+1`$. As $`m`$ tends to infinity one has $`\ell\le m`$, $`hb_\ell\ge m`$, and $`c_\ell\ge1`$. Equation (4) gives $`\phi_c(H)>5-(5+o(1))/(\theta m)`$ on all the cores. This includes sequences with $`mh\to0`$. A finite-core proof still needs to control cores whose flow numbers approach five or to reduce the sparse shores in (1) while preserving a common nonzero boundary flow.

## A finite family of interfaces for bounded deletions

Fix $`r_0<5`$ and a bound $`t`$ on the number of edges deleted. Put $`p_0=r_0/(5-r_0)`$ and $`w=\lceil 2t(p_0+1)\rceil-1`$. The cut from a flow of value $`r\le r_0`$ has at most $`w`$ edges since $`k\le2t`$. When $`m>\lceil p_0\rceil`$ and $`2^{m-\lceil p_0\rceil}-1>w`$, both shores have more than $`w`$ vertices by (1). For a minimum-order bridgeless cubic counterexample this gives a reduction to two flowable fragments.

For arity $`b\le w`$, store for a cubic fragment its full projective nowhere-zero five-flow boundary support, on its ordered outward ports, together with one attainable nowhere-zero six-flow boundary tuple. Allow disconnected fragments and repeated port owners. Consider only fragments with nonempty five-flow support and with the indicated six-flow tuple. There are finitely many such states since each boundary alphabet is finite. For each state that occurs, choose a realizing fragment of smallest vertex count. Denote the maximum of these minima over arities at most $`w`$ by $`M(w)`$, including zero in the maximum. This definition refers only to individually flowable fragments with specified boundaries.

Both shores have states in this family. Restrict a nowhere-zero six-flow on $`G`$ to obtain the six-flow data. To see that a shore has some five-flow boundary, identify all exterior vertices to one vertex and discard the exterior's internal edges. This quotient is bridgeless. Every retained edge belongs to the closed trail obtained from an original cycle containing that edge by identifying exterior visits and removing discarded edges. Expand the new vertex of degree $`b`$ to a cycle of length $`b`$ with one port per vertex. The graph stays bridgeless, since cycles through the old vertex can follow arcs of the new cycle, whose own edges also lie on a cycle. Here $`b\ge3`$ by three-edge-connectivity. This cubic graph has fewer vertices than $`G`$ since the discarded shore has more than $`w\ge b`$ vertices. It has a five-flow by minimality, whose restriction gives the required nonempty support. The argument works on either side.

If a shore exceeded $`M(w)`$, glue the chosen smaller representative with its same state to the unchanged exterior. The recorded six-flow glues to the opposite exterior tuple, so every component is bridgeless. Any five-flow on the replacement graph would use a boundary in the unchanged five-flow support and hence would give a five-flow on $`G`$. A nonflowable component of the smaller cubic graph contradicts minimum order. This gives $`|V(G)|\le 2M(w)`$. One can replace both shores by the chosen representatives and preserve their disjoint five-flow supports and compatible six-flow witnesses. Thus boundedly many deletions and a fixed gap below five, at the stated girth, force an order-minimum counterexample to have a representative in a finite family indexed only by $`t,r_0`$. This argument gives no numerical bound on $`M(w)`$. A uniform gap and deletion bound for arbitrary counterexamples remain open. [Boundary splicing with a six-flow witness](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md#splicing-two-arbitrary-shores-of-different-sizes).
