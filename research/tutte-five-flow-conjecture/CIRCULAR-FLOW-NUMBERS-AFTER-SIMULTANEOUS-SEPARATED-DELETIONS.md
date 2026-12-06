# Circular flow numbers after simultaneous separated edge deletions

Let $`G`$ be a simple cubic three-edge-connected graph with $`n`$ vertices and edge expansion $`h>0`$, meaning that each vertex set of size at most $`n/2`$ has at least $`h`$ times its size in boundary edges. Let $`m\ge1`$ be an integer with $`h(m+1)\ge2`$. Assume the girth is at least $`2m+2`$. Choose edges $`M`$ whose endpoints on distinct chosen edges have distance at least $`2m+1`$ in $`G`$. For every nonempty $`R\subseteq M`$, remove the edges of $`R`$ and suppress their degree-two endpoints to obtain $`Y_R`$.

The graph $`Y_R`$ is connected, bridgeless and cubic. If the original $`G`$ has no nowhere-zero five-flow, then
```math
                   \phi_c(Y_R)>5-\frac{5}{h(m+1)}.                    \tag{1}
```
Here $`\phi_c`$ is the circular flow number. If $`G`$ is a minimum-order counterexample, each $`\phi_c(Y_R)`$ is at most five. A single choice of $`M`$ gives (1) for at least $`2^{|M|}-1`$ deletion sets, with $`|M|\ge n/(8\cdot 4^m)`$. The resulting multigraphs can be isomorphic. This provides a simultaneous restriction on smaller cores in a high-girth expander. Bounding their number up to isomorphism or obtaining an absolute order bound requires more information.

## The cut capacity of a circular flow

An $`r`$-flow in a chosen orientation is a real circulation with every current in $`[1,r-1]`$. For a cut of a graph with such a flow, write $`a`$ for the number of edges pointing out and $`b`$ for the number pointing in. Conservation gives $`a\le(r-1)b`$ and $`b\le(r-1)a`$. Consequently, for $`r<5`$,
```math
 4a-b\ge\frac{5-r}{r}(a+b),\qquad
 4b-a\ge\frac{5-r}{r}(a+b).                                          \tag{2}
```
For example, $`a\ge(a+b)/r`$ and $`4a-b=5a-(a+b)`$. Both left sides are integers, and both are at least one on every nonempty cut.

For prescribed integer net outward demands $`d(v)`$ of total zero there is an integer edge assignment in $`[1,4]`$ in the same orientation exactly when $`d(S)\le4a-b`$ for every vertex subset $`S`$, counting $`a,b`$ at $`S`$. This is the integral transshipment cut condition after first placing one unit on every directed edge. The opposite inequality comes from the complement. Thus a set of exposed marks can accept every balanced vector of demands in $`\{-1,0,1\}`$ if its cut capacities dominate the absolute net demand on every cut. In particular any partial matching of the marks can be wired with unit currents in arbitrarily prescribed directions. The net demands on the old graph cancel those of the new wires.

## Applying the criterion to the original graph

Put $`H=G-R`$ without suppressing anything yet, and call the endpoints of the deleted edges marks. Distinct marks have distance at least $`2m+1`$ in $`H`$, counting infinity between components. For ends of the same removed edge this follows because adding that edge to a path gives a cycle of $`G`$; all other pairs were separated before deletion.

For a connected vertex set $`A`$ of $`H`$ with $`|A|\le n/2`$, let $`k`$ count its marks. If $`k\ge2`$, the radius-$`m`$ balls around those marks in the induced graph on $`A`$ are disjoint. Each contains at least $`m+1`$ vertices along a path to another mark. Deletion loses at most $`k`$ edges of the boundary of $`A`$, so
```math
 |\delta_H(A)|\ge h|A|-k\ge k\big(h(m+1)-1\big).                     \tag{3}
```
If $`k=0`$ or $`1`$, three-edge connectivity of $`G`$ gives $`|\delta_H(A)|\ge3-k`$. These bounds first rule out a component of $`H`$ of size at most $`n/2`$, and then a smaller shore of a bridge of $`H`$. There are ordinary cubic vertices left, since the widely separated deleted edges cannot cover all vertices of this cubic graph. Suppressing degree-two vertices preserves bridgelessness and preserves the circular flow number, by continuing the same current along each suppressed path. It strictly decreases the cubic order.

Suppose $`Y_R`$ has a circular $`r`$-flow with $`r\le5-5/[h(m+1)]`$. Lift it to $`H`$. For any cut work on its vertex side of size at most $`n/2`$ and separate its connected components in $`H`$. For a component with at least two marks, (2) and (3) give both directed demand capacities at least $`k`$, because
```math
               \frac{5-r}{r}\big(h(m+1)-1\big)\ge1.
```
For a component with one mark, the integer capacities in (2) are positive. With no marks its demand is zero. Capacities and net demands add over the components of that side; the two inequalities give the requirement also on the complementary side. Therefore **every** prescribed unit-oriented partial rewiring extends to an integer five-flow. Restoring $`R`$ itself contradicts the assumption on $`G`$. On a finite bridgeless graph the minimum circular flow number is attained: in each orientation the linear circulation constraints on a bounded interval are closed and there are only finitely many orientations. This proves the strict inequality in (1). Minimum order supplies the upper bound five on the smaller bridgeless graphs.

Finally choose $`M`$ maximal for the stated pairwise edge separation. Every edge has an endpoint within distance $`2m`$ of an endpoint of a selected edge. A shortest path from the nearer end of that selected edge starts away from the other end. Cubic degree bounds the union of these two balls by two binary trees of depth $`2m`$, with at most $`2(2^{2m+1}-1)`$ vertices altogether. Counting three incident edges per vertex covers fewer than $`12\cdot4^m`$ edges per selected edge. Since $`|E(G)|=3n/2`$, this gives the stated packing size.

In particular, fix a positive lower bound on expansion and any $`\varepsilon>0`$. Once girth is sufficiently large, every hypothetical counterexample in that class has a matching of positive density (depending only on those two constants) for which **all** nonempty deletion cores have circular flow number exceeding $`5-\varepsilon`$. Take $`m`$ large enough that $`5/[h(m+1)]\le\varepsilon`$ and then apply (1). The argument selects no reference private flow.
