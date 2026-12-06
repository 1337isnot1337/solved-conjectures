# Unbounded one-edge interaction components with independently adjustable flows

For each power of two $`q\ge16`$ there is a finite simple cubic graph with girth at least twelve and cyclic edge connectivity at least twelve, and a maximum cut with

```math
 k=P_1=2(q^2+q+1),\qquad P_m=0\ (m\ge2),\qquad t=0.
```

Here $`F`$ consists of the $`k`$ uncut edges, $`H=G-F`$, and $`P_m`$ counts the $`m`$-edge paths in the matching-interaction graph of [MX1–MX8](MAXIMUM-CUT-CROSS-CORE-AND-MATCHING-INTERACTIONS.md). The cut attains the [MT tie refinements](MAXIMUM-CUT-TIE-SWITCH-CHARGE.md) because there are no long edges or interaction cycles. The cross graph suppresses to a simple three-edge-connected cubic graph of girth at least six.

For **every** subset $`A\subseteq F`$, the same graph has a mod-five circulation whose exact zero set is $`A`$. In particular, these examples have private witnesses for every marked edge and a full nowhere-zero flow. Thus girth, cyclic connectivity, the refined maximum-cut condition and the existence of the individual private witnesses together allow unboundedly many one-edge components. The additional assertion that every flow has some zero is essential to any bound obtained from these hypotheses. The following construction proves the statements directly.

## The graph and a certified maximum cut

Let $`D`$ be the point-line incidence graph of the projective plane over $`\mathbb F_q`$. Its points and lines are the one- and two-dimensional subspaces of $`\mathbb F_q^3`$. There are $`q^2+q+1`$ of each, every point or line has $`L=q+1`$ incidences, and two distinct points determine one line. The graph is simple and bipartite. Its girth is at least six by uniqueness of the joining line. Number the edges at each vertex by a common decomposition into perfect matchings $`0,\ldots,L-1`$. This exists by repeated applications of Hall's theorem to a regular bipartite graph.

Replace each vertex of $`D`$ by a cycle of odd length $`L`$, with positions numbered $`0,\ldots,L-1`$ in cyclic order. At a point, attach external matching edge $`i`$ at position $`i`$. At a line, attach edge $`\pi(i)`$ at position $`i`$, where $`\pi`$ interchanges $`0`$ with $`4`$ and $`L-1`$ with $`8`$ and fixes every other index. The result $`G`$ is connected, simple and cubic.

On each point cycle give even and odd positions opposite signs. Reverse those signs on each line cycle. The permutation $`\pi`$ preserves parity, so all external edges cross. On each cycle the only uncut edge joins $`L-1`$ to $`0`$. Every cut leaves at least one edge uncut on each of the vertex-disjoint odd cycles, proving maximality of this cut. The two marked external labels on the point side are $`0,L-1`$ and on the line side they are $`4,8`$. These sets are disjoint. Within a cycle the only edge with two marked ends is its uncut edge. Thus the cross graph has no edge between marked vertices. Each marked vertex lies alone inside its own length-two path of $`H`$ between unmarked vertices. Pairing these paths along the edges of $`F`$ gives precisely $`k`$ one-edge components and isolated vertices in the interaction graph. In particular $`t=0`$ is the global minimum.

## Girth and cuts

A cycle using external edges projects to a nonempty closed trail of distinct edges of $`D`$. It therefore uses at least six external edges. Consecutive external edges on the original cycle are separated by at least one cycle edge because each position has just one external edge. Such a cycle has length at least twelve. The cycles wholly within individual polygons have length $`L\ge17`$.

Deleting any combination of up to sixteen vertices and edges from $`D`$ leaves the surviving vertices connected. In fact two surviving points have $`q+1`$ internally vertex-disjoint, edge-disjoint paths. One uses their common line. Pair the $`q`$ other lines through the first point bijectively with the $`q`$ other lines through the second. Each pair meets at a different point and yields a length-four path. At most sixteen of the paths can be broken. Every surviving line has a surviving incidence with a surviving point.

Consider a cut in $`G`$ of size at most eleven. At most five polygons are split, since each split polygon costs at least two internal edges. Delete their vertices from $`D`$, together with the at most eleven crossing external edges. The remaining incidence graph is connected by the preceding paragraph. All unsplit polygons therefore lie on the same side. The other side lies in proper subsets of at most five polygons. These subsets individually induce forests. A cycle using their external edges would project to a nonempty closed trail in the subgraph of $`D`$ on at most five vertices. That subgraph is a forest because $`D`$ has girth at least six. This proves the cyclic connectivity bound.

In $`H`$ each polygon becomes a spanning path. A cut of size at most two can split at most two such paths, and the preceding deletion argument again gives a forest on one side. For a nonempty forest side with $`c`$ components and $`z`$ vertices of degree three in $`H`$, its boundary size is $`z+2c`$, by summing degrees. Consequently a cut of size at most two cannot have unmarked vertices on both sides. Suppressing the degree-two vertices thus gives a three-edge-connected cubic graph. Each resulting edge represents at most two original edges, so any loop, parallel-edge pair or cycle of length below six would contradict the girth bound.

## Independent circulation shifts

Use $`\mathbb F_5`$. On the directed edge from position $`i`$ to $`i+1`$ of a point cycle, start with a value $`z_i`$. Choose the cyclic sequence to satisfy

```math
 z_{L-1}=0,\qquad
 (z_0,z_3,z_4,z_7,z_8,z_{L-2})=(1,1,2,1,2,4).
```

Fill the remaining positions with values from $`\{1,2,4\}`$ so consecutive values differ. This is possible on every interval between prescribed positions. The adjacent prescribed pairs already differ, and on three symbols a walk of every length at least two joins any prescribed pair (the length-two case is immediate and extends inductively). The value zero occurs precisely on the marked edge.

Write $`b_i=z_i-z_{i-1}`$ cyclically. All $`b_i`$ are nonzero, and

```math
 b_0=b_4=b_8=b_{L-1}=1,\qquad b_{\pi(i)}=b_i.
```

Orient all external edges from lines to points, giving edge label $`i`$ the value $`b_i`$. Use $`z_i`$ on each forward-oriented point cycle and $`-z_i`$ on each forward-oriented line cycle. Conservation at a point position reads $`z_i-z_{i-1}=b_i`$ and at a line position it reads $`-z_i+z_{i-1}=-b_{\pi(i)}`$.

On any selected polygon one may replace its entire cyclic sequence $`z_i`$ by $`z_i+2`$, with the same overall minus sign at a line. Its successive differences stay fixed. The translated sequence has no zero, since the original sequence omits $`3`$. Leave the original sequence precisely on the polygons whose marked edges are in $`A`$, and translate on every other polygon. This gives the asserted exact zero set and leaves every external value fixed.

The geometry also admits an explicit proper three-edge-colouring. On each polygon colour the edge between positions six and seven blue, then alternate red and green along the remaining even-length path. Each external edge takes the locally missing colour. Only positions six and seven have a missing colour other than blue, and the port permutation fixes both positions. Consequently the colour agrees at both ends of every external edge. A short-component bound using the additional hypotheses of snark criticality or positive oddness falls outside this example.

More generally, suppose a circulation vanishes exactly on a prescribed set $`F`$, and there are edge-disjoint cycles, each containing a single distinct edge of $`F`$, covering $`F`$. Read the flow values with signs along each cycle. If the nonzero values on each cycle omit some nonzero field element, adding a suitable nonzero constant around that cycle repairs its zero and preserves all the other nonzero values. Edge disjointness permits all repairs simultaneously. The construction above realizes this certificate with one constant shift shared by every point cycle and its negative on every line cycle. Proving such a certificate on arbitrary critical cross graphs, or excluding their full private cover by another argument, remains open.

As a finite check, constructing the graph over $`\mathbb F_{16}`$ gives 546 marked edges, 9,282 vertices and 13,923 edges. Direct modular conservation and exact-zero-set checks at every vertex and edge passed for six choices of $`A`$ of sizes 0, 546, 1, 1, 273 and 290. The two singleton tests used a point and a line. The circulation argument proves the claim for all subsets and all the specified field orders.

Run the [finite verifier](verify_isolated_matching_interactions.py) with Python 3 to reproduce these six checks. It builds the projective incidences and their matching decomposition using the standard library.
