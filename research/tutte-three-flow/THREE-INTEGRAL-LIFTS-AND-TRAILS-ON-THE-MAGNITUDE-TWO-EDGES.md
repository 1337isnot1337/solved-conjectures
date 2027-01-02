# Three integral lifts and the matching formula on an even spanning subgraph

In a loopless quintic multigraph, each nowhere-zero ternary flow has three integral lifts whose sets of magnitude-two edges partition the physical edges. Each vertex has degree three in exactly one of those sets and degree one in the other two. Thus a complete test for nonvanishing may restrict to magnitude-two sets with at most one third of the vertices trivalent. A physical perfect matching is the special case with no trivalent vertices.

For a candidate magnitude-two set, pairing its incident edges reduces the count to the [Fourier formula for a matching](COUNTING-THREE-FLOWS-BY-ODD-ORIENTATIONS-OF-A-MATCHING-COMPLEMENT.md#an-exact-formula-with-one-term-per-union-of-matched-pairs). The matching now joins endpoints of physical trails. One consequence is a sufficient condition entirely on the spanning subgraph of proposed magnitude-one edges. If its degrees are two and four, every component has even order, and its all-ones edge vector is in the binary span of its triangles and parallel-edge digons, **every** quintic completion admits exponentially many ternary flows. The example below satisfies this condition while every physical perfect matching fails the earlier triangle-span test.

## Three disjoint sets of magnitude-two edges

Let $`G`$ have $`n=2m>0`$ vertices. Orient its edges so that a given ternary flow has value one everywhere. Write $`D`$ for this orientation and use outgoing minus incoming divergence. Then $`\mathop{\mathrm{div}}_D\mathbf{1}=3\sigma`$, where every $`\sigma_v`$ is one or minus one. The fractional edge vector $`\mathbf{1}/3`$ has divergence $`\sigma`$. Integrality of transshipment with capacities zero and one gives an edge set $`F_1`$ with that same divergence. On its complement the half-unit vector again has divergence $`\sigma`$. Apply integrality there to obtain $`F_2`$, leaving $`F_3`$ with divergence $`\sigma`$ as well. Relative to $`D`$, the three integer circulations are

```math
                 f_j=\mathbf{1}-3\mathbf{1}_{F_j},\qquad 1\le j\le3.       \tag{TL1}
```

Each reduces to the prescribed ternary flow. The three local degrees in the partition are positive odd integers adding to five, hence are three, one and one. For any nonnegative weights on vertices, one lift has total trivalent weight at most a third of the total weight. All three lifts are obtainable by integral network flow. This argument applies separately to every ternary flow on the fixed graph.

## An exact count with a prescribed magnitude-two set

Let $`F`$ be a spanning edge set of degrees one and three, let $`p`$ count its trivalent vertices, and put $`H=G-F`$. Thus $`H`$ has degrees four and two respectively. Write $`N_F`$ for the number of ternary flows admitting an integer lift with magnitude two precisely on $`F`$. Given the edge magnitudes, the ternary value fixes the signed integer value on every edge in a reference orientation. In particular counting such integer lifts counts those ternary flows exactly once.

At every trivalent vertex of $`F`$ pair two incident half-edges and leave the third free. Degree-one vertices supply their free half-edge. Each of the $`3^p`$ choices $`\pi`$ partitions $`F`$ into open trails and $`\ell(\pi)`$ closed trails. Every vertex contributes exactly one endpoint, so the open trails induce a perfect matching $`P_\pi`$ on the vertex set. Multiple visits to a vertex along a trail are allowed. No open trail can have both endpoints at the same vertex.

For a matching $`P`$ on the vertices, write $`Z_H(P)`$ for the number of orientations of the unit edges with divergence $`+2`$ or $`-2`$ everywhere and opposite divergences at the ends of every pair in $`P`$. Each such pair uniquely orients its open trail to cancel the unit-edge divergences after doubling the trail current. Each closed trail has two independent directions. Conversely at any trivalent vertex of a lift the doubled-edge orientation has divergence one or minus one in units of two. The single minority incidence can be paired with either majority incidence. The choices are independent. This proves

```math
                  N_F=2^{-p}\sum_{\pi}2^{\ell(\pi)}Z_H(P_\pi).     \tag{TL2}
```

Consequently a ternary flow exists if and only if $`N_F>0`$ for some such $`F`$ with $`p\le\lfloor n/3\rfloor`$. Different sets $`F`$ can represent the same ternary flow, as (TL1) shows.

If a component of $`H`$ has odd order, $`N_F=0`$ because its divergences must sum to zero. Otherwise put $`c=c(H)`$. The allowed divergence condition on $`H`$ is exactly the outdegree parity $`1+d_H(v)/2\bmod2`$. At degree two the allowed outdegrees are zero and two, and at degree four they are one and three. The total prescribed parity agrees with the edge count in each even-order component. There are $`2^{|E(H)|-n+c}`$ parity orientations. Let $`h_v`$ be one for divergence $`+2`$ and zero for divergence $`-2`$. Expanding the opposite-sign indicators on $`P`$ gives

```math
 Z_H(P)=2^{|E(H)|-n+c-m}\sum_W c_H(W),                            \tag{TL3}
```

where $`W`$ ranges over unions of pairs, and $`c_H(W)`$ is the mean of $`(-1)^{\sum_{v\in W}h_v-|W|/2}`$. The empty and full terms equal one.

For completeness, split each component of $`H`$ at $`W`$ into the connected components of its two induced shores. Let $`J`$ be the bipartite graph on these pieces, retaining all crossing edges and all isolated pieces. Write $`k=|V(J)|`$, $`q=|E(J)|`$, let $`A`$ be the binary biadjacency matrix, and let $`a,b`$ be the component order parities on the two sides. Then $`c_H(W)=0`$ unless $`Ay=a`$ and $`A^Tx=b`$ are solvable. For any such $`y`$,

```math
                 c_H(W)=2^{k-c-\mathrm{rk}_2(A)-q/2}(-1)^{b^Ty}. \tag{TL4}
```

Indeed record a crossing edge by one when it points out of $`W`$. At a piece $`C`$ its recorded incidence parity is $`|C|+d_J(C)/2`$, since the sum of half the physical degrees there is $`|E(H[C])|+d_J(C)/2`$. The crossing degree is even, so the convention also works on the other shore. Every boundary word of this parity has the same number of extensions, by the binary incidence equations inside each piece. The incidence rank of $`J`$ is $`k-c`$. If the boundary word has weight $`u`$, summing divergences on $`W`$ gives $`\sum_W h_v-|W|/2=(u-q/2)/2`$. The binary Fourier indicator for the piece equations now gives $`2^{-q/2-c}\sum_{x,y}(-1)^{a^Tx+b^Ty+x^TAy}`$, as in the [boundary calculation for four-regular interiors](COUNTING-THREE-FLOWS-BY-ODD-ORIENTATIONS-OF-A-MATCHING-COMPLEMENT.md#an-exact-formula-with-one-term-per-union-of-matched-pairs). Summing over $`x`$ and then over a solution coset gives (TL4).

## A positive state sum over all local pairings

There is also a count of all ternary flows without first choosing their magnitudes. At each vertex choose one unordered pair of its five half-edges to continue through the vertex. Leave the other three half-edges as endpoints. A choice $`\tau`$ partitions the physical edges into closed trails and open trails between endpoints. Keep one abstract edge for each open trail on its original endpoint vertices, including a loop if both endpoints are at one vertex. This gives a cubic multigraph $`K_\tau`$ on $`V(G)`$. Let $`\ell(\tau)`$ count the separate closed trails and let $`c(K_\tau)`$ count connected components. For labelled physical edges and a fixed reference orientation, the full number of nowhere-zero ternary flows is

```math
    \mathop{\mathrm{NZ}}_3(G)
      =4^{-n}\sum_{\tau:\,K_\tau\ \mathrm{bipartite}}
                          2^{c(K_\tau)+\ell(\tau)}.                 \tag{TL5}
```

For each ternary flow, orient all currents as one. The four-to-one split at each vertex gives exactly four choices of a continued pair with opposite directions, independently. For a fixed choice of pairs the three free incidences must all point the same way at each vertex, because their sum vanishes modulo three. Each open trail connects opposite choices of direction at its ends. Thus there are exactly two choices per bipartite component and none for a component with an odd cycle, including a loop. Every closed trail has two directions. Counting the same pairs of a flow and a local choice in these two ways proves (TL5).

In a connected graph **every ternary flow occurs in a term with no closed trails and with connected $`K_\tau`$**. Start with any pairing compatible with that flow. At a vertex on a separate closed trail, switch the continued majority incidence with one of the three free majority incidences. The latter belongs to an open trail ending at that vertex. Following the two directed trails shows that the switch inserts the closed trail into the open trail and preserves the two open endpoints. Repeat until every edge is in an open trail.

If $`K_\tau`$ is disconnected, some open trail of one component passes through a physical vertex of a different component. Otherwise every trail lies wholly on the physical vertices of its own component, disconnecting $`G`$. At that vertex perform the same switch with a free-end trail. The two old trails have endpoints in different components. The switch exchanges their continuations, producing two open trails that each join the two components. At a source it exchanges outgoing continuations, and at a sink incoming ones. All physical directions are preserved. Neither old abstract edge is a bridge: on either shore of a bridge in a cubic bipartite graph the degree sum on one color minus the other would be both a multiple of three and of absolute value one. Consequently the switch merges the two components without separating either. Iteration proves the claim.

Equivalently, a connected quintic graph has a ternary flow exactly when it routes a **connected cubic bipartite multigraph on its entire vertex set** by edge-disjoint trails that use every physical edge. There are three endpoints and one internal passage at each physical vertex. The routed trails may pass through other endpoint vertices. Erasing closed subwalks also gives an ordinary weak immersion, while the full-edge characterization keeps the original trails. Formula (TL5) counts all compatible states before the switches. It provides a positive term for every flow, but gives no unconditional existence of such a state in a four-edge-connected graph.

The [standalone state-sum verifier](verify_quintic_trail_state_sum.py) compares (TL5) with direct ternary enumeration on all 20,100 local pairing states of three small multigraphs. It checks that each of their flows and each of the 80 flows on the complete graph of order six has a connected full-edge routing.

## Positivity for every completion of a triangle-generated subgraph

Suppose the all-ones edge vector of $`H`$ is a binary sum of triangles and digons in $`H`$. In the matrix $`A`$, each crossing triangle contributes two edges between the same two pieces. The same holds for a crossing digon. Thus $`A=0`$ for every $`W`$, and (TL4) is always nonnegative. The two constant terms in (TL3), the $`3^p`$ choices in (TL2), and $`|E(H)|=2n-p`$ yield

```math
               N_F\ \ge\ 2^{m+c+1}(3/4)^p
                    \ \ge\ 4(9/8)^m.                               \tag{TL6}
```

The last inequality uses $`p\le2m`$ and $`c\ge1`$. The number counts distinct physical ternary flows and distinguishes simultaneous reversal.

For an edge decomposition of $`H`$ into triangles, there is also a direct linear-time construction given the triangles. Choose any transition system on $`F`$. In each component of $`H`$ form a graph with one vertex per triangle and an edge between the two incident triangles for every degree-four physical vertex. A degree-two physical vertex belongs to only one triangle. This graph is connected. If it has $`t`$ triangles and $`s`$ shared vertices, the component has $`3t-s`$ physical vertices. Even component order gives $`t\equiv s\bmod2`$, so orient the graph of triangles with odd indegrees by correcting parities along a spanning tree. Designate each shared physical vertex at its head triangle. Each triangle has one or three designated vertices. In each triangle with one, pair the other two. This is a second matching on all physical vertices, since a shared vertex is undesignated exactly once and a degree-two vertex is always undesignated.

Assign opposite signs alternately along the even cycles of this matching and $`P_\pi`$. A triangle with three designated vertices is oriented cyclically. In a triangle with one designated vertex, orient it transitively with that vertex in the middle and the other two vertices as source and sink according to their signs. Each physical vertex contributes divergence zero at a designated occurrence and its prescribed divergence of magnitude two at its unique undesignated occurrence. Orient the trails of $`F`$ to cancel these divergences as above.

For a simple family separating the two triangle criteria, take an odd integer $`t\ge13`$ and use indices modulo $`t`$. Let $`H`$ consist of the triangles $`a_i b_i a_{i+1}`$. Add the edges $`a_i b_{i+4}`$ and $`b_i b_{i+2}`$. The graph is simple and quintic. Each nontrivial cut of $`H`$ crosses at least one triangle and pays two edges per crossed triangle. If it crosses only one, all the other triangles form a connected chain, so the cut isolates the one remaining private vertex $`b_i`$. Its degree in the completed graph is five. Hence the host is four-edge-connected. The proposed $`H`$ is connected and even-order, with $`m=p=t`$, giving at least $`4(3/2)^t`$ flows by (TL6).

The only triangle at $`b_i`$ is $`a_i b_i a_{i+1}`$. Its three neighbors of type $`a`$ have offsets $`0,1,-4`$, among which only the first two are consecutive. No pair of these offsets differs by two modulo $`t`$, so no two adjacent vertices of type $`b`$ have a common neighbor of type $`a`$. The vertices of type $`b`$ themselves induce a cycle of length $`t`$. Consequently, after deleting *any* physical perfect matching, $`b_i`$ still has four incident edges but at most two belong to a triangle and none to a digon. The edge vector of that complement cannot be generated by its triangles and digons. The sufficient condition (TL6) does not establish that every four-edge-connected quintic graph has a suitable spanning subgraph.
