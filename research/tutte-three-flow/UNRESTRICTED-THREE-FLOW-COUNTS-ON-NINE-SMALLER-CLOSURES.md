# Testing a physical bicycle with ordinary three-flow counts

Write $`F(G)`$ for the number of nowhere-zero flows over $`\mathbb F_3`$, counting reversal separately. Let $`G`$ be a finite quintic multigraph on $`n`$ vertices. Each flow has a unique minority incidence at each vertex. The following test for $`F(G)>0`$ uses the unrestricted counts of smaller quintic graphs. It requires no perfect matching, Euler tour, or choice of signs on the smaller graphs. The [four-edge rewiring test](CYCLE-REVERSALS-AND-FOUR-EDGE-CONNECTED-REWIRINGS.md#removing-adjacent-quintic-vertices) instead prescribes a nonzero sum on four new wires.

## Nine closures at one physical edge

Fix a nonloop edge $`e=uv`$, remove its two vertices, and keep the four remaining labeled sockets at each end. Other edges between removed incidences are retained as bare wires. Reconnecting the eight sockets in pairs gives a quintic graph on the other $`n-2`$ vertices. Suppress the wires in series. Each detached wire circle contributes a factor of two to the count, including when no physical vertices remain.

At each bank split its four sockets into two pairs in any way. Let $`C_0`$ join each pair internally. For one pair $`I`$ at $`u`$ and one pair $`J`$ at $`v`$, keep the two complementary pairs internally joined. Join $`I`$ to $`J`$ by either of the two bijections, giving $`C^+_{IJ},C^-_{IJ}`$. Let $`D_{IJ}`$ count original flows in which the minorities at $`u,v`$ belong to the two complementary pairs, respectively. Then
```math
 F(C^+_{IJ})+F(C^-_{IJ})-F(C_0)=2D_{IJ}.                    \tag{BC1}
```
All counts on the left include their circle factors. To prove the identity leave $`I,J`$ open after joining their complementary pairs. In any flow on that exterior the four unjoined signs consist of two of each kind, by ternary balance. If $`I`$ has opposite signs, so does $`J`$. The internal closure and exactly one of the two cross closures extend the assignment. If $`I`$ has equal signs, $`J`$ has the opposite equal signs. Both cross closures extend and the internal closure fails. In this second case open the two retained pairs as well. Each bank now has three signs of one kind and one of the other. Its majority is opposite to the other bank's majority. The unique nonzero current on $`e`$ completes the flow and agrees with the majority at each end. This construction is reversible and preserves the full assignment of currents on all wires.

Write $`T_1(e)`$ for the number of original flows in which $`e`$ is a majority incidence at both ends. The four $`D_{IJ}`$ partition these flows, since each minority identifies a unique complementary pair. The nine smaller counts therefore give $`T_1(e)`$ exactly, for **every** choice of the two partitions. In a graph with no flow each of the four smaller two-way sums equals the same ordinary count $`F(C_0)`$. Its flows then partition into the two cross closures by the directions on their retained physical edges.

## A logarithmic set of test edges suffices

For a loopless edge set $`B`$ let $`r(B)`$ be the maximum number of its edges in a pseudoforest, a graph with at most one cycle per component. In any full flow each edge that fails to be a majority at both ends can be assigned to one of its minority incidences. No two such edges use the same vertex. Every subgraph of these edges therefore has at most as many edges as vertices, which is equivalent to being a pseudoforest. It follows that
```math
 (|B|-r(B)) F(G)\ \le\ \sum_{e\in B}T_1(e)\ \le\ |B| F(G).       \tag{BC2}
```
In particular choose any connected loopless physical subgraph with more edges than vertices. Some (BC1) on its edges is strict if and only if $`G`$ has a three-flow. One can fix all socket partitions in advance. Thus at most $`9|B|`$ unrestricted smaller counts decide existence. A positive slack also recovers a physical flow: in a strict triple the union of cross-closure flows contains an assignment with equal signs on the two $`I`$ sockets, and the proof of (BC1) restores it.

In a connected simple quintic graph put $`r=\lceil\log_4 n\rceil+2`$. A breadth-first tree in a radius-$`r`$ ball has at least two additional edges within the ball. Otherwise at most two child slots of vertices at depths below $`r`$ are lost to nontree incidences. Starting with five root slots and four child slots per subsequent vertex leaves at least $`(5-2)4^{r-1}>n`$ vertices at depth $`r`$, a contradiction. The paths from the root to the ends of two additional edges, together with those edges, give a connected $`B`$ with two independent cycles on at most $`4r+2`$ edges. The argument also works when the ball already covers the graph.

These tests compare **counts**. To prove the conjecture by this test, one must prove that on a bicycle of a hypothetical minimum quintic obstruction at least one of the four comparisons per edge is strict. Even if induction gives positive counts on all the smaller closures, their values could still satisfy every equality in (BC1). The closures are four-edge-connected whenever $`G-\{u,v\}`$ is four-edge-connected, since they only add edges there. For example this holds at every edge of a simple triangle-free four-edge-connected quintic graph whose cyclic cuts all have width at least eight. If the deletion is disconnected, take a component owning at most four sockets. Otherwise take either bank of an ordinary bond of width at most three that owns at most four sockets. The selected component or bank then has physical boundary at most seven, and at least two vertices: a singleton owns at most one socket by simplicity and triangle-freeness. Its complement also has at least two vertices. A forest shore with $`a\ge2`$ vertices in a quintic graph has width at least $`3a+2\ge8`$. Both banks therefore contain cycles, a contradiction.

## An exact recurrence for all flows

For each nonloop $`e`$ let $`A_j(e)`$ be the sum of the counts over all eight-socket pairings having $`j`$ cross wires. The numbers of labeled pairings for $`j=0,2,4`$ are $`9,72,24`$. An exterior assignment that extends a pairing has four signs of each kind. Group these assignments by the number $`i`$ of positive signs on the first bank, identifying the cases $`i`$ and $`4-i`$ and keeping both literal signs. The three counts are $`T_0(e)`$, $`T_1(e)`$ and $`T_2(e)`$. The first is precisely the number of original flows with a minority at **both** ends of $`e`$. The second has the meaning above. The third closes the exterior with both banks balanced while forcing zero on $`e`$. Traces with total sign sum $`\pm6`$ extend no pairing.

For any assignment of four signs of each kind there are $`4!`$ compatible pairings. All-internal pairings work only at $`i=2`$, in four ways. All-cross pairings work in $`i!(4-i)!`$ ways. Subtracting these from 24 gives the middle row:
```math
 \begin{pmatrix}A_0\\A_2\\A_4\end{pmatrix}
 =\begin{pmatrix}0&0&4\\0&18&16\\24&6&4\end{pmatrix}
   \begin{pmatrix}T_0\\T_1\\T_2\end{pmatrix}.
```
In any flow there are $`4n`$ majority incidences and $`n`$ minority incidences. Their difference counts each double majority twice and each double minority with weight minus two. An ordinary loop uses one of each and contributes zero. Hence $`\sum_{e}(T_1(e)-T_0(e))=3nF(G)/2`$, summing only over nonloops. Inverting the displayed rows gives
```math
 108n F(G)=\sum_{e\text{ nonloop}}\big(5A_2(e)-17A_0(e)-3A_4(e)\big). \tag{BC3}
```
This reconstructs the unrestricted ternary flow count using only smaller graphs in the same quintic degree class. Detached circles have the two choices above, and the empty graph has count one. The calculation also shows why a fixed edge alone can be inconclusive in (BC1): a flow whose two endpoint majorities agree is invisible to every complete pairing there. Equation (BC2) removes that ambiguity without a global matching.

There is also a gap in each individual comparison. For a simple graph with $`n\ge6`$, a positive left side in (BC1) is at least $`4\cdot2^{\max(0,n/2-3)}`$. Indeed fix the directions of the nine edges at $`u,v`$ in one contributing flow. The remaining $`m'=5n/2-9`$ edge signs are variables in $`\{-1,1\}`$. For the $`c`$ components of the remaining graph, use just $`n-2-c`$ independent vertex equations: each omitted divergence follows by summation because the pinned directions were realized. The product of the indicators $`1-L^2`$ of these ternary affine equations has degree at most $`2(n-2-c)`$ and is nonzero on the sign cube. A nonzero multilinear polynomial of degree $`d`$ on the binary cube is nonzero at at least $`2^{m'-d}`$ points: choose a maximum-degree monomial and fix the other variables arbitrarily, retaining its coefficient. Reducing with $`x^2=1`$ can only lower the degree. Since $`c\ge1`$, at least $`2^{\max(0,n/2-3)}`$ flows have those nine literal signs. Their global reversals have different pinned signs; (BC1) contributes another factor of two.

The [finite verifier](verify_unrestricted_quintic_closures.py) compares (BC1) with the physical minority labels of the original flows. It computes child counts independently by deletion and contraction, and checks (BC2) and (BC3) with parallel edges, loops and detached circles.
