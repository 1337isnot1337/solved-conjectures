# Lifting a Klein four-flow by three common sign bases

In a quintic graph a nowhere-zero Klein four-flow partitions the edges into three odd-degree factors. The vertex signs realizable on each factor are the bases of a matroid. A common basis gives a three-flow on the original edges. Every edge of a simple quintic minimum counterexample supplies a Klein four-flow with two factors sharing one basis, two factors sharing a second basis, and the two bases differing by interchange of the endpoints of that very edge. Failure of either direct repair has a saturated physical bond separating the endpoints.

## Three sign matroids on the physical vertices

Let $`G`$ be a connected loopless quintic multigraph of order $`n`$. In a nowhere-zero $`\mathbb F_2^2`$-flow the three nonzero colors occur with equal parity at each vertex. Their counts sum to five, so they are $`3,1,1`$ in some order. Conversely every such physical edge partition $`F_1,F_2,F_3`$ is a Klein four-flow. Give a bisection $`B\subseteq V(G)`$ the sign vector $`\sigma_B`$ equal to one on $`B`$ and minus one elsewhere. Use outgoing minus incoming integer divergence.

For an individual color $`F`$, let $`\mathcal B(F)`$ be the bisections realizable as the positive sites of an orientation with divergence $`\sigma_B`$. At each degree-three vertex introduce a compulsory slot, and at every vertex introduce one optional slot. A slot can match any incident physical edge of $`F`$. Contract all compulsory slots in this transversal matroid on slots. The result is a rank-$`n/2`$ matroid on the physical vertices whose bases are exactly $`\mathcal B(F)`$. Indeed the number of edge tokens equals the number of compulsory slots plus $`n/2`$. A matching using every token assigns its edge tail and realizes the required outdegrees. In each component, pair up its even number of odd-degree vertices by auxiliary edges, orient the augmented component along an Euler tour and remove those edges. This gives one realization, proving independence of the compulsory slots and the asserted rank. Reversal complements every basis, so the matroid is self-dual on these same vertex labels.

For a fixed coloring a simultaneous orientation exists precisely when

```math
                     \bigcap_{i=1}^3\mathcal B(F_i)\ne\varnothing.       \tag{KB1}
```

The combined divergence is then $`3\sigma_B`$, giving a nowhere-zero ternary flow. Conversely every ternary flow gives at least one coloring and common basis by [the three integral lifts](THREE-INTEGRAL-LIFTS-AND-TRAILS-ON-THE-MAGNITUDE-TWO-EDGES.md#three-disjoint-sets-of-magnitude-two-edges). Explicitly orient its values as units, split off a zero-one subflow with one third of the integer divergence, then split the remaining flow in half by integrality. These are quantifiers over colorings of the original graph.

There is an exact repair test for any *specified* bisection $`B'`$. Given an orientation of $`F_i`$ with basis $`B_i`$, route one unit from every site of $`B_i\setminus B'`$ to the sites of $`B'\setminus B_i`$, using each destination once and directed edge capacities one. This can be done independently on the three factors. Reversing all routed paths changes the divergence to $`\sigma_{B'}`$. Conversely, the edges reversed by an orientation realizing $`B'`$ decompose into just such a linkage and directed cycles. Pairings of the two endpoint sets are free. This gives three ordinary integral flow tests for a proposed common basis.

## The only bonds that can obstruct a third color

All bases common to the first two factors are obtained by taking Eulerian orientations of $`F_1\cup F_2`$ and reversing the second color. This construction equalizes the two divergences, and at every vertex at least one of those colors has degree one. The resulting common value is therefore one or minus one. In the reverse direction, any pair of orientations giving a common basis becomes Eulerian after reversing the second color.

Write $`d_i(S)=|\partial_{F_i}S|`$ and $`\sigma(S)=\sum_{v\in S}\sigma_v`$. For each common basis of the first pair we have $`|\sigma(S)|\le\min(d_1(S),d_2(S))`$. It extends to the third color exactly when $`|\sigma(S)|\le d_3(S)`$ on every **bond of the full graph**. Indeed the prescribed outdegrees $`(d_{F_3}(v)+\sigma_v)/2`$ are integers, sum to the number of tokens and admit an edge-tail assignment precisely by the usual subset inequalities, equivalent to the displayed cut bound. This includes disconnected color factors. A violated upper inequality $`\sigma(S)>d_3(S)`$ is violated on some connected component of $`G[S]`$ by additivity. If its outside has several components, one has the opposite violated inequality. Its complement is connected, since all the other outside components attach to the previously connected shore. Thus a physical bond suffices.

Consequently any specified color which is never uniquely sparsest on a physical bond can be taken as the third color, and every Eulerian orientation of the other two gives an extendible sign bisection. A sufficient physical condition is a family of edge-disjoint paths of the third color joining the endpoints of every edge of one other color. Each cut then has at least as many third-color edges as edges of that other color. Conversely, if the fixed coloring has no common basis, **each** of its three colors must be uniquely sparsest on some physical bond. Color widths and $`\sigma(S)`$ have the same parity, so the strict gap to each other color is at least two.

## A one-exchange construction at every puncture

Fix an edge $`e=uv`$. Assume $`H=G-e`$ is three-edge-connected and admits a nowhere-zero ternary orientation $`D`$. These hypotheses hold at every edge of a simple quintic graph of minimum order among four-edge-connected counterexamples. In that case the contraction flows by minimality, and its split current on $`e`$ must vanish. [Puncture argument](BOUNDARY-TRANSFERS-AT-AN-ARBITRARY-PUNCTURE-OF-A-MINIMUM.md#boundary-transfers-at-an-arbitrary-puncture-of-a-minimum).

**For every such $`D`$ and either ordering $`(u,v)`$** one can construct a Klein coloring and bisections $`B,C`$ satisfying

```math
 \begin{gathered}
 u\in B,\quad v\notin B,\quad C=(B\setminus\{u\})\cup\{v\},\quad e\in F_1,
 \\ B\in\mathcal B(F_1)\cap\mathcal B(F_2),\qquad
 C\in\mathcal B(F_1)\cap\mathcal B(F_3).
 \end{gathered}                                                       \tag{KB2}
```

At the two degree-four sites the integer divergence of $`D`$ is zero. At every other site set $`\sigma_v`$ to one third of the integer divergence. Extend to $`\sigma_u=1,\ \sigma_v=-1`$ and call the positive set $`B`$. Write $`\tau=\sigma_C`$. Start on $`H`$ with one third of a unit along every arc of $`D`$. Its residual capacities for an increase in the forward direction and a decrease in the backward direction are $`2/3`$ and $`1/3`$. Every cut separating $`v`$ from $`u`$ therefore has residual capacity at least one. Send one unit from $`v`$ to $`u`$, obtaining divergence $`\tau`$. The resulting subflow lies in $`[0,1]`$, and transshipment integrality gives an edge subset $`F_3`$ of $`H`$ with that same divergence in the original directions.

Restore $`e`$ directed from $`u`$ to $`v`$. The complement of $`F_3`$ now has integer divergence $`2\sigma`$. Half of it gives a fractional subflow with divergence $`\sigma`$, so it divides into two disjoint edge sets of that divergence by integrality. Name the one containing $`e`$ the first color. The three degrees are odd everywhere and sum to five, giving a Klein coloring of the full graph. Reversing $`e`$ in the first color alone realizes $`C`$ there. This proves (KB2). In particular on a minimum counterexample the least possible exchange distance $`|B'\setminus C'|`$, over all colorings, all $`B'`$ common to the first two factors and all $`C'`$ of the third, is exactly one. Distance zero would give a three-flow by (KB1). The pair realizing distance one can be localized at any chosen physical edge.

There are two edge-disjoint directed paths from $`u`$ to $`v`$ using the second color forward and the third color backward. In these mixed directions their union has divergence $`\sigma-\tau=2(\mathbf1_u-\mathbf1_v)`$ and hence decomposes into two unit paths and cycles. Exchanging the second and third colors on both paths interchanges their two prescribed divergences in the original orientation. This exchange moves the discrepancy between colors while retaining its physical endpoints.

## Exact obstruction to the two direct repairs

For the specific colors and orientations constructed above, $`B`$ repairs exactly when there is a directed path from $`v`$ to $`u`$ in $`F_3`$, and $`C`$ repairs exactly when there is a directed path from $`u`$ to $`v`$ in $`F_2`$. If both fail, there are physical bond shores $`S,T`$ with

```math
 \begin{aligned}
 &u\in S,\quad v\notin S,\quad
   \tau(S)=d_3(S),\quad \sigma(S)=d_3(S)+2\le\min(d_1(S),d_2(S));
 \\ &v\in T,\quad u\notin T,\quad
   \sigma(T)=d_2(T),\quad \tau(T)=d_2(T)+2\le\min(d_1(T),d_3(T)).
 \end{aligned}                                                       \tag{KB3}
```

For example take a violated bond for $`\sigma`$ on $`F_3`$ and orient the shore to have positive excess. Feasibility of $`\tau`$ forces this shore to contain $`u`$ alone of the two endpoints. The two sign sums then differ by exactly two and have the same parity as the bond width in that color, giving the first line. The second follows by interchanging the roles. Thus all third-color crossings at $`S`$ and all second-color crossings at $`T`$ point outward in the inherited puncture directions. Either displayed shore individually certifies failure of the corresponding direct repair. An empty color boundary is allowed.

In particular it suffices for the third color to avoid being uniquely sparsest on the bonds separating the *specific endpoints* of $`e`$, or for the second color to satisfy the analogous condition. The three linkage tests following (KB1) decide every other proposed bisection. A missing endpoint transfer on a minimum graph requires failure for every choice in the construction.

A fixed coloring can fail on a graph which itself flows. Take two disjoint copies of $`K_4`$ as color three and an eight-cycle alternating between them as the other two colors, colored alternately around the cycle. Any common first-pair basis must have constant sign on each copy, with opposite signs between copies. Each copy has third-color boundary zero. The [standalone verifier](verify_common_sign_bases.py) checks this failure and a ternary flow of the same simple four-edge-connected graph.

The verifier also tests both endpoint orders at every puncture orientation of a labelled edge of $`K_6`$, choosing one integral split per order and orientation. In all 144 constructions the two direct repairs fail. Direct enumeration of the three basis families gives two common bases in 72 constructions, four in 60 and none in 12. Thus the two saturated bonds can coexist with a common basis different from both endpoint choices, and a near-common basis can coexist with an empty three-way intersection.
