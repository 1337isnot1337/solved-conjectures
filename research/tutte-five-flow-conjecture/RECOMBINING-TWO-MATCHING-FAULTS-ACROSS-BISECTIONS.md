# Recombining two five-flow faults across bisections

In a finite connected simple cubic graph, prescribe the vertex signs of five-flow rows. Put a **high** fault on an edge with outward sockets $`(3,3)`$ and a **low** fault on an edge with sockets $`(2,2)`$. Ordinary edges have opposite sockets modulo five. If the prescribed signs do not give an ordinary five-flow, the matrix counting all actual assignments with one high and one low fault has **rank at most one**. A single physical bond separates every attainable high edge from every attainable low edge, and one can freely recombine the assignments on its two shores. In particular, a nonzero two-by-two minor certifies an ordinary five-flow with those vertex signs.

The cuts also restrict changes between different bisections. Every adjacency between a possible high owner and a possible low owner gives a switch of two adjacent vertex signs. Every pair of violating shores before and after this switch has only that physical edge between its opposite exclusive parts. More generally, for any two prescribed families of attainable fault pairs there are nearest supporting bisections whose oppositely saturated edges form a linear forest.

## The complete matrix in one bisection

Use representatives $`x_{v,e}\in\{1,2,3,4\}`$ for the outward sockets, so the vertex sums are $`5b_v`$ with $`b_v\in\{1,2\}`$. For ordinary rows or for one high and one low fault, the sum over all vertices is $`5|E|`$. Thus $`\sigma_v=2b_v-3`$ gives a bisection. For a fixed such $`b`$ let $`N_b(e,f)`$ count the assignments high at $`e`$, low at $`f`$, ordinary elsewhere. A high and a low fault cannot share a vertex since their values sum to five.

For $`S\subseteq V`$ write $`c(S)=|\delta S|`$ and set
```math
 d_b(S)=5b(S)-5|E(S)|-4c(S)
       =\frac{5\sigma(S)-3c(S)}2.                                     \tag{BR1}
```
The signs give an ordinary five-flow exactly when all these integers are nonpositive. Indeed internal ordinary edges contribute five to the socket sum, and every boundary edge contributes at most four. Conversely orient the edges arbitrarily and on an edge use sockets $`x`$ at its tail and $`5-x`$ at its head. The upper cut inequalities in (BR1), with their complements, are exactly the transshipment conditions for all vertex sums with $`1\le x\le4`$. Integral capacities and demands give an integral solution. This is the cubic form of [Jaeger's balanced valuation criterion](https://doi.org/10.1090/S0002-9939-1976-0427156-5).

If $`N_b(e,f)>0`$, a high internal edge adds one to the internal sum and a low internal edge subtracts one. Hence $`d_b(S)\le1`$ everywhere. Equality forces $`e`$ internal, $`f`$ exterior and every crossing edge to have outward socket four. Indeed an interior low edge would subtract one, and a crossing low edge would contribute two instead of four. All crossing edges are therefore ordinary with sockets $`(4,1)`$. **Every** shore with positive excess has this property for **every** witness in the bisection. If there is such a shore, there is one which is a bond shore: take a positive component by additivity, then use $`d_b(S)=d_{3-b}(V-S)`$ and take a positive complementary component in the opposite bisection. Its complement is connected since the other components attach to the original connected shore.

Fix one such bond shore $`S`$. With its crossing sockets prescribed, let $`p_e`$ count actual rows on $`S`$ with only a high fault at $`e`$, and $`q_f`$ those outside with only a low fault at $`f`$. Extend each vector by zero off its internal edges. Cutting and gluing are inverse bijections, so
```math
                         N_b(e,f)=p_e q_f.                              \tag{BR2}
```
The same identity holds as a polynomial if each vertex row carries its own indeterminate and assignments carry the products of their row weights. In particular, in a graph without an ordinary five-flow, the number of pairs of witnesses with the **same** vertex bisection is unchanged upon exchanging their low labels:
```math
 \sum_b N_b(e,f)N_b(g,h)=\sum_b N_b(e,h)N_b(g,f).
```
This tests a whole family even when the common bisection varies between pairs. Within a bisection of maximum excess one, after finding the bond the attainable labels can be determined with one ordinary network feasibility test per candidate edge, fixing its two faulty sockets and all boundary sockets on that shore. A nonempty rectangle follows when both shores have an attainable label.

## Switching the sector at a physical edge

Let $`H_b,L_b`$ be the sets of **vertices** incident with some attainable high or low edge, respectively. For the remainder consider only bisections with a nonzero pair matrix and without an ordinary flow. Every violating shore contains $`H_b`$ and excludes $`L_b`$. The physical edges between these vertex sets form a matching. For example, if a high owner met two low owners, take a row with a high fault there. Its crossing sockets to both low owners would be four, in addition to its high socket three, exceeding the largest allowed sum ten. At a low owner two crossing sockets of one in addition to the low socket two would yield four, below five.

For any such adjacency $`vu`$, $`v\in H_b`$, $`u\in L_b`$, choose a high edge at $`v`$ and a low one at $`u`$. Formula (BR2) realizes them together. The outward socket on $`vu`$ is four at $`v`$ and one at $`u`$. Hence the other two sockets are both three at $`v`$ and both two at $`u`$. Negate all sockets at just these two vertices. Their common edge remains ordinary, the two previous faults become ordinary, and the two other spokes become a high fault at $`u`$ and a low fault at $`v`$. The resulting bisection $`b'=b-\mathbf1_v+\mathbf1_u`$ interchanges the adjacent signs. Reversing the switch recovers the original assignment whenever the new high owner sends four on the central edge. Thus the original count equals the number of target assignments with that socket four. If the new bisection also lacks an ordinary flow, every target assignment has that value and the two complete counts agree. A strictly larger target count certifies an ordinary five-flow in the new bisection.

There is an exact count of the gain which applies even if the original bisection already gives an ordinary flow. Keep $`b_v=2,b_u=1`$ and write $`e',f'`$ for the two other spokes at $`v,u`$. In a row counted by $`N_b(e,f)`$ the socket at $`v`$ on $`h=vu`$ is either three or four. The four-valued assignments give the bijection above. In a three-valued assignment decrease $`x_{v,e}`$ from three to two, increase $`x_{v,h}`$ from three to four, decrease $`x_{u,h}`$ from two to one, and increase $`x_{u,f}`$ from two to three. All three physical edges are now ordinary. This bijects onto the ordinary assignments counted by $`O_b(e,f;v,u)`$, with sockets $`(2,4,4)`$ at $`v`$ (two on $`e`$) and $`(3,1,1)`$ at $`u`$ (three on $`f`$). Subtracting the corresponding count after the switch gives
```math
 N_b(e,f)-N_{b'}(f',e')
       =O_b(e,f;v,u)-O_{b'}(f',e';u,v).                               \tag{BR3}
```
A positive difference on either side of the bisection switch therefore certifies at least that many actual ordinary flows in the sector with the larger fault count. The recovery changes sockets only at the two ends of the central edge.

More generally take two such bisections $`b,b'`$ and suppose both $`H_b\cap L_{b'}`$ and $`L_b\cap H_{b'}`$ are nonempty. For **any** violating shores $`S,R`$ of $`b,b'`$ respectively, put $`I=S\cap R`$, $`U=S\cup R`$, $`P=S\setminus R`$ and $`Q=R\setminus S`$. The two owner intersections lie in $`P,Q`$, respectively. In each bisection $`I`$ omits a high owner and $`U`$ includes a low owner, so both have excess at most zero. If $`t`$ is half the Hamming distance of the signs, then
```math
 3|E(P,Q)|+2\le5\min\{(b'-b)(R),(b-b')(S)\}\le5t.                  \tag{BR4}
```
Indeed the cut identity gives $`d_b(I)+d_b(U)=d_b(S)+d_b(R)+3|E(P,Q)|`$, where $`d_b(S)=1`$ and $`d_b(R)=1-5(b'-b)(R)`$. Interchanging the bisections gives the other bound. At the adjacent switch above, $`t=1`$ and the edge $`vu`$ joins the exclusive corners. Thus it is their only joining edge and $`I,U`$ both have zero excess in both bisections. This holds for every pair of violating shores, whether or not each is itself a bond.

## Nearest bisections for entire families

The union of all violating boundaries at $`b`$ is oriented from the high-sign side to the low-sign side: an outward four requires vertex sum ten, and its opposite one requires sum five. Every edge in that union has the same prescribed sockets in every witness at $`b`$. The union has maximum degree two because three equal boundary sockets cannot conserve modulo five.

On any cycle in that union, add two or subtract two modulo five along a cyclic traversal. At its high vertices the row $`(4,4,2)`$ becomes $`(1,2,2)`$ in some order; at its low vertices $`(1,1,3)`$ becomes $`(4,3,3)`$. Both choices flip all signs on the cycle. Its edges remain ordinary, all other sockets are preserved, and the complete list of high and low labels of the witness stays fixed. For $`c`$ disjoint cycles the $`2^c`$ switched assignments over each original witness are distinct, including across different originals: the starting sockets on the cycles were fixed, and all off-cycle data are recoverable. Thus every positive entry of the original matrix survives in the common new sector with at least $`2^c`$ times its original multiplicity. This is the counting version for whole fault families of the [deficient-cycle erasure](ERASING-CYCLES-FROM-ALL-DEFICIENT-FIVE-FLOW-CUTS.md).

Suppose $`G`$ has no ordinary five-flow. Take any two nonempty prescribed collections of ordered fault pairs, each collection attainable in one bisection. Choose supporting bisections of minimum Hamming distance from one another. The physical edges lying in both unions of violating boundaries with *opposite* orientations form a linear forest. Otherwise an entire cycle consists of sites at which the bisections disagree. Flipping it in the first sector retains every prescribed pair and decreases the distance. The same argument allows arbitrary prescribed lower bounds on the individual assignment counts. In particular the exclusive-corner edges in (BR4) form a linear forest for nearest sectors.

In a hypothetical minimum counterexample each perfect matching affords physically normalized pairs at the two matching neighbors of every edge outside it, in either order. Thus the counts and the switches apply in the original graph to every such choice. Finding colliding high and low owners in one bisection, or failure of (BR2) there, would give an ordinary flow. Whether a minimum counterexample can satisfy all these restrictions remains open. [Two matching faults in a minimum counterexample](UNTWISTING-A-MATCHING-EDGE-AT-THE-HALF-TURN.md#every-perfect-matching-of-a-minimum-counterexample).

The [exact verifier](verify_fault_rectangles.py) counts the physical rows on four small cubic graphs. It checks 170 nonzero rectangles, 9,208 instances of the ordinary-flow count identity, 2,068 opposite-corner bounds and 18 cycle flips with their multiplicities. Of 260 adjacent switches from infeasible sectors, 132 produce a strict gain and the predicted ordinary flows in the new bisection.
