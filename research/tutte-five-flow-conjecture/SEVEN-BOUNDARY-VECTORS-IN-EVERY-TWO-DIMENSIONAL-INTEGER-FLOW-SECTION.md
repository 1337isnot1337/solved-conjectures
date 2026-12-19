# Seven boundary vectors in every two-dimensional integer flow section of an obstruction

Delete a vertex $`u`$ from a simple cubic graph $`G`$. Write $`H=G-u`$ and let $`T`$ consist of its three neighbors. Orient the edges of $`H`$ arbitrarily and allow integer currents from one to four in those directions. Fix the **exact integer divergence** at every vertex outside $`T`$ to a specified multiple of five. Vary the currents and record the three terminal divergences. Call this set an integer flow section. Arbitrarily many of the fixed divergences can be nonzero. Every nowhere-zero modular flow on the closed graph occurs in a section, since each edge residue has a unique representative from one to four in the reference direction.

**If a section has affine dimension two and at least eight boundary vectors, $`G`$ has a nowhere-zero five-flow.** When $`G`$ has no such flow, its sections satisfy the following restrictions.

* Every two-dimensional section contains one vector congruent to $`(0,0,0)`$ modulo five. Each other vector differs from it by a permutation of $`(1,-1,0)`$.
* A one-dimensional section either keeps one terminal divergence fixed at a multiple of five or has at most two boundary vectors. In the latter case, two distinct vectors require the fixed coordinate to be $`1`$ or $`-1`$ modulo five.

These restrictions hold at every vertex, in each reference orientation and for every assignment of the fixed integer divergences. A two-dimensional section containing a boundary word congruent to a permutation of $`(2,-2,0)`$ already supplies a full flow on $`G`$.

## Computing a section from six minimum cuts

Take one integer representative $`a`$ in a nonempty section. Changes on an oriented edge range from $`1-a_e`$ to $`4-a_e`$. Write $`c(S)`$ for the total capacity out of a set of sites in the residual network. It is the sum of $`4-a_e`$ over edges directed out of $`S`$ and $`a_e-1`$ over edges directed in. For each terminal $`i`$ put
```math
 U_i=\min_{S\cap T=\{i\}}c(S),\qquad
 L_i=\min_{S\cap T=T\setminus\{i\}}c(S).
```
The possible terminal changes are precisely
```math
 x_a+x_b+x_v=0,\qquad -L_i\le x_i\le U_i
                 \quad(i\in T),\qquad x_i\in\mathbb Z .
```
Indeed the cut test for integral transshipment is $`\sum_{i\in S\cap T}x_i\le c(S)`$ for every $`S`$. Empty and full terminal traces impose no restriction. A singleton gives an upper bound on that coordinate and its complement a lower bound. Thus every integer point of the displayed box section is physically attainable. Changing the initial representative while holding its exact divergence at **all** vertices fixed leaves these six bounds unchanged because the change in a cut capacity is the negative of the change in total divergence on its bank.

Add the initial terminal divergences to obtain the actual section. Their sum is a fixed multiple of five. Translate a coordinate by that multiple to work in the sum-zero plane without changing any residue. The graph has a five-flow as soon as one resulting triple has all coordinates nonzero modulo five. Use these three divergences modulo five as the currents from $`u`$ to its neighbors.

## Rigidity of the integer polygon

The real box section in the sum-zero plane has integral vertices since a vertex fixes two coordinates at integral endpoints. The grid of integral coordinate lines triangulates every two-dimensional section into elementary triangles. In one orientation their vertices are $`z+e_i`$ for the three coordinate unit vectors, with $`\sum z_i=-1`$. In the other orientation negate the triangle.

Suppose every vertex of an elementary triangle has a zero coordinate modulo five. If exactly one coordinate of $`z`$ is zero modulo five, incrementing that coordinate gives a vertex with all three nonzero. If none is zero, all three must be $`-1`$ modulo five for every vertex to be singular, contrary to the sum $`-1`$. Therefore exactly two are zero, and the third is $`-1`$. The triangle has exactly one vertex whose three coordinates vanish modulo five. Two triangles sharing an edge must have the same such vertex because their coordinates vary by at most two, whereas two distinct all-zero residue vectors differ by at least five in a coordinate.

The elementary triangles of a convex polygon are connected across edges, and every lattice point of the polygon belongs to at least one of them. All triangles therefore meet the same central lattice point. It and its six nearest lattice neighbors give the asserted bound. In one dimension a coordinate is fixed throughout the box section. If its residue $`c`$ is nonzero, a second coordinate must have residue either zero or $`-c`$ at every consecutive integer value it takes. This allows at most two consecutive values. The seven-vector bound is sharp for box sections of the sum-zero plane, as shown by $`[-1,1]^3`$.

## Six physical bonds around a deleted vertex

In a smallest counterexample each deletion $`G-u`$ is connected and bridgeless. A disconnection or bridge would give a physical cut of width at most two on placing $`u`$ on the bank with more of its spokes. The deletion therefore has a nowhere-zero five-flow by minimality, suppressing degree-two sites if needed. The following restriction thus applies at every deleted vertex.

For **every** nowhere-zero modular five-flow on $`H`$ whose three terminal residues are zero, there is a dichotomy in a graph without a five-flow. Either some terminal has no permitted unit path to or from either of the others, or every one of the six rooted cut capacities is at most one. Here permitted paths follow arcs of positive residual capacity. In fact $`U_i`$ is the attained maximum supply from $`i`$ to the two other terminals together, by single-source maximum flow to their contraction. Reversing the arcs gives the corresponding statement for $`L_i`$. A section of dimension at most one fixes a coordinate, so at that terminal both capacities are zero. In dimension two the initial all-zero triple is the unique center and all six attained extrema are within one of it. A single rooted capacity of two, together with participation of each terminal in some permitted exchange, is therefore sufficient to repair the whole graph.

Suppose a smallest counterexample admits a five-flow on $`H`$ with zero residue at all three ports. Orient every ordinary edge in the direction of its positive canonical magnitude one or two. A permitted unit traversal can follow a light edge forwards and a heavy edge either way. Suppose the three terminals reach one another by such paths. Then **each of the six one-sided terminal minimum cuts has capacity one**. In fact every proper terminal trace has capacity at least one by reachability. Consequently each of the six neighbor vectors of the initial triple is attainable. The section is two-dimensional and its initial triple is its central all-zero residue vector. If $`U_i\ge2`$, putting $`+2`$ at $`i`$ and $`-1`$ at both other terminals gives a full flow. Reversing the change likewise excludes $`L_i\ge2`$.

For each terminal take a bank containing it alone and minimizing either its outward or its inward capacity. Keeping just its connected component containing that terminal preserves the minimum, since the capacity is one and mutual reachability still requires one. The other two terminals must lie in one component of the complement. Otherwise each of their components would need a positive capacity between its component and the chosen bank in the direction being minimized. Absorb all unmarked complementary components into the bank. The resulting cut is a bond of $`H`$ of the same capacity. On adding $`u`$ to the complement it is also a physical bond of $`G`$.

In the canonical orientation, forward capacities are three on light edges and two on heavy edges. Reverse capacities are zero and one, respectively. Thus across the ordinary bond all edges point the same way, exactly one being heavy. If there are $`j`$ light edges, the zero residue at every port gives $`j+2\equiv0\pmod5`$. Adding the zero spoke makes the physical width $`j+2`$. The opposite bank contains a cycle through $`u`$ and the path in the ordinary complement joining the two other terminals. At physical width five, cyclic six-edge-connectivity makes the one-terminal bank a tree on three vertices by the cubic degree identity. Every other such width is at least ten. These six oriented tests need no bound on the number of charged components in the original flow. [Cyclic connectivity of a minimum](FULL-FOUR-PORT-RESPONSE.md).

## The seven words occur in a physical section

Take three positive and three negative two-site banks indexed by $`i\in\mathbb Z/3\mathbb Z`$. In a positive bank a defect $`D_i^+`$ sends a heavy current of magnitude two to an ordinary site $`P_i^+`$. Reverse that orientation in the negative banks. Join $`D_i^+`$ to $`D_i^-`$ by a heavy edge and $`P_i^+`$ to $`P_i^-`$ by a light edge subdivided at the terminal $`w_i`$. The last two light matchings go from $`P_i^+`$ to $`P_{i+1}^-`$ and from $`D_i^+`$ to $`D_{i-1}^-`$. Direct all edges between banks from positive to negative. Add the deleted vertex $`u`$ adjacent to the three terminals.

These assigned currents conserve modulo five and have zero terminal divergence. Each individual bank and each edge of the external heavy matching can be traversed both ways in the unit residual network. Contracting them leaves forward light connections between adjacent indices in both cyclic directions, so every terminal reaches the others. The positive bank at $`i`$ together with $`w_i`$ has inward capacity one, and the negative bank together with $`w_i`$ has outward capacity one. Both cuts have three light edges and one heavy edge, all canonically pointing the same way. Every $`U_i,L_i`$ therefore equals one, and the physical integer section contains exactly the seven vectors of the unit hexagon.

The closed cubic graph itself is Hamiltonian. With $`i=0,1,2`$, label $`(P_i^+,D_i^+,P_i^-,D_i^-,w_i)`$ by $`5i,5i+1,\ldots,5i+4`$ and $`u`$ by 15. A Hamilton cycle follows
```math
 15,4,0,1,13,11,10,2,3,6,8,7,9,5,12,14,15.
```
Its alternating edge colors and complementary matching give a proper three-edge-coloring. Thus other integer sections give a full flow on the same graph.

## Exact repair test for an arbitrary private flow

Suppose $`q`$ is nonzero everywhere on $`G`$ except on $`uv`$. Scale it and name the other two neighbors $`a,b`$ so the outward currents at $`u`$ are $`(1,-1,0)`$ on $`(ua,ub,uv)`$. Use its restriction to $`H`$ to compute the six bounds. The section of $`q`$ gives a full five-flow if and only if its change box contains at least one row of
```math
 (0,-1,1),\quad (1,0,-1),\quad (-2,0,2),\quad (0,2,-2),
 \quad (-3,2,1),\quad (-2,3,-1).
```
For a successful change with $`x_v>0`$, if $`x_b<0`$ the box contains $`(0,-1,1)`$. Otherwise $`x_a=-x_b-x_v`$. When $`x_v\ge2`$ the box contains $`(-2,0,2)`$. When $`x_v=1`$, the values $`x_b=0,1`$ would leave a zero at $`a,b`$, respectively, so it contains $`(-3,2,1)`$. Negating and interchanging $`a,b`$ gives the other three rows when $`x_v<0`$. Each listed change gives three nonzero residues. The two three-unit tests allow one terminal to exchange currents with both of the others at once. All six tests use the physical graph independently of how many charged magnitude paths the original row contains. [Repair with one pair of charged paths](REPAIRING-A-PRIVATE-FIVE-FLOW-WITH-ONE-PAIR-OF-CHARGED-PATHS.md).

A different five-flow can use a different section. To locate the alternative exact divergences, orient every edge in the direction of its positive canonical magnitude one or two. At a nonterminal, the outward triple of $`q`$ is either $`(s,s,-2s)`$ or $`(s,2s,2s)`$ with $`s=\pm1`$. In the first type the possible divergences congruent to zero, using positive representatives from one to four, are zero and $`5s`$. In the second type they are $`5s`$ and $`10s`$. Thus at each nonterminal every section differs from the starting one by either zero or $`5s`$. The box theorem applies even when many changes occur together. What remains open is to force a section with a fully nonzero boundary in every bridgeless cubic graph. [Independent box and physical section checks](verify_three_terminal_integer_sections.py).

## Choosing the starting rows independently across a cut

For the branched change $`(-3,2,1)`$, divide $`H`$ into banks $`X,Y`$ with $`b,v\in X`$ and $`a\in Y`$. Fix the original nonzero currents on all crossing edges. On each bank allow a nonempty family of local starting rows that conserve modulo five with these common crossing currents and have the original terminal residues $`(1,-1,0)`$. Any two opposite starting rows then glue to a private flow. Name a common set of distinct crossing edges that can each take a unit increase from $`X`$ to $`Y`$ in the residual network. A correction will use three of these ports and leave every other crossing edge unchanged.

On $`X`$ give a supersource two units of capacity to $`b`$ and one to $`v`$. A port set is independent in a chosen starting row when it can receive one unit per port from that supersource. On $`Y`$ use the port sets that can send one unit per port to $`a`$. The paths stay in their respective banks except for the named crossing ends. These are matroids on the shared set of ports: replace integral capacities by unit arcs and work in the line digraph so arc-disjoint linkages are vertex-disjoint. Use a separate terminal vertex for each named port, including ports with common physical endpoints. The opposite bank uses the reverse linkage construction.

**Suppose every retained state can route three ports and can reach each named port individually. If every pair of named ports can be routed in some retained state on each side, some choice of the two starting rows repairs $`G`$.** The common-triple lemma is the one used in the companion three-flow note *Pairwise Routing Across a Cut Selects a Three-Flow*. For its proof, suppose that no opposite pair of matroids shares an independent triple. By matroid intersection every such pair has parallel classes $`P,Q`$ covering all ports. Indeed a minimizing partition of rank sum at most two must have ranks one and one since both matroids are loopless and have rank at least three. The covering classes are nonsingletons since each must contain at least two other parallel classes of the opposite matroid. [Matroid intersection theorem](https://math.mit.edu/~goemans/18433S11/matroid-intersect-notes.pdf#page=4).

Choose a smallest nonsingleton parallel class $`P`$ in the entire family. Take an opposite state separating two elements of $`P`$. In a cover of this pair of states the first covering class must then be $`P`$, since every other class on its side is disjoint from $`P`$. Outside the opposite covering class $`Q`$ there are at least two parallel classes, each properly contained in $`P`$. They must be singletons. Neither singleton can belong to any covering class in this opposite state. Thus **every** state on the first side puts these two labels in a common parallel class, contrary to its pairwise routing hypothesis.

Concatenating a common triple of port linkages changes the terminal divergences by exactly $`(-3,2,1)`$. Combining the two banks uses each named crossing once and respects every original residual bound. The resulting boundary residues $`(-2,1,1)`$ close to a full five-flow. Thus for this partition and crossing word, a true failure with nonempty eligible families on both sides forces a *fixed pair of ports* that cannot be routed in any retained state on one side. The opposite states and the exact divergences of their internal vertices may vary independently throughout this test.
