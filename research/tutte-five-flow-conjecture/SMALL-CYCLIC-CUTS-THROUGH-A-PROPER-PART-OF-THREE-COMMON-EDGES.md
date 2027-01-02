# One or two of the three common edges meet a small cyclic cut

Let $`G`$ be a connected simple cubic graph of girth at least eleven and cyclic edge connectivity at least six. Suppose two perfect matchings $`M,L`$ have exactly three common edges $`I`$. If $`G`$ has no nowhere-zero five-flow, there is a cyclic cut $`D`$ with the following counts. Interchanging $`M,L`$ gives the same conclusion for the other matching, possibly with a different cut.

| Cut width | Edges of $`I`$ on the cut | Additional edges of $`L`$ on the cut |
| --- | --- | --- |
| 6 | 1 | 1 |
| 6 | 2 | 0 |
| 7 | 1 | 0 |
| 7 | 2 | 1 |
| 9 | 1 | 0 |

**At cyclic connectivity at least seven, only the two rows with one common edge and no other matching edge are needed.** At connectivity at least eight the width must be nine. In particular, even if all three common edges cross the same minimum cut, that cut alone cannot account for failure. The witness is a bond except possibly at width nine and connectivity six. In that one case the cut can be taken to be a corner of two bonds of width at most eleven, each containing common edges. These conclusions give a finite test on all matching switches for each fixed common triple in a smallest counterexample.

## The exceptional small cuts

Use the [two-factor circulation and its directed capacity](THREE-COMMON-MATCHING-EDGES-FORCE-A-TIGHT-CYCLIC-NINE-CUT.md#the-six-marked-odd-circuits). To recall the assumptions, oddness at most four already gives a five-flow at this cyclic connectivity. Otherwise the six endpoints of $`I`$ are on six different odd circuits of $`F=G-M`$, since $`L`$ pairs the unmarked vertices along each circuit. Add the oriented factor $`F`$ with weight two to the oriented factor $`G-L`$ with weight one. This gives a reference on $`H=G-I`$, a connected bridgeless graph. Exactly the ordinary edges belonging to $`L`$ have reference magnitude two. Both ordinary edges at each marked vertex lie on its own circuit of $`F`$, so no two marks on distinct common edges are adjacent in $`H`$. [Mazzuoccolo and Steffen, Theorem 1.2](https://arxiv.org/pdf/1412.5398v1).

Try all eight choices of unit currents on $`I`$. For each failing choice there is a shore of a bond in $`H`$ on which the wire inflow is larger than $`c=4a-b`$, where $`a,b`$ count the outgoing and incoming ordinary edges. That bond is also a bond after adding the wires that cross it. A choice with no failure gives an integral five-flow. If $`t`$ common edges cross the failed bond, then $`1\le a\le c\le t-1\le2`$. Each side contains at least $`t`$ distinct marks and at most $`a`$ circuits of $`F`$ cross, so the original cut is cyclic.

At capacity one, $`(a,b)=(1,3)`$. At capacity two the possibilities are $`(1,2)`$ and $`(2,6)`$. For $`(1,3)`$ and $`(2,6)`$ conservation forces all outgoing reference values to be three and all incoming values one. For $`(1,2)`$ exactly one ordinary crossing has magnitude two: the only positive integer decompositions allowed are $`2=1+1`$ and $`3=1+2`$. Thus the complete list of failing bonds is

| Physical width | Common edges crossed | Additional $`L`$ edges |
| --- | --- | --- |
| 6 | 2 | 0 |
| 6 | 3 | 1 |
| 7 | 3 | 0 |
| 11 | 3 | 0 |

The first row already proves the theorem. Call either all-three cut of width six or seven a small cut. For all all-three failures the three wire heads must lie together: a smaller net inflow is at most one. The projective split of such a cut records its three choices of ends up to simultaneous reversal.

Unless one of the claimed bonds already exists, all the small witnesses have the same projective split. Indeed two different splits put at least one common edge on each diagonal of their four corners, and two common edges on one diagonal. Ordinary cut submodularity implies that the two opposite corner widths on each diagonal sum to at most the sum of the original widths minus twice the number of edges on the other diagonal. The complement of each corner contains a cyclic shore of an original bond. Choose a corner of smaller width on each diagonal. If the original widths sum to at most thirteen, each chosen width is at most five, so both corners are forests. For two width-seven bonds, each chosen width is at most six. A cyclic corner has width six, and all its $`L`$ crossings are common edges because that holds on both cuts. Its number of $`L`$ crossings is one or two and has the parity of its physical width by the cubic degree and perfect matching sums. Thus it realizes the second row of the first table. If both chosen corners are forests, each has at most four vertices, by $`|\delta S|=|S|+2\,\mathop{\mathrm{components}}(S)`$ on cubic forest shores. The chosen adjacent corners together form a whole cyclic shore on at most eight vertices, contrary to girth.

## Pair cuts and the final uncrossing

Fix two common edges $`e,f`$. If a small witness exists, choose the relative positions of one end of each *opposite* to their relative split in that witness. Otherwise choose either relative position. Now take the two width-eleven witnesses $`A,B`$ for the chosen two ends and the two possible ends of the third wire. They have directed capacity two, with the same orientation convention. Let $`J=A\cap B`$, $`O=V(H)\setminus(A\cup B)`$, $`X=A\setminus B`$ and $`Y=B\setminus A`$.

Both $`J`$ and $`A\cup B`$ have capacity at least two unless the theorem is already proved. At capacity one each side has more marked circuits than can cross, so this would be a cyclic width-six cut crossing exactly $`e,f`$ and no other $`L`$ edge. A cyclic cut of width six or seven is a bond: a disconnected cyclic shore would have a cyclic component of boundary at least six, while each other component contributes at least three. The last bound follows because a cubic graph of this cyclic connectivity is three-edge-connected, by the cubic forest identity. Now directed submodularity, with difference $`3|E_H(X,Y)|`$, gives $`c(J)=c(A\cup B)=2`$ and no ordinary edge between $`X,Y`$.

Measure $`O`$ in the opposite orientation. Each of $`J,O`$ has physical width five or ten, and its complement contains a whole odd circuit since it has four marks and at most two of their circuits cross. If both $`J,O`$ are forests, the two marked circuits touching each forest use its entire allowance of two crossing circuits. It thus has ordinary width eight and no ordinary $`L`$ crossing. The marked odd circuits of the third wire avoid $`J,O`$ and lie in $`X,Y`$ respectively. Those shores are cyclic, the third wire is their only link and it is their only $`L`$ crossing. Furthermore

```math
 |\delta_G X|+|\delta_G Y|
   =|\delta_H J|+|\delta_H O|-2|E_H(J,O)|+2\le18 .
```

The smaller cut crosses just one matching edge, hence has odd width seven or nine. It is a corner of the original width-eleven bonds.

Otherwise choose a cyclic side among $`J,O`$. Its width is ten, and the saturation at ordinary width eight excludes all $`L`$ crossings except $`e,f`$. If a side of this ten-cut is disconnected, a cyclic component there has width at least six. The remainder can only be one three- or four-boundary tree, of order one or two, since each component contributes at least three edges. A singleton uses exactly one of $`e,f`$, leaving a cyclic seven-bond with one matching edge. A two-vertex tree uses zero or two matching crossings. It cannot use both: its vertices would be adjacent ordinary endpoints of different common wires. Thus it leaves a cyclic six-bond with precisely $`e,f`$ as its matching edges. We have proved the required conclusion or obtained an actual cyclic ten-bond realizing the chosen pair split, crossing precisely $`e,f`$ from $`L`$.

If a small bond was present, intersect it with this ten-bond. The two selected common wires occupy different diagonals. Each pair of opposite corner widths has sum at most $`7+10-2=15`$. Every corner crosses one of $`e,f`$, possibly the third wire, and at most one additional $`L`$ edge, which can occur only on the small width-six bond. A cyclic corner of width at most seven has exactly one of the claimed counts by parity. If the cyclic connectivity is at least seven, the small bond could only have width seven and has no additional matching edge. A cyclic seven-corner must then contain exactly one matching edge. If neither of the two smaller opposite-pair choices is cyclic, those adjacent forests form a cyclic original shore of order at most $`(7-2)+(7-2)=10`$, again impossible.

If there was no small bond, use the construction at both relative positions of $`e,f`$. The two ten-bonds are incompatible on these wires. The smaller corner in either opposite pair has width at most nine, has a cyclic complement, and crosses precisely one $`L`$ edge, in $`I`$. A cyclic choice gives width seven or nine. Otherwise the two adjacent forests form a connected cyclic ten-bond shore of order at most fourteen. At cycle rank one its order is ten. At rank at least two it contains disjoint cycles or a theta graph on at least $`\lceil 3\cdot11/2\rceil-1=16`$ vertices. This gives the final contradiction. [Ten-bond order calculation](RESTORING-THREE-SEPARATED-WIRES-AT-CYCLIC-CONNECTIVITY-TEN.md#incompatible-cyclic-ten-bonds).

At cyclic connectivity at least seven a cyclic nine-cut is already a bond, since a disconnected cyclic shore would contribute at least $`7+3`$ crossings. At connectivity six, the two constructions of a possibly disconnected nine-cut explicitly gave it as a corner of two qualifying bonds. This proves all assertions about the cut geometry.

## A bounded test over all even-circuit switches

Fix $`M,I`$ in a smallest counterexample. For each even circuit of $`F`$ choose either alternating perfect matching. Each odd circuit has its unique mark and forces the matching on the remaining even path. These choices give exactly all perfect matchings $`L`$ sharing precisely $`I`$ with $`M`$. The candidate cuts can be chosen before these switches: take all bonds through a common edge of width at most eleven and the four corners for every ordered pair of such bonds. Retain only cyclic cut boundaries satisfying the widths and common-edge counts in the first table. At cyclic connectivity at least seven use just the two single-edge rows in the theorem.

Write $`b=3B(11,L(11))`$ using the [rooted physical bond bound](BOUNDED-BONDS-THROUGH-AN-EDGE-AND-SIMULTANEOUS-DELETION-CORES.md#counting-physical-bonds-through-one-edge). This fixed list has at most $`b+4b^2`$ entries independently of the order of the graph. An entry qualifies for $`L`$ precisely when its count of additional matching edges is the listed one. This depends on at most four even-circuit switches: the cut has width at most nine, at least one crossing is in $`I`$, and a circuit using the remaining crossings uses at least two. The odd circuits make fixed contributions. Forbidding a qualifying assignment is therefore a Boolean condition on at most four switches. It can be written using at most sixteen clauses of width at most four by excluding its qualifying assignments individually.

If the conjunction of these avoidance conditions is satisfiable, the resulting matching pair forces a five-flow on the original graph. Consequently, for every fixed common triple of a smallest counterexample the finite conjunction must be unsatisfiable. The number of participating switches is bounded even at cyclic connectivity six. This does not bound the order of the graph realizing an unsatisfiable conjunction, or the minimum possible size of a matching intersection.
