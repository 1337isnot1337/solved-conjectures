# Restoring three separated edges at cyclic connectivity ten

Let $`G`$ be a connected simple cubic graph of cyclic edge connectivity at least ten. Take three edges $`I`$ whose endpoint sets have pairwise distance at least ten. Assume $`G`$ has girth at least eleven. If $`H=G-I`$ has a circular $`r`$-flow with $`r<13/3`$, then **$`G`$ has a nowhere-zero integer five-flow**. It can retain the orientation of the reference on $`H`$ and put unit current in suitable directions on all three restored edges. The same conclusion holds without a girth hypothesis if the three pairwise endpoint distances are at least fourteen.

Consequently, in a smallest five-flow counterexample of cyclic edge connectivity at least ten, smoothing the degree-two ends after deleting **any** three edges at pairwise endpoint distance at least ten gives a smaller cubic graph of circular flow number at least $`13/3`$. Two perfect matchings of such a counterexample cannot have just three common edges at pairwise distance at least ten. The [two-edge bound](NINE-HALVES-AFTER-TWO-INDEPENDENT-EDGE-DELETIONS.md) applies to two deletions. The three-edge result uses all eight orientations of the restored edges.

## The eight directed cuts

The independent deletions leave minimum degree two. A disconnection of $`H`$ would put cycles on opposite sides of a cut of size at most three in $`G`$. Similarly, if $`H`$ had a bridge, each side would contain a cycle by the degree sum. Its cut in $`G`$ would then have size at most four. Thus $`H`$ is connected and bridgeless.

Fix the positive reference orientation with currents in $`[1,r-1]`$. At a shore $`S`$ of $`H`$ write $`a,b`$ for the numbers of edges leaving and entering it, and put $`F(S)=4a-b`$. On each nonempty proper shore both counts are positive by conservation, and
```math
                  F(S)\ge (5-r)a>0 .                             \tag{TW1}
```
Orient the three restored edges with unit currents. Let $`d(S)`$ be their net inflow into $`S`$, the required residual divergence on $`H`$. The integral bounded-circulation theorem realizes that demand with currents in $`[1,4]`$ exactly when $`d(S)\le F(S)`$ on every shore. A failure has a witness with both shores connected in $`H`$. A disconnected violating shore has a violating component by additivity. If its complement is disconnected, apply additivity to the deficit on that complement in the reversed orientation with reversed demands. Keep a violating complementary component and add all others to the connected original shore. The resulting cut remains a bond in $`G`$. [Integral cut criterion and its bond form](FREE-WIRE-DIRECTIONS-AT-TIGHT-CIRCULAR-CUTS.md).

If $`t`$ restored edges cross a violating bond, then $`1\le F(S)\le t-1\le2`$. At capacity one (TW1) gives $`a=1,b=3`$. At capacity two it gives $`(a,b)=(1,2)`$ or $`(2,6)`$ since $`5-r>2/3`$. The physical width $`a+b+t`$ is at most seven except in the case $`t=3`$, $`(a,b)=(2,6)`$, of width eleven. A bond of width at most seven crossing two or more wires cannot occur: one connected shore must be a tree, of order its width minus two, and it contains ends of two different wires at distance at least ten. In the width-eleven case $`d(S)=3`$, so $`S`$ contains precisely the three heads of the chosen wire directions. It and its complement are cyclic, since a tree of width eleven has only nine vertices. If all eight choices fail, every transversal of the three terminal pairs thus occurs on an ordinary width-eight shore of directed capacity two.

## Intersecting two transversal shores

Fix two wires and one end on each. Let $`A,B`$ be the capacity-two witnesses obtained by choosing the two different ends of the third wire with the first choices fixed. Put
```math
   J=A\cap B,\qquad O=V(H)\setminus(A\cup B),\qquad
   X=A\setminus B,\qquad Y=B\setminus A.
```
Both $`J`$ and $`A\cup B`$ cross exactly the chosen two wires. Their directed capacities are at least two. At capacity one each shore and its complement would be connected, since all components have positive integer capacity measured from the appropriate side. This would give a width-six bond containing both distant wires.

The submodularity difference for $`F`$ is three times the number of ordinary edges between the two differences. Therefore
```math
                F(J)=F(A\cup B)=2,\qquad E_H(X,Y)=\varnothing.        \tag{TW2}
```
The set $`J`$ contains the fixed pair of marks and $`O`$ contains their opposite ends. Each has ordinary width three or eight, hence physical width five or ten, by (TW1) applied forwards on $`J`$ and backwards on $`O`$. In $`H`$ both sides of either cut have at most two components, since capacity two is additive over components, with the reversed orientation on the complementary side.

The complement of either $`J`$ or $`O`$ contains marks from all three wires. If it were a forest in $`G`$, width at most ten would give at most eight vertices by the cubic forest count $`|\partial S|=|S|+2c(S)`$. It would have at least three components to accommodate the three distant wires. Deleting edges to form $`H`$ cannot reduce that number. Thus each complementary side is cyclic. If $`J`$ or $`O`$ contains a cycle, its cut has physical width ten. Such a cyclic cut is a bond: on any disconnected side a cyclic component would have width strictly below ten, since another component contributes positive width and the opposite side contains a cycle. This bond crosses precisely the chosen pair of wires with their prescribed relative partition.

Suppose instead that $`J,O`$ are forests. Each contains two distant marks on at most eight vertices and has exactly two components. Neither set contains an entire wire. Every component has capacity one in the corresponding orientation, ordinary width four and physical width five, since it contains just one mark. Hence each is a three-vertex tree containing its mark. The twelve vertices of $`J\cup O`$ occupy these four trees.

Only the third wire joins $`X`$ and $`Y`$ in $`G`$ by (TW2). Summing their physical widths gives
```math
 |\partial_G X|+|\partial_G Y|
   =|\partial_H J|+|\partial_H O|-2|E_H(J,O)|+2\le18 .
```
One side, say $`X`$, has width at most nine. Its complement contains the twelve vertices just described, hence cannot be a forest of that width. Therefore $`X`$ is a forest on at most seven vertices. The component containing its end of the third wire has an ordinary edge into $`J`$ or $`O`$ by connectivity of $`H`$ and (TW2). Its marked vertex lies at distance at most seven from one of the four trees and at most nine from the mark in that tree. This contradicts separation. For each of the two relative partitions of the chosen pair, there must therefore be a cyclic ten-bond realizing that partition and leaving the third wire uncut.

## Incompatible cyclic ten-bonds

Use the two ten-bonds just obtained for one fixed pair $`e,f`$. Orient their shores so that the same end of $`e`$ is in both. Their four corners then place $`e`$ between intersection and outside, and $`f`$ between the two differences. For each pair of opposite corners the sum of its two physical boundary sizes is at most eighteen. Indeed the cut submodularity identity subtracts twice the number of edges on the other diagonal from $`10+10`$; that diagonal contains one of $`e,f`$. Applying it also after reversing the second cut gives the two sums.

Take a corner of width at most nine from each opposite pair. Its complement contains a whole cyclic shore of one of the two bonds, so the corner must be a forest. Each has at most seven vertices. The two selected corners are adjacent, hence together form an entire connected cyclic shore of a ten-bond, of order at most fourteen. It contains an end of $`e`$ and an end of $`f`$. When those endpoint sets are at distance at least fourteen this already contradicts the order bound.

At girth at least eleven the order bound is also impossible. For a connected shore on $`v`$ vertices, of cycle rank $`b`$ and boundary ten, cubic degree counting gives $`v=8+2b`$. At rank one this is only ten vertices, fewer than one cycle needs. A connected graph of rank at least two contains either two edge-disjoint cycles or a theta graph. For the latter, each pair of its three internally disjoint paths gives a cycle, so the sum of path lengths is at least $`\lceil3g/2\rceil`$ at girth $`g`$, giving at least $`\lceil3g/2\rceil-1`$ vertices. Two edge-disjoint cycles in a subcubic graph are vertex-disjoint and require at least $`2g`$ vertices. For completeness, take a cycle in a 2-connected block containing two cycles. Any chord or any component off the cycle having two distinct attachments supplies the third path of a theta. If all cyclic blocks are single cycles, two different blocks supply edge-disjoint cycles. At $`g\ge11`$ either alternative exceeds fourteen. This completes the contradiction and proves restoration.

## Application to two perfect matchings

If $`I=M\cap L`$ for two perfect matchings, the two complementary 2-factors $`G-M`$ and $`G-L`$ cover every edge of $`H`$. Independently orient their circuits, give the first factor weight one and the second weight two, and add the signed circulations. At an edge of $`H`$ the resulting absolute value is one, two or three, hence it gives an integer four-flow after orienting by its sign. Thus the restoration theorem applies whenever the three common edges satisfy its separation hypotheses. Suppression of degree-two vertices preserves the circular flow number. At a separated triple in a smallest counterexample the resulting cubic graph has order six less than the original. The cyclic connectivity and girth assumptions for a smallest counterexample are as in the [minimum-counterexample reductions](README.md#tuttes-5-flow-conjecture); cyclic connectivity ten is an additional hypothesis here. The argument leaves the closer triples and lower cyclic connectivities open.
