# A five-flow bound for arbitrarily many common matching edges

Let $`G`$ be a connected simple bridgeless cubic graph. Write $`p`$ for its cyclic edge connectivity and $`k=\mu_2(G)`$ for the least intersection size of two perfect matchings. **If $`k\ge4`$ and $`p\ge5k-5`$, then $`G`$ has a nowhere-zero integer five-flow.** For $`k=3`$ the same argument gives the sufficient condition $`p\ge11`$. No further girth hypothesis is required. Steffen's general sufficient condition is $`p\ge5k-3`$. At $`k=3`$ and girth at least eleven, the [three-common-edge theorem](THREE-COMMON-MATCHING-EDGES-FORCE-A-TIGHT-CYCLIC-NINE-CUT.md) further reduces the sufficient connectivity to ten. [Steffen, Theorems 1.2, 1.3 and 2.2](https://arxiv.org/pdf/1306.5645v1).

## Directed cuts force every relative pattern

Choose perfect matchings $`M,L`$ meeting in the $`k`$ edges of $`I`$. Suppose $`k\ge3`$ and $`p\ge5k-5`$. If the oddness $`\omega`$ is at most $`2k-2`$, the cited criterion $`p\ge5\omega/2-3`$ already gives a five-flow, including the case of an even two-factor by edge colouring. Thus we may assume $`\omega\ge2k`$. On each circuit of $`F=G-M`$, the unmarked vertices are matched along the circuit by $`L`$. Each odd circuit needs a mark from $`V(I)`$. There are exactly $`2k`$ odd circuits and each contains one mark.

Orient the circuits of $`F`$ with weight two and those of $`G-L`$ with weight one, adding signed currents. On $`H=G-I`$ this is a nowhere-zero four-flow whose directions on $`F`$ agree with the circuit orientations. Since $`H`$ has minimum degree two, disconnection would separate cyclic shores by at most $`k<p`$ wires. On a proper nonempty shore let $`a,b`$ count the outgoing and incoming ordinary edges. Its directed capacity $`c=4a-b`$ satisfies $`c\ge a\ge1`$ by conservation of reference values in $`[1,3]`$. At most $`a`$ heavy circuits cross. The same statements hold after reversing the arrows. [Integral cut criterion](FREE-WIRE-DIRECTIONS-AT-TIGHT-CIRCULAR-CUTS.md).

For each orientation of the wires, give each unit current and try to satisfy the resulting demand on $`H`$ with integer currents in $`[1,4]`$. Failure gives a shore with $`t`$ crossing wires and $`c`$ strictly below their net inflow, so $`a\le c\le t-1`$. Each side has at least $`t`$ distinct marks, hence contains a whole marked odd circuit. Its physical width is $`t+5a-c\le t+4c`$. If $`t\le k-1`$ or $`c\le k-2`$ the width is at most $`5k-8`$. For $`t=k,c=k-1`$ but $`a<c`$ it is at most $`5k-9`$. Thus only $`t=k,c=a=k-1`$ can fail. Its width is $`5k-4`$ and the shore contains precisely the $`k`$ wire heads.

Suppose all choices fail. Fix one omitted wire and one end on each of the other $`k-1`$ wires. The two choices on the omitted wire give capacity-$`k-1`$ shores $`A,B`$. Write $`J=A\cap B`$, $`O=V(H)\setminus(A\cup B)`$, $`X=A\setminus B`$ and $`Y=B\setminus A`$. The directed capacity on either $`J`$ or $`A\cup B`$ cannot be at most $`k-2`$. Each side of either cut has at least $`k-1`$ marks, so it would be cyclic of physical width at most $`(k-1)+4(k-2)=5k-9`$. Directed cut submodularity, whose difference is $`3|E_H(X,Y)|`$, now gives

```math
 c(J)=c(A\cup B)=k-1,\qquad E_H(X,Y)=\varnothing .
```

The sets $`J,O`$ each have ordinary width at most $`4(k-1)`$ and physical width at most $`5(k-1)`$, using the reversed orientation for $`O`$. Each complement contains $`k+1`$ marks and at most $`k-1`$ of their circuits cross, so it is cyclic.

If both $`J,O`$ were forests, each would use all its $`k-1`$ available crossing heavy circuits on its own $`k-1`$ marks. The two remaining marked circuits avoid $`J\cup O`$ and lie in $`X,Y`$ respectively, since neither uses the wires and no ordinary edge joins $`X,Y`$. The omitted wire is the only physical edge between these cyclic regions. Therefore

```math
 |\delta_G X|+|\delta_G Y|
  =|\delta_H J|+|\delta_H O|-2|E_H(J,O)|+2\le8(k-1)+2.
```

One cyclic cut would have width at most $`4k-3<5k-5`$. Thus one of $`J,O`$ is cyclic. This already gives a five-flow at $`p\ge5k-4`$, since the cut has width at most $`5k-5`$.

At $`p=5k-5`$ it gives a minimum cyclic bond of exactly that width: an extra component of a disconnected shore would leave a cyclic component with width below $`p`$. The bond crosses all but the omitted wire, with the selected relative choices of their ends. Hence for a fixed omission every one of the $`2^{k-2}`$ partitions up to global reversal is realized. Its ordinary crossing currents are $`k-1`$ threes against $`3(k-1)`$ ones; no edge of $`L\setminus I`$ crosses.

## Two shortest cycles cannot realize distinct patterns

Let $`k\ge4`$, so $`p=5k-5\ge15`$. The girth $`g`$ of $`G`$ is at least $`p`$. Indeed $`|V(G)|\ge2kg`$ by the disjoint odd circuits. A shortest cycle has boundary at most $`g`$, whereas an acyclic complement on $`|V(G)|-g`$ vertices would have boundary at least $`|V(G)|-g+2>g`$. Thus its cut is cyclic and $`g\ge p`$.

Take any two minimum cyclic bonds realizing different relative patterns for a fixed omission. Both diagonals of their four corners contain a common wire. For each opposite pair of corners, the sum of its widths is at most $`2p-2`$ by cut submodularity in the two orientations. The smaller corner in either pair must be a forest, since its width is below $`p`$ and its complement contains a cyclic shore of an original bond. Each selected forest has at most $`p-3`$ vertices by cubic degree counting. Their union is an entire connected cyclic shore of one original bond, of order less than $`2p`$.

Every connected cyclic $`p`$-shore $`S`$ on fewer than $`2p`$ vertices is a cycle of length $`p`$. To see this, it contains no two vertex-disjoint cycles by girth. Let its cycle rank be $`b`$. If $`b\ge2`$, repeatedly remove leaves and suppress degree-two vertices, retaining loops and parallel edges. The connected result is a cubic multigraph of the same rank. It still has no two vertex-disjoint cycles, since disjoint cycles lift under subdivision. Write $`n'`$ for its order and $`j`$ for its girth, including loops and digons. A shortest cycle has at most $`j`$ edges leaving it. If the complement is nonempty, it is a forest of boundary at least $`n'-j+2`$, giving $`n'\le2j-2`$. If $`j\ge5`$ the shortest cycle is chordless, and each of its vertices has a distinct neighbour off it: two attachments to the same vertex give a cycle of length at most $`2+\lfloor j/2\rfloor<j`$. Thus $`n'\ge2j`$, a contradiction, including the possibility of an empty complement. Hence $`j\le4`$ and $`n'\le6`$, also when the complement is empty. It follows that $`b=1+n'/2\le4`$.

Cubic degree counting on the original shore now gives $`|S|=p-2+2b\le p+6`$. A connected subcubic graph of rank at least two contains disjoint cycles or a theta graph. The latter uses at least $`\lceil 3p/2\rceil-1>p+6`$ vertices at girth at least $`p\ge15`$. This excludes $`b\ge2`$. At rank one the same degree count gives $`|S|=p`$, so its one cycle occupies the entire shore. [Theta size and the rank-two alternatives](RESTORING-THREE-SEPARATED-WIRES-AT-CYCLIC-CONNECTIVITY-TEN.md#incompatible-cyclic-ten-bonds).

Hence for any two different patterns, at least one has a bond shore that is a $`p`$-cycle. Yet at most one pattern can be realized on a $`p`$-cycle. Otherwise take such cycles $`C,D`$ for different patterns on the same $`k-1`$ wires. Their actual shores choose the same endpoint of some wire and opposite endpoints of another, since their patterns differ even up to reversal. At the common endpoint both cycles use its other two incident edges, giving a common path of length two. The other wire joins $`u\in C\setminus D`$ to $`v\in D\setminus C`$. Removing the shared two-edge path leaves one arc of length $`p-2`$ in each cycle between the ends of that path. The two walks from $`u`$ to $`v`$ via these ends have lengths summing to $`2(p-2)`$ and avoid the other wire. A shortest such path, closed by that wire, gives a cycle of length at most $`p-1`$.

For $`k\ge4`$ there are at least four relative patterns. At least two would have to have cycle shores, a contradiction. This proves the five-flow bound. The minimum possible matching intersection in an arbitrary counterexample, and flowability at every lower cyclic connectivity, remain open.
