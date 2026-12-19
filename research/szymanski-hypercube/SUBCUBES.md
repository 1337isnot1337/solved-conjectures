# A limit on subcube induction for Szymanski's conjecture

Research note for [issue 1479](https://github.com/1337isnot1337/solved-conjectures/issues/1479). The unrestricted conjecture remains open here. The examples below have explicit **shortest** arc-disjoint routings.

## Question and model

In the binary cube with both orientations of each edge, does every permutation admit arc-disjoint paths from the vertices to their respective images? The two arcs of an edge are separate resources. See the [1989 paper record](https://experts.mcmaster.ca/scholarly-works/135591), [Baudon, Fertin and Havel, pp. 44–45](https://dept-info.labri.fr/~baudon/Articles/PermutationsHn-versionDAM.pdf#page=2) and [West's problem list](https://dwest.web.illinois.edu/regs/szymanski.html). The restriction to shortest paths fails. Baudon, Fertin and Havel settle the unrestricted four-dimensional problem and also rule out general requests allowing two sources per vertex and one target. Those statements leave the general permutation question unresolved.

Consider the following possible induction. Choose a set $`K`$ of $`k`$ coordinates. Write a vertex as $`(v,i)`$, where $`i`$ is a label on $`K`$ and $`v`$ is a site on the other coordinates. Assign a label $`c`$ to each packet $`(v,i)\to(w,j)`$ and route in three stages through

```math
(v,i)\longrightarrow (v,c)\longrightarrow(w,c)\longrightarrow(w,j).
```

The outer stages use only coordinates of $`K`$. The middle uses only the other coordinates. For packets with $`v\ne w`$, require distinct middle labels among packets from each site, and also among packets to each site. Each middle layer then asks for a partial permutation on a smaller cube. Allow packets within a site to be routed directly there, without any middle label. All stages share the original arc capacities, with no shortest-path requirement.

**Proposition.** For every $`n\ge12`$ there is a fixed-point-free permutation on the $`n`$-cube with a shortest arc-disjoint routing for which this induction fails simultaneously for every $`K`$ with $`1\le |K|\le n/12`$. For one prescribed $`K`$, it suffices that $`3k+1\le n`$. All demands in the face witnessing failure for $`K`$ go between different sites for that choice of $`K`$.

## One set of coordinates

In addition to $`K`$, take two blocks of $`k`$ coordinates and one single bit. Hold all other bits fixed, obtaining a face of dimension $`3k+1`$. Write $`q=2^k`$. The sites on the face are triples $`(v,t,b)`$ with $`v,t`$ binary $`k`$-tuples and $`b`$ one bit. Use $`\bar v`$ for the bitwise complement. Let $`v^+`$ be the successor on a cyclic Gray code (for $`k=1`$, interchange the two words). To obtain such an order, start with the one-bit code and repeatedly list the previous code with a zero prefix, then its reverse with a one prefix.

Call $`H_v=(v,0,0)`$ a hub. Send the packet at label $`v`$ there to label $`v^+`$ at $`H_{v^+}`$. We arrange for each remaining label $`i\ne v`$ to supply one outgoing packet and for its associated incoming packet to reach the hub at label

```math
j=f_v(i)=
\begin{cases}
\bar v & i=\bar v,
\\ \bar i & i\ne\bar v.
\end{cases}
```

This permutes the labels other than $`v`$. Specifically, let $`t=i\oplus v`$ (bitwise addition modulo two), $`P=(v,t,0)`$ and $`Q=(v,t,1)`$. Use the following packets, where $`(P,a)`$ denotes label $`a`$ at site $`P`$.

* Send $`(H_v,i)`$ to $`(P,j)`$ and $`(Q,j)`$ to $`(H_v,j)`$.
* Send $`(P,a)`$ to $`(Q,a)`$ for every label $`a`$, and $`(Q,a)`$ to $`(P,a)`$ for every $`a\ne j`$.

The only unused sites are $`(v,0,1)`$. Send all their packets to $`(v^+,0,1)`$ preserving labels. This defines a permutation, with no request internal to any site.

## Why the induction fails

Every site on the face has $`q`$ outgoing and $`q`$ incoming requests. Thus each middle label must occur exactly once on each side at every site. In particular, across the boundary of any set of sites in this face, the outgoing and incoming multiplicities of each middle label agree. This counts requests by endpoints, regardless of where middle paths go.

Apply this to $`\{P,Q\}`$. Its only outgoing and incoming packets must have the same middle label. Hence at each hub all pairs indexed by $`i\ne v`$ balance separately. The incoming and outgoing packets of the Gray cycle at the hub also have equal middle labels. The entire hub cycle therefore uses one middle label $`c`$.

At $`H_v`$ with $`v=\bar c`$, the outgoing and incoming cycle packets together require at least $`2k`$ arcs local to this hub. Each pair with $`i\ne v,\bar v`$ has a common middle label, so the first leg of its outgoing packet plus the final leg of its incoming packet cost at least the distance from $`i`$ to $`\bar i`$, namely $`k`$. These legs alone exhaust the $`qk`$ local arcs. But the remaining pair has $`i=j=\bar v=c`$, so distinctness from the cycle forces it to use another middle label. That costs at least two more local arcs, a contradiction.

## Shortest routing

At hub $`H_v`$ put the bit in which $`v^+`$ differs from $`v`$ first in an ordering of the label coordinates. For $`i\ne v,\bar v`$, first move the packet from $`i`$ to $`j=\bar i`$ by flipping bits in that order. This would use distinct arcs even for all antipodal requests, since any given prefix of flips is a bijection and each stage uses a different dimension. The omitted antipodal request starting at $`v`$ leaves its first arc free. Use it to change label from $`v`$ to $`v^+`$ for the cycle packet, then move to the next hub in one step.

For every $`i\ne v`$ the outgoing packet is now at label $`j`$ of the hub. Take a shortest path using only the second site block to reach $`P`$, at label $`j`$. For the incoming packet use the one step from $`(Q,j)`$ to $`(P,j)`$ and reverse the preceding path to the hub. Opposite directions are distinct arcs. Different such pairs at a hub use distinct labels in this block, and different hubs have different first site blocks. The remaining direct requests between $`P`$ and $`Q`$ use exactly the remaining single-bit arcs between those sites. Finally the spare sites use direct steps on their own cycle. These paths are shortest and arc-disjoint.

## Simultaneous obstruction

Pack disjoint faces as above, one for each nonempty $`K`$ of size at most $`d=\lfloor n/12\rfloor`$. Choose auxiliary coordinates so every face has the first coordinate free, including when it already belongs to $`K`$. Among the $`2^{n-3k-1}`$ parallel faces each previously used vertex excludes just one. The total number of vertices needed, multiplied by $`2^{3d+1}`$, satisfies for $`n\ge24`$

```math
2^{3d+1}\sum_{k=1}^{d}\binom nk 2^{3k+1}
\le 4\cdot704^d\sum_{k=0}^{n}\binom nk 11^{-k}
=4\cdot704^d(12/11)^n
\lt 2^n.
```

Indeed $`2\cdot704(12/11)^{12}\lt2^{12}`$ and $`d\ge2`$. For $`12\le n\le23`$ the left side is $`256n\lt2^n`$. Hence a greedy choice succeeds. Use the given permutation on each face and flip the first coordinate on all uncovered vertices, which come in pairs. For just one prescribed face one can similarly flip any free coordinate of that face on the complement.

All constructed paths stay in their respective faces or in the uncovered set. For any $`K`$ in the range, its witness face includes whole label cubes at all of its sites, so no other requests can change the contradiction there. The result leaves open methods allowing repeated endpoints in middle layers or interleaving the two sets of directions.

## Checks

[The finite check](check_faces.py) enumerates the demands and directed paths of a witness face, checks endpoints, shortest lengths and arc capacities, and tests the forcing count at each possible common cycle label. The argument above handles the unbounded parameters. This is a method obstruction only, with no claim of priority or independent verification.
