# Five-flows on arbitrary networks of signed cubic pieces

Partition a connected cubic graph into connected pieces. The edges between pieces are called wires. In a piece let $`q`$ count its wire contacts, each at a distinct vertex. Let $`p`$ be the least internal cut width for which both shores of the piece contain a cycle, with $`p=\infty`$ when no such cut exists. Give the sites of each piece a sign. Inside a piece consider the following objects: each contact as a single site, and each internal monochromatic edge as its set of two ends. Assume the distance between distinct objects within each piece is at least four. Write $`s`$ for the larger of the internal positive-positive and negative-negative edge counts.

Suppose initially the two sign classes are equally large in each piece. At **every wiring** the graph has a nowhere-zero five-flow when each piece satisfies

```math
                       p\ \ge\ 5q/8+5s/2 .
```

The circular flow number is at most $`24/5`$ if each piece instead satisfies $`p\ge2q/3+8s/3`$. If every piece is bipartite with its bipartition signs, the contact distance is at least five, and $`p\ge q`$ in each piece, the graph has a **four-flow**. These results allow arbitrary numbers of pieces, contacts and separated odd-cycle defects. Reversing all signs independently in any pieces preserves the conclusions. [Balanced valuations on the original cubic graph](FIVE-FLOWS-ACROSS-A-MINIMUM-CUT-WITH-TWO-BIPARTITE-SHORES.md).

## The cut proof

For a set inside one piece, let $`D`$ be its signed size, $`d`$ its internal cut width and $`t`$ its number of contacts. Summing the signed cubic degrees gives $`3|D|\le d+t+2s`$: only monochromatic internal edges contribute two equal signs. For a cyclic split, use balance to apply this to the shore with fewer contacts. Thus

```math
                3|D|\le d+q/2+2s .
```

Under the first width hypothesis this gives $`|D|\le3d/5`$, and under the second it gives $`|D|\le7d/12`$.

If one shore is a forest, use that shore and sum over its tree components. A tree with $`v`$ sites and $`t`$ contacts has $`d=v+2-t`$. Let $`k`$ be its number of internal monochromatic edges. Then $`3|D|\le d+t+2k`$. If $`t+k\ge2`$, take the radius-one neighborhoods within this tree of its $`t+k`$ objects. They are disjoint and no two have an edge between them. A contact neighborhood contains at least two sites, and an edge neighborhood at least three, since the tree reaches another object. Each neighborhood has an adjacent site outside all neighborhoods. One outside site can serve at most three neighborhoods. Hence

```math
       v\ge 2t+3k+(t+k)/3,\qquad
       d\ge (4t+10k)/3+2,\qquad t+2k\le3d/4 .
```

The last inequality also holds for a single contact, since $`d\ge2`$, or a single monochromatic edge, since $`d\ge4`$, or no object. Thus $`|D|\le7d/12`$ in every forest trace. With bipartite pieces and distance five, the radius-two balls of two or more contacts are disjoint and each has at least three sites, giving $`d\ge2t`$. This bound holds also when $`t\le1`$. The cyclic trace bound uses $`q/2\le d/2`$ at $`p\ge q`$, so now both types of trace have $`|D|\le d/2`$.

For any cut of the entire graph, sum the signed traces over the pieces. Its cut includes every internal crossing just counted. Thus each of the three local constants $`R=3/5,7/12,1/2`$ gives $`|D|\le R d`$ on every global cut. The balanced valuation criterion gives a circular flow of value $`2/(1-R)`$. Equivalently, orient with vertex divergence equal to its sign by integral endpoint matching, and apply the circulation cut test for capacities $`[1,2/(1-R)-1]`$ in that orientation. For the integral flow numbers, these capacities also admit integral currents.

## Unequal sign classes and currents on the wires

One can allow unequal classes in any or all pieces. Fix reference directions on the wires and prescribe real means $`\beta_e`$ with $`|\beta_e|\le a\le1/9`$. At every piece require the sum outward on its contacts to equal five times its signed order. If

```math
                      p\ge (5+3a)q/8+5s/2
```

holds in every piece, there is a distribution of nowhere-zero five-flows, represented by signed integer currents of magnitude one on the wires and one or three internally, whose wire expectations are the prescribed means. In the purely bipartite distance-five case this holds for $`a\le1`$ and $`p\ge(5+3a)q/8`$.

Indeed the required internal signed divergence is five times each site sign minus the incident outward wire current. Its sum is zero on each piece. For a cyclic split the absolute sum of these demands on either shore is at most

```math
                 5d/3+(5/3+a)\min(t,q-t)+10s/3\le3d .
```

Here one uses the shore with fewer contacts; its residual demand is the negative of the other shore's, even with unequal sign classes. For a tree shore the same estimate uses $`t,k`$ instead of the contact minimum and $`s`$. The required inequality $`4d\ge(5+3a)t+10k`$ follows from the tree packing at $`a\le1/9`$, with the cases of at most one object covered directly. For the purely bipartite case $`d\ge2t`$ suffices at $`a\le1`$. Summing over components verifies all cut inequalities.

The undirected transshipment cut criterion gives internal real currents in $`[-3,3]`$ with these divergences. Join the pieces along their prescribed means. On the whole graph allow wire capacity $`[-1,1]`$ and ordinary capacity $`[-3,3]`$. With a fixed orientation, transform each edge current $`u_e`$ to $`(u_e+c_e)/2`$, where $`c_e`$ is one or three according to its capacity. The resulting divergence is integral: the old divergence is odd at each cubic site and the signed sum of its three odd capacities is odd too. The new bounds $`[0,c_e]`$ and all node demands are integral. The integral flow polytope therefore expresses the real current as a convex combination of integer assignments in the transformed variables. Undoing the transformation gives the claimed nonzero odd currents, with divergence divisible by five. Reduction modulo five gives the ordinary five-flows. Means of magnitude one on particular wires are realized exactly in every assignment with positive weight.

The width and distance conditions are sufficient. Proving that a smallest counterexample must admit such pieces, or handling its remaining nonbipartite pieces without these conditions, remains open.
