# Four exterior edges control any low-rank set of failed traces

Let $`G`$ be a globally vertex-minimum four-edge-connected counterexample to the three-flow conjecture, and let $`S`$ be a proper shore with at least three vertices. Divide its physical boundary edges into $`t`$ nonempty groups. One can take each port owner as a group, or use one group per physical edge. For an exterior flow let its trace on the groups be the vector of their current sums in $`\mathbb F_3`$, all with the same outward convention. Let $`r`$ be the rank of the traces of exterior flows that fail to extend across $`S`$. At this minimum every exterior flow fails. The result also holds with $`r`$ computed from any larger set of balanced vectors containing the failed traces.

**At most four physical exterior edges can be deleted so that every remaining exterior component meets at most $`2r+1`$ of the groups.** Here each group is represented by a terminal collecting exactly its boundary edges. If the ordinary exterior $`G-S`$ is connected, $`t\le5(2r+1)`$. If $`G-S`$ is three-edge-connected, then

```math
t\le\max(6,2r+3).
```

These bounds apply to every shore independently of its internal structure and its order. In particular, for a connected exterior with arbitrarily many distinct port owners, the actual exterior demands must span an unbounded space. A fixed-rank tensor supported on a few demand vectors can be tested by this reduction. It remains open whether a minimum counterexample must contain a shore with sufficiently low rank.

## Turning failed traces into terminal groups of bounded size

Take an $`r`$-row basis for the failed trace span. Label each of the $`t`$ groups by its column in $`\mathbb F_3^r`$. These labels sum to zero. Partition them into disjoint minimal nonempty zero-sum lists by repeatedly removing such a list. Every block has at most $`2r+1`$ groups by Olson's value for the Davenport constant of an elementary abelian group. Zero labels form singleton blocks. [Davenport constant and group algebras](https://www.impan.pl/shop/en/publication/transaction/download/product/87201#page=3).

For completeness, the group algebra over $`\mathbb F_3`$ has generators $`y_i=X^{e_i}-1`$ with $`y_i^3=0`$. Products of $`2r+1`$ elements having zero constant term in these generators vanish by total degree. For any $`2r+1`$ labels $`g_j`$ apply this to the factors $`1-X^{g_j}`$. In the group basis the coefficient of the identity in the expanded product would be one if no nonempty sublist summed to zero. A minimal zero-sum list thus has size at most $`2r+1`$, since removing any one term leaves a zero-sum-free list. The earlier [tree replacement for tight layers](TREE-REPLACEMENTS-FOR-TIGHT-TERNARY-LAYERS.md#a-lower-bound-for-arbitrary-interface-size) uses this bound for two prescribed exterior banks and a bypass.

Form a network $`J`$ from $`G-S`$ by attaching its boundary edges to one new terminal per zero-sum block. The sum of every failed trace vanishes separately on each block. Suppose some binary partition of these terminals has minimum cut at least three. Replace all of $`S`$ by two vertices, distribute the physical boundary edges according to the partition, and add an edge joining the new vertices. A cut splitting them has at least the three exterior links and their new edge. A cut keeping them on the same side is an old cut of the same width. The graph is therefore four-edge-connected, and it is smaller because $`|S|\ge3`$. A three-flow of the replacement forces a nonzero total on the selected blocks and so its exterior trace extends to $`G`$. This contradicts failure. This argument also gives a reduction for any input with such a partition: every three-flow of its replacement lifts.

Every terminal partition of $`J`$ must consequently have minimum cut at most two. The [four-edge terminal separation theorem](FOUR-EXTERIOR-EDGES-SEPARATE-THE-UNCOVERED-TRIANGLE-COMPONENTS.md#a-four-edge-separation-certificate) deletes at most four physical edges and separates all blocks. In the network before merging groups into blocks, each remaining component therefore meets at most $`2r+1`$ groups. If $`G-S`$ is connected then $`J`$ is connected, and six distinct blocks could be paired on a spanning tree by three edge-disjoint paths. Giving the two ends of each pair opposite sides would contradict the cut bound. Thus at most five blocks occur.

## A three-edge-connected exterior

In this case every partition placing at least three groups on each side has minimum cut at least three in the exterior network. A cut splitting the ordinary exterior pays at least three internal edges. A cut keeping the ordinary exterior intact pays at least one boundary edge for every group placed on the opposite side. This remains true after merging groups within each zero-sum block. Hence no union of blocks can have at least three groups on both sides.

If a block has at least three groups, its complement must have at most two. Its size bound gives $`t\le2r+3`$. If every block has size at most two and $`t\ge7`$, successively take blocks until their union first has size at least three. It has at most four groups and leaves at least three in the complement, a contradiction. This proves the bound. For $`t\ge7`$ it implies $`r\ge\lceil(t-3)/2\rceil`$. With one group per boundary edge, each column is nonzero whenever a failed trace exists, because the actual socket currents are nonzero. In that case any proper zero-sum sublist whose complement has at least three entries must have exactly two entries. If there is one such opposite pair and $`t\ge7`$, its complement is a minimal zero-sum list: a second disjoint opposite pair would leave at least three groups beyond their four-element union. If there is no such pair, the entire list is minimal.

## The same bound at each node of the exterior cactus

Fix any nonempty set $`Q`$ of ordinary exterior vertices such that every cut of $`G-S`$ splitting $`Q`$ has width at least three. The condition is vacuous for a singleton. Let $`k`$ count port groups having at least one boundary edge incident to $`Q`$. Then

```math
k\le\max(6,2r+3)
```

regardless of the connectivity of the remaining exterior. To see this, take the labels of these $`k`$ groups and append one auxiliary label equal to minus their sum. Partition this augmented list into minimal zero-sum blocks. Its auxiliary block contains at most $`2r`$ real labels. Suppose $`k\ge\max(7,2r+4)`$. If any other block contains at least three labels, select that block. It leaves at least three real groups incident to $`Q`$, since its size is at most $`2r+1`$. Otherwise at least four real labels lie outside the auxiliary block. Select blocks there until their total size first reaches three. This selects three or four groups, again leaving at least three. In either case the selected groups have zero total in every failed trace.

Give the selected groups to one replacement vertex and all other groups to the other. Any cut separating the two vertices either splits $`Q`$, paying three ordinary exterior edges, or keeps $`Q`$ intact, paying at least three physical boundary edges incident to it. The added edge gives four-edge connectivity and forces an extendible trace, a contradiction.

Within each connected component of $`G-S`$, the maximal sets $`Q`$ are the equivalence classes for three edge-disjoint paths between vertex pairs. Any cut of width at most two leaves every class intact. After contracting the classes and deleting loops, distinct quotient vertices are still separable by a cut of width at most two. The quotient is a cactus: if an edge lay on two distinct cycles, their union would contain three edge-disjoint paths between two distinct vertices. Thus when all ports are taken individually, every node of this canonical cactus is incident to at most $`\max(6,2r+3)`$ boundary edges of the bank, including at arbitrary cyclic connectivity and order of the original graph.
