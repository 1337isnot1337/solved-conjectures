# How many sites can lie outside a paired-connector decomposition near a minimum cut

Let a connected simple cubic graph have cyclic edge connectivity $`p\ge3`$. Compare two hybrid five-flow rows with the same prescribed defect set, and let $`k>0`$ be the number of physical edges where their magnitudes differ. On the other edges mark the bit recording whether the current was negated. Complete the bits on the $`k`$ changed-magnitude edges arbitrarily and give each vertex the majority bit of its three edges. Assume that every completion has a cycle on each majority shore. In particular, this holds at girth greater than $`4k-2`$ by the change-graph argument for a fixed defect set. [Magnitude comparison and its equality case](CHANGING-MAGNITUDES-BETWEEN-MINIMUM-FIVE-FLOW-DEFECT-SETS.md#distance-for-a-prescribed-defect-set).

Put $`r=2k-p`$. Then $`r\ge0`$. There is a set of at most $`20r`$ vertices whose deletion leaves the following structure. The untouched sites form two regions $`W_0,W_1`$ with no edge directly between them. There are at least $`k-10r`$ surviving changed edges. Each is a paired connector: its endpoints are adjacent and each endpoint has one neighbor in each of $`W_0,W_1`$. There are no other surviving sites. Each $`W_i`$ has at most $`1+\lfloor r/3\rfloor+8r`$ connected components, independently of $`k`$, girth and bank size. The exceptional set uses only endpoints of changed edges, and all its contacts with the remaining graph lie in $`W_0\cup W_1`$.

Thus a fixed slack $`r`$ bounds the number of exceptional sites and the number of connected parts carrying all the remaining contacts. The number of parallel connections and the sizes of those parts may grow. Existence of two suitable rows with bounded slack at every minimum counterexample remains open.

## Counting the two minority incidences that a cut loses

At a vertex untouched by changed magnitudes the row types and magnitudes agree, so the three fixed bits are constant. These vertices constitute $`W_0,W_1`$ according to their bit. If $`t_v`$ is the number of incident changed edges, put

```math
 D=\sum_{v:t_v\ge2}(t_v-1).
```

There are $`2k-D`$ touched vertices. Write $`H`$ for the number with $`t_v=1`$ whose other two bits agree. Call a changed edge good when at each end $`t_v=1`$ and the two fixed bits differ. Its endpoint majorities always equal its own free bit. Different good edges have disjoint endpoints. If $`b`$ changed edges fail this test, then $`b\le2D+H`$: the vertices with $`t_v\ge2`$ account for at most $`2D`$ changed incidences, and each of the $`H`$ vertices accounts for one more.

For any completed bits let $`I`$ be the number of vertices with a minority incidence, $`J`$ the number of edges minority at both ends, and $`w`$ the width of the majority cut. Every crossing edge has exactly one minority incidence. Every noncrossing edge has zero or two. Thus $`w=I-2J`$. In particular $`p\le w\le 2k`$ by the two cyclic shores.

Give the changed edges independent fair bits. Each of the $`H`$ vertices has no minority with probability one half. Let $`L`$ count fixed-bit edges joining endpoints of good edges. A fixed edge cannot join the two ends of the same good edge by simplicity. On each of these $`L`$ edges the endpoint majorities come from independent bits, so it is minority at both ends with probability one quarter. Taking expectations yields the single budget

```math
                    D+H/2+L/2\le 2k-\mathbb E[w]\le r.                \tag{1}
```

Delete both ends of every bad edge. Also delete both ends of every good edge adjacent via a fixed edge to the endpoint of any other changed edge. At most $`4b`$ good edges can be adjacent to bad endpoints: their at most $`2b`$ vertices have at most $`6b-2b`$ incidences left over after the bad edges are counted. Good-to-good adjacency affects at most $`2L`$ good edges. Thus at most $`5b+2L\le10r`$ changed edges lose endpoints, by (1). No other changed edges touch a deleted site. On every surviving connector endpoint the two fixed bits differ and the two fixed neighbors are untouched sites, one of each bit. This proves the claimed decomposition, including the location of the boundary of the deleted set.

## Counting the connected parts on either side

To bound the number of components of $`W_i`$, give every changed edge bit $`1-i`$. Every good endpoint now has majority $`1-i`$. Thus the majority-$`i`$ shore consists of $`W_i`$ and at most $`2b`$ other vertices. It contains a cyclic component, whose physical boundary has size at least $`p`$ since the opposite shore is also cyclic. Every additional component of this shore requires at least three boundary edges: a tree has order plus two outgoing edges in a cubic graph, and a cyclic component requires at least $`p`$. The total width is at most $`2k=p+r`$, so there are at most $`1+\lfloor r/3\rfloor`$ components before deleting the extra vertices. Removing each such vertex increases the component count by at most two. Since $`b\le2r`$, this proves the bound on $`W_i`$.

For fixed $`r`$ the four neighbors of any surviving connector have only boundedly many possible ordered lists of component labels. Multiplicities of those lists and the interior boundary responses are the remaining data. At zero slack the two regions are each connected and every changed edge is a paired connector, recovering the exact equality structure by the same argument. For $`k=4`$ this exact shape is now [excluded at a smallest counterexample](TWO-BANKS-AND-FOUR-PARALLEL-CONNECTORS-RESTORE-A-FIVE-FLOW.md).

## At slack one every connector is paired

If $`p=2k-1`$, **no vertices need to be deleted**. The graph consists of two connected cyclic banks joined by exactly $`k`$ paired connectors.

For every bit assignment, $`2k-w\le1`$. Therefore no fixed edge can ever carry two minority incidences. Also the changed edges form a matching. Indeed $`D\ge1`$ if two share a vertex; choose its free bits to agree with its fixed bit, or with each other if all are free. This makes that vertex constant, so $`2k-I\ge D+1\ge2`$.

There is a further constraint on the physical rows, valid at every slack. At any site with exactly one changed magnitude, its two fixed sign bits differ. Otherwise negate the second row if needed so its two fixed currents agree with the first row. Conservation determines the third current uniquely at an ordinary site. At a reciprocal site conservation determines the third inverse, hence the current itself. The third magnitude could not change. In particular the quantity $`H`$ in (1) is always zero here.

Every fixed edge at a matched endpoint now joins it to an untouched site. A fixed edge joining different pairs could be doubly minority when the independent pair bits both oppose its bit; a second edge within one pair is excluded by simplicity. Each matched endpoint therefore has one neighbor in each untouched bank. Each bank is its entire majority shore when all pair bits are opposite to the bank bit. The shore is cyclic and has width at most $`p+1`$. Its cyclic component costs at least $`p`$, and any extra component would cost at least three more, so both banks are connected. At distance four this paired structure is [excluded at a smallest counterexample](TWO-BANKS-AND-FOUR-PARALLEL-CONNECTORS-RESTORE-A-FIVE-FLOW.md).

## A forest shore forces a cycle of length at most twice the magnitude distance

For two rows with the same defect set, **every completion has two cyclic shores if $`g>2k`$**. Consequently their different magnitude assignments have Hamming distance at least $`\lceil p/2\rceil`$ on every connected simple cubic graph of girth at least five. This improves the earlier alternative $`p\le2k`$ or $`g\le4k-2`$.

Suppose some completion has a forest shore. Negate the second row if necessary so that the forest has majority bit one. Its order is at most $`2k-2`$ when nonempty, by the cubic forest boundary formula and the width bound. In the graph $`H'`$ of actually different signed currents, every nonisolated vertex has degree at least two by third-current uniqueness. Outside the forest, such a vertex meets a changed magnitude, since an untouched majority-zero site has three zero bits. The total number of nonisolated vertices is at most $`4k-2`$, including for an empty forest. A degree-two site of $`H'`$ necessarily meets a changed magnitude: otherwise either all three currents change sign or all agree. Hence there are at most $`2k`$ degree-two sites.

Assume towards a contradiction that $`g>2k`$. There cannot be two vertex-disjoint cycles in $`H'`$, by its order bound. If each nontrivial component is a cycle, its length is at most $`2k`$ by the degree-two count. Otherwise suppress the degree-two paths of its unique nontrivial component. The resulting connected cubic multigraph $`K`$ has no two vertex-disjoint cycles. A bridge would separate two pieces each containing a cycle, by the degree sum, so it is bridgeless and loopless. Let $`\ell`$ be its shortest cycle length. The vertices outside one shortest cycle form a forest with at most $`\ell-2`$ sites when nonempty, since the cycle has at most $`\ell`$ edges leaving it. If $`\ell\ge5`$, each cycle vertex has a third neighbor outside the cycle and all these neighbors are distinct: a chord or a two-edge detour between cycle sites shortens it using the shorter arc. This contradicts the forest bound. Thus $`\ell\le4`$ and $`|V(K)|\le2\ell-2`$.

At length two the kernel consists of three parallel edges. At length three it is the simple cubic graph on four vertices, $`K_4`$. At length four it is a simple triangle-free cubic graph on six vertices: the three neighbors of one vertex are independent and must each use both remaining vertices. This gives $`K_{3,3}`$. In these three kernels respectively average the lengths of the subdivisions of the two-edge cycles, the triangles and the four-cycles. Every edge has the same multiplicity in the indicated average. With $`s\le2k`$ degree-two sites, the three means are

```math
     \frac{2(3+s)}3,\qquad \frac{6+s}{2},\qquad \frac{4(9+s)}9 .
```

For $`k\ge3`$ each mean is strictly smaller than $`2k+1`$, giving a physical cycle of length at most $`2k`$. For $`k=2`$ also use $`s+|V(K)|\le6`$ in the same three expressions. At $`k=1`$ the order bound already excludes a nonempty simple change graph of minimum degree two. This proves the assertion about completions.

In the original cubic graph of girth at least five, a shortest cycle has one distinct outside neighbor per site by the same shorter-arc argument. The complement cannot be a forest: its width is $`g`$ and it has at least $`g`$ sites. Thus $`p\le g`$. If $`g\le2k`$ this already gives $`p\le2k`$; otherwise every majority shore is cyclic, giving the same bound directly.

## Magnitude distance four forces a reducible six-edge cut

Suppose a smallest counterexample has two distinct magnitude assignments at distance four for the same defect set. Then **its cyclic edge connectivity is six, and it consists of two connected cyclic banks joined by two paired connectors and two direct edges**. The girth and connectivity facts for a smallest counterexample give $`g\ge11`$ and $`p\ge6`$, so every completion has cyclic shores by the preceding argument. At $`p=7,8`$ the zero- and one-slack reductions give four parallel connectors and hence restore an ordinary flow. Only $`p=6`$ remains. Here each untouched region $`W_i`$ is the entire majority-$`i`$ shore when all free bits are $`1-i`$, including at multiply touched sites. Its width is at most eight, and any component in addition to its cyclic component would cost at least three more than six. Both regions are therefore connected and cyclic.

The four changed edges either form a matching, or consist of a two-edge path and two isolated edges. Indeed if $`D\ge2`$, making a multiply touched site constant gives $`8-I\ge3`$. In the path case $`D=1`$, and no edge can ever be doubly minority since $`8-w\le2`$. Each fixed arm therefore meets its corresponding untouched bank. For arms between separate changed components choose their incident free bits opposite to the arm; at the path center choose both path bits that way. An internal extra arm within the three-vertex path would create a short cycle. Absorb the entire path into the bank of its central fixed arm. It is connected to that bank, and its two ends each supply one direct wire to the other. The two isolated pairs supply the other connectors.

In the matching case each endpoint has a fixed arm of each color. A fixed edge between endpoints of different pairs is a link. There is at most one link of each color: assigning all pair bits opposite that color would otherwise give two doubly minority edges, losing four units of width. Two links of opposite colors must have a common pair, since otherwise both could be made doubly minority simultaneously. They cannot join the same two pairs, since that creates a cycle of length at most four. With no links the four-parallel restoration applies.

For one link of color $`i`$, absorb its two pairs into bank $`1-i`$. Each pair attaches there and leaves one direct wire to bank $`i`$ at its endpoint away from the link. For two links write their common pair as $`P`$. Absorb each outer pair into the bank opposite the color of its link. The outer pairs give two direct wires as before. If both links meet the same endpoint of $`P`$, that endpoint still has one contact with each bank, so $`P`$ and the unused pair give two paired connectors. If the links hit different endpoints of $`P`$, each endpoint then has two contacts with one bank. Absorb it into that bank. The result would have three direct wires and one paired connector; assigning that entire connector to either bank gives a cyclic cut of width five. This contradicts $`p=6`$ and completes the reduction.

Both banks in this last configuration are minimum cyclic six-edge shores. The [six-terminal product theorem](TWO-PAIRED-CONNECTORS-AND-TWO-DIRECT-WIRES-RESTORE-A-FIVE-FLOW.md) therefore restores a five-flow on the original graph. Together with the [exclusion of distances one through three](CHANGING-MAGNITUDES-BETWEEN-MINIMUM-FIVE-FLOW-DEFECT-SETS.md#moving-a-minimum-pair-or-exposing-two-nested-six-cuts), this proves that every fixed defect set in a smallest counterexample has magnitude distance at least

```math
             \Delta=\max\{5,\lceil p/2\rceil\}.
```

## An unconditional counting consequence for a smallest counterexample

Let $`n`$ be its order and let $`F_{H_e}(5)`$ be the number of nowhere-zero five-flows after deleting $`e`$ and suppressing its ends. Write $`P_G(1)`$ for the number of proper edge-colorings with four labeled colors. For $`m=n/2-4`$ the following inequality holds even at cyclic edge connectivity six:

```math
 P_G(1)\ \ge\ \frac{2^{n/2}}{8}
        \left(1+\binom{m}{2}\right)\max_{e}F_{H_e}(5)
 \ \ge\ \frac{2^{n/2}}{12n}
        \left(1+\binom{m}{2}\right)\sum_e F_{H_e}(5).
```

Choose any three-edge path with middle edge $`e`$. The exact path count gives $`F_{H_e}(5)/8`$ distinct source magnitude assignments with precisely the two prescribed end defects. [Path count and the two global sign choices](CHANGING-MAGNITUDES-BETWEEN-MINIMUM-FIVE-FLOW-DEFECT-SETS.md#a-packing-bound-using-feasible-magnitude-changes).

In each source at least $`n/2`$ edges have repeated magnitude at both ends: there are $`2n`$ repeated incidences on $`3n/2`$ edges. At most four such edges touch either prescribed defect. On any remaining one, multiplying the current by $`-2`$ converts both ordinary gates to reciprocal gates and switches that magnitude. The operation works simultaneously on any two vertex-disjoint eligible edges. On $`m' \ge m`$ eligible edges their adjacency has maximum degree two. Of the $`\binom{m'}2`$ unordered pairs at most $`m'`$ meet, so the empty choice, single switches and disjoint double switches give at least $`1+\binom m2`$ feasible words within distance two of each source. Balls from distinct sources are disjoint by $`\Delta\ge5`$.

Each feasible word contributes at least $`2^{n/2}`$ proper edge-colorings. In each of its two magnitude classes the degree is one or two at every site. Where the degree is two, the two currents have equal outward signs, so each circuit alternates between sources and sinks and is even. Alternate a separate pair of colors along the components of each class. There are $`n/2`$ path components across the two classes, since every site is a path endpoint once, and different magnitude words give disjoint colorings. This proves the first inequality. Averaging over the $`3n/2`$ possible middle edges gives the second.

More generally one can use all disjoint switches up to radius $`t=\lfloor(\Delta-1)/2\rfloor`$. Each previously chosen edge excludes at most itself and its two neighbors. Thus the factor $`1+\binom m2`$ can be replaced by the sum over $`0\le j\le t`$ of $`\prod_{i=0}^{j-1}\max(0,m-3i)/j!`$. The bound gives a necessary numerical inequality for a minimum counterexample; proving a strict reverse inequality for every candidate graph remains open.

## Two connected cyclic banks after deleting at most 26 times the slack

Suppose in addition that $`p>3r`$ and $`g>4k-2`$, where $`g`$ is the girth. Then both regions can be replaced by **single connected cyclic banks**. At most $`26r`$ vertices in total need to be deleted, and at least $`k-12r`$ paired connectors survive between the two banks.

Write $`H_i`$ for the count of singly touched vertices whose two fixed bits are both $`i`$. Under the assignment used for $`W_i`$, exactly those $`H_i`$ extra sites have majority $`i`$: at a multiply touched site at least two bits are free and both were set to $`1-i`$. Each edge leaving $`W_i`$ has a touched endpoint, and at each touched vertex at most one fixed incidence of bit $`i`$ is available except at the $`H_i`$ sites. Consequently

```math
                  |\delta W_i|\le 2k-D+H_i\le p+3r.
```

The complement of $`W_i`$ contains the cyclic opposite majority shore. Two cyclic components of $`W_i`$ would thus cost at least $`2p>p+3r`$ boundary edges. If $`W_i`$ were a nonempty forest, it would have at most $`p+3r-2`$ vertices. With its at most $`H_i\le2r`$ extra sites the cyclic majority shore would have order at most $`p+5r-2<2p+2r-2=4k-2`$, contrary to the girth. An empty $`W_i`$ gives the same contradiction since the majority shore then has at most $`2r`$ sites. Each region therefore has exactly one cyclic component.

Across both regions together the total physical boundary is at most the number of fixed incidences on touched vertices, namely $`3(2k-D)-2k=4k-3D`$. The two cyclic components already use at least $`2p`$. All other components are trees with total boundary at most $`2r-3D\le2r`$, hence with total order at most $`2r`$. Delete these trees and the two endpoints of every surviving connector incident to one of them. At most $`2r`$ connectors are lost, as each uses a distinct tree boundary incidence. Together with the first removal this costs at most $`26r`$ vertices. What remains consists of exactly the two connected cyclic banks and their surviving paired connectors. When this number of connectors is large, the four-connector restoration alone does not decide their gluing.
