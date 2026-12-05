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

## Two connected cyclic banks after deleting at most 26 times the slack

Suppose in addition that $`p>3r`$ and $`g>4k-2`$, where $`g`$ is the girth. Then both regions can be replaced by **single connected cyclic banks**. At most $`26r`$ vertices in total need to be deleted, and at least $`k-12r`$ paired connectors survive between the two banks.

Write $`H_i`$ for the count of singly touched vertices whose two fixed bits are both $`i`$. Under the assignment used for $`W_i`$, exactly those $`H_i`$ extra sites have majority $`i`$: at a multiply touched site at least two bits are free and both were set to $`1-i`$. Each edge leaving $`W_i`$ has a touched endpoint, and at each touched vertex at most one fixed incidence of bit $`i`$ is available except at the $`H_i`$ sites. Consequently

```math
                  |\delta W_i|\le 2k-D+H_i\le p+3r.
```

The complement of $`W_i`$ contains the cyclic opposite majority shore. Two cyclic components of $`W_i`$ would thus cost at least $`2p>p+3r`$ boundary edges. If $`W_i`$ were a nonempty forest, it would have at most $`p+3r-2`$ vertices. With its at most $`H_i\le2r`$ extra sites the cyclic majority shore would have order at most $`p+5r-2<2p+2r-2=4k-2`$, contrary to the girth. An empty $`W_i`$ gives the same contradiction since the majority shore then has at most $`2r`$ sites. Each region therefore has exactly one cyclic component.

Across both regions together the total physical boundary is at most the number of fixed incidences on touched vertices, namely $`3(2k-D)-2k=4k-3D`$. The two cyclic components already use at least $`2p`$. All other components are trees with total boundary at most $`2r-3D\le2r`$, hence with total order at most $`2r`$. Delete these trees and the two endpoints of every surviving connector incident to one of them. At most $`2r`$ connectors are lost, as each uses a distinct tree boundary incidence. Together with the first removal this costs at most $`26r`$ vertices. What remains consists of exactly the two connected cyclic banks and their surviving paired connectors. When this number of connectors is large, the four-connector restoration alone does not decide their gluing.
