# Every four-sheet decomposition can miss at fixed data

There is a simple 54-vertex cubic graph $`G`$ of cyclic edge-connectivity exactly four with a 2-factor $`F`$, five marked matching edges $`U`$, fixed factor phases and an oriented even subgraph with current $`g`$ containing $`U`$, with the following property. **For every compatible four-sheet decomposition of the specified edge totals, its entire span over $`\mathbb F_5`$ misses all nowhere-zero currents, even after independent constants are added around the factor circuits.** The marks are the odd-circuit join of a quotient spanning tree with a disjoint second spanning tree.

Changing the auxiliary circulation by a single directed seven-cycle, while retaining the factor, marks, marked directions and all phases, gives a successful decomposition on the same graph. The graph also has an ordinary integer four-flow. This strengthens the [obstruction for one chosen decomposition](A-FOUR-SHEET-SPAN-CAN-MISS-EVERY-ORDINARY-FIVE-FLOW.md) to failure under arbitrary exchanges of the four sheets at fixed data.

We use the [four-sheet construction](FOUR-COMPATIBLE-SECTIONS-AND-THEIR-MATCHING-SAFE-SUMS.md). A sheet conserves integer currents, taking one of $`c_e-1,c_e+1`$ on an oriented factor edge of center $`c_e\in\{2,3\}`$, one of $`-1,1`$ on a light matching edge, and either zero or two on a mark oriented with $`g`$. Across four sheets the totals are $`10+2g_e`$ on the factor and $`2g_e`$ on the matching. In particular a factor edge with $`(c_e,g_e)=(3,-1)`$ has value two in every sheet, and one with $`(2,1)`$ has value three in every sheet.

## Four distinct marked sheets forced by conservation

Make two banks, left and right, each with four pentagons numbered $`0,1,2,3`$. Orient every pentagon in position order $`0,1,2,3,4`$. On each left ring, the five outgoing factor edges have

```math
 c=(3,2,3,3,2),\qquad g=(0,0,-1,0,1).
```

On each right ring replace $`c`$ by $`5-c`$ and $`g`$ by $`-g`$. Position three on every ring owns a mark from its right bank to its left bank, joining equal ring numbers. The other matching edges are light. In each bank join position one of ring zero to position one of ring one, and do the same for rings two and three. These two edges have $`g_e=0`$. Join the sockets in positions zero and two of rings zero and one, in the order $`(0,0),(0,2),(1,0),(1,2)`$, to position four of rings $`1,2,3,0`$, respectively. On the left $`g`$ points toward position four, and on the right it points away. Finally join positions $`(2,0),(2,2),(3,0),(3,2)`$ on the left to $`(2,0),(3,0),(2,2),(3,2)`$ on the right, with $`g`$ directed left to right. Together these instructions match every site.

The six left sites in positions zero through two of rings zero and one have four light sockets leading to the four position-four sites. Write $`L_0,\ldots,L_3`$ for their sheet currents, directed toward those sites. On each of the two rings the factor enters this shore with value three and leaves with value two. The middle matching edge is internal. Hence $`\sum_j L_j=2`$ in each sheet, so exactly one is $`-1`$. At positions three and four of left ring $`j`$ the factor enters with two and leaves with three. With $`z_j\in\{0,1\}`$ recording whether that sheet activates the incoming mark, conservation gives

```math
                       L_j=1-2z_j .
```

Here the $`L_j`$ are indexed by the destination ring. Each sheet thus activates one of these four marks. Each mark is active once by its prescribed total. Consequently the four light columns have a unique minus on four different sheets in **every** decomposition.

If the combination has coefficients $`\lambda_i`$ and $`s=\sum_i\lambda_i`$, its values on these eight matching edges require $`\lambda_i\ne0`$ and $`s-2\lambda_i\ne0`$ for every $`i`$. Call such vectors admissible. Up to common scaling there are 32. The set of their projective classes is invariant under permuting the four coordinates.

## Two heptagons exclude the remaining coefficients

Take an outer ring oriented in order $`0,1,2,3,4,5,6`$ and an inner ring oriented in order $`0,1,5,3,2,6,4`$. Join equal labels by spokes, oriented outward from the outer ring toward the inner ring for this description. Spoke zero is marked. On each ring take the successive centers $`(2,3,2,3,2,3,2)`$. In circuit order on the rings and label order on the spokes, set

```math
 g=(0,0,0,-1,-1,-1,-1)\qquad(-1,-1,-1,0,0,0,0)\qquad(-1,0,0,1,0,0,0).
```

The following small exhaustive calculation uses integer conservation. Enumerate the $`2^7`$ possible spoke lists, with zero or $`-2`$ on spoke zero and units on the other six. Keep those summing to zero. Try the four possible incoming values at label zero on each ring. The outgoing value subtracts the spoke at each outer site and adds it at each inner site. Impose the two center endpoints and the forced values when $`(c,g)`$ is $`(3,-1)`$ or $`(2,1)`$. The nine remaining rows are identified by their spoke data and their two initial values.

| Row | Mark | Spokes one through six | Initial outer, inner |
| --- | ---: | --- | --- |
| 0 | 0 | − − + − + + | 1, 3 |
| 1 | 0 | − − + + − + | 1, 3 |
| 2 | 0 | − + − − + + | 1, 3 |
| 3 | 0 | − + + + − − | 3, 3 |
| 4 | 0 | + − + − + − | 3, 1 |
| 5 | 0 | + + − − + − | 3, 1 |
| 6 | −2 | + − + − + + | 1, 3 |
| 7 | −2 | + − + + − + | 1, 3 |
| 8 | −2 | + + − − + + | 1, 3 |

Summing four rows with repetition against the required edge totals leaves just the four multisets below. Normalize $`\lambda_0=1`$, and for each multiset test the 32 admissible projective classes on its rows in the displayed order. Invariance under permuting coordinates accounts for every ordering. First test for a zero on a matching edge. Otherwise test whether a ring visits all five residues, which rules out every constant on that ring.

| Four rows | Matching zero | Outer ring exhausts the field | Inner ring exhausts the field among the rest |
| --- | ---: | ---: | ---: |
| 0, 3, 5, 7 | 28 | 1 | 3 |
| 1, 3, 4, 8 | 28 | 2 | 2 |
| 1, 3, 5, 6 | 22 | 5 | 5 |
| 2, 3, 4, 7 | 28 | 0 | 4 |

## Joining the pieces without freeing a sheet

Swap the heads of the following two pairs of directed factor edges. Pair the fourth outgoing edge of the outer heptagon with the edge from position two to position three on left pentagon zero. Pair the second outgoing edge of the inner heptagon with the corresponding edge on left pentagon one. All four edges have $`(c,g)=(3,-1)`$. Leave their labels on the new edges. Each resulting factor circuit joins one heptagon to one pentagon, or is an untouched pentagon. The matching, centers, parity at every site and conservation of $`g`$ are preserved. In particular the fixed data admit compatible decompositions by the integral four-sheet theorem.

All four new arcs have value two in every sheet. Swapping their heads back therefore recovers a decomposition of each original piece, with the same totals. The matching restrictions from the two banks hold without change. Each former heptagon contributes all its sheet columns to its joined circuit, including the restored arc's column, which occurs on a joining arc. Its full-field obstruction in the table survives any constant on the longer circuit. This proves failure for every decomposition of the joined data and every coefficient vector, including those with zeros.

The [standalone verifier](verify_all_four_sheet_decompositions.py) constructs the physical graph, checks an explicit compatible four-tuple and reproduces both tables. The six untouched pentagons and the two circuits of length twelve give eight quotient vertices. The verifier extends the five marks by two edges to a quotient spanning tree and verifies that its complement is connected, hence contains a disjoint tree. The marks have odd degree precisely at the odd circuits, so are the first tree's unique odd-circuit join. Fundamental-cycle incidence vectors identify all binary cuts of size at most three. There are exactly 54, each a singleton star. The four joining edges separate cyclic pieces, proving cyclic edge-connectivity exactly four.

For a successful change, denote the outer and inner heptagon sites by $`O_i,I_i`$. Add one directed unit to $`g`$ around the physical circuit

```math
              O_1,O_2,I_2,I_6,I_4,I_0,I_1,O_1 .
```

This toggles the support on just these seven edges and again yields values in $`\{0,1,-1\}`$. It avoids every mark. The verifier gives four compatible integer sheets for the new total, checks their conservation on all 54 vertices, and checks a matching-safe combination plus factor constants on all 81 edges. It also finds a proper three-edge-coloring. Orienting the circuits of colors one and two with unit magnitude and those of colors one and three with magnitude two gives an ordinary integer four-flow. The directed-cycle update restores the flow while keeping every exceptional matching edge in place.

## A linear number of auxiliary edge values can have to change

For $`n\ge2`$ take $`n`$ copies of the 54-vertex graph in cyclic order. In the two untouched left pentagons numbered two and three select the directed edge from position two to position three. For each of the two types send the tail in copy $`i`$ to the corresponding head in copy $`i+1`$ instead, with indices modulo $`n`$. Both edge types retain $`(c,g)=(3,-1)`$. This makes two long factor circuits. Marks are unchanged. In each original quotient the marked components of these two pentagons are disjoint, each consisting only of that pentagon and its right-hand marked partner. Identifying the vertices of each type across copies therefore preserves the marked forest. The unions of the first quotient trees across copies and of the disjoint second trees are each connected. Trim the first union to a tree containing the marked forest and choose a tree in the second. The mark-degree parity agrees with the parity of each joined circuit, so the marks are again the prescribed tree join.

Each cut-open copy is connected and bridgeless. A disconnection or a bridge after deleting the two selected edges would give a cut of width at most three in the original host. Its only such cuts are singleton stars, and the two deleted edges are nonincident. A cut of width at most three can thus split at most one copy internally. If none splits, the doubled links around the cycle of copies force width at least four. If one splits, all intact copies must be on the same side, since any change of side along their remaining path costs two more edges. The shore inside the split copy then owns at most one socket, because the internal cut already costs at least two. Restoring the two old edges gives a cut there of width at most three. The complementary shore contains at least three distinct socket owners, so the shore in question is a singleton. A whole copy supplies a cyclic cut of width four. This proves cyclic edge-connectivity exactly four for every order $`54n`$.

Fix these factors, marks and phases. Consider any other auxiliary current $`g'`$ for which **some** compatible tuple, linear combination and choice of factor constants give a nowhere-zero flow. Every copy must meet an edge on which $`g'\ne g`$. Otherwise every incident joining arc of that copy still has fixed sheet value two, and restoring its two selected pentagon edges gives the forbidden local decomposition. Constants on the longer circuits restrict to valid constants on the restored rings.

Count each changed internal edge at its own copy and each changed joining edge with weight one half at each end. If no joining edge changes at a copy, the nonzero part of the integral circulation $`g'-g`$ there contains a directed cycle after orienting each changed edge in the direction of its difference. This costs at least four internal edges, since a triangle in the original cubic graph would have a nonsingleton cut of width three. If a joining edge changes, conservation forces both an incoming and an outgoing difference. Decomposing the internal differences into directed paths and cycles gives a path between two distinct sockets, since each socket has just one joining edge. The six distances between the four sockets in the cut-open copy are 3, 3, 4, 4, 5 and 5, as the verifier checks. The path and the two half-weights again cost at least four.

Thus at least $`4n`$ physical edge values must change. Conversely add the successful directed seven-cycle in each copy. It misses the two joining edge types. The same successful tuple and factor shifts on all copies fit together using just $`7n`$ changed values. The minimum repair support grows linearly in the physical graph order, even though a single exchange may use a long cycle.
