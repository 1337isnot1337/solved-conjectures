# Five vertices suffice for nearly bipartite graphs

**Theorem.** Let $G$ be a finite simple graph in which every set of $2t$ vertices contains $t$ independent vertices, for every nonnegative integer $t$. There is a set of at most five vertices whose deletion makes $G$ bipartite.

This is the assertion of [Gyárfás, *Fruit Salad*, Conjecture 1, p. 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf#page=2). The [sharpness argument](#sharpness) uses a modification of his grid example. The proof below uses a finite computation. See the [source and check record](AUDIT.md).

The key issue is the difference between controlling **cycles** and controlling **paths**. Contracting a tree does not affect which cycles wind around the surface. It can change the parity of a path that ends at a branch of the tree. We record where those parities change, along twelve circuits. A disk calculation leaves just one possible pattern on a circuit with a change. Describing the very same graph by a different set of contracted trees forces that pattern to run backwards and gives a contradiction.

## Reduction

All labels and bit differences are modulo two. Call an edge or path odd if its label sum is one. A totally odd subdivision of $K_4$ requires each of its six branch paths to be odd. Write $\tau$ for the minimum number of vertices meeting every odd cycle.

Initially label all edges one. The hypothesis excludes two vertex-disjoint odd cycles by applying it to their union. It also excludes a totally odd subdivision. Indeed, if the six paths have lengths $2m_e+1$, there are $4+2\sum_e m_e$ vertices. Selecting $r$ branch vertices for an independent set gives at most
```math
  r+\sum_e m_e-\binom r2 \ \le\ 1+\sum_e m_e
```
vertices, since a path with both ends selected loses at least one internal selection. A length-one path already forbids that choice of ends.

Suppose $\tau\ge6$. By the [projective subgraph reduction](core.md) we obtain a signed graph embedded in the projective plane, still with $\tau\ge6$ and no totally odd subdivision, in which odd cycles are exactly the noncontractible cycles. Call this the homology rule. We prove that no such signed embedding exists.

## The minimal embedding and its trees

Among all counterexamples to this last assertion take $D$ with the fewest edges, omitting isolated vertices. The component with a noncontractible cycle suffices, since two disjoint noncontractible cycles cannot occur. It is cellular, as cutting along its one-sided cycle leaves a disk subdivided by a graph attached to the boundary. A negative loop or negative digon would give a transversal of size at most two. Positive loops and duplicate equally labelled edges can be dropped. We can prune leaves and suppress degree-two vertices, using the sum on the suppressed path. These operations preserve the transversal number and any forbidden subdivision in the smaller graph lifts. Thus $D$ is simple with minimum degree at least three.

By the [face-width and minor argument](finite.md), $D$ has a surface minor $H$ minor-minimal at face-width six. It has 66 edges. Use a model consisting of a tree for each vertex and one edge per edge of $H$. A transversal in this model projects to a transversal in $H$, by lifting any noncontractible cycle avoiding the projection. The model therefore still has transversal number at least six. By minimality it uses all edges of $D$. Write $F$ for its tree edges. Contracting $F$ gives $H$. In what follows the edges outside $F$ keep their individual labels from $D$.

**Every edge in $F$ is odd.** Contracting a zero-labelled tree edge preserves the homology rule, still leaves the model of $H$, and cannot introduce a totally odd subdivision. At a contracted vertex of such a subdivision at most three edge ends are in use. Two are joined through the contracted tree, or three are joined at their median. Restoring a zero-labelled edge changes none of the path sums. This contradicts minimality. This reasoning applies to any choice of the model.

Use the [checkerboard description](eleven.md#a-disk-for-each-pseudoline) of $H$ by twelve projective pseudolines meeting once per pair. A black chamber represents a tree. The chamber is a disk with each bounding pseudoline occurring only once. For instance on the sphere the sides relative to the other lines change one at a time on a given line. Between antipodal points each of the other lines is crossed just once, so the same chamber cannot occur on two separated segments of that line. Cutting on the line also gives the distinctness argument in the linked proof. Its corners give the external edge ends in their cyclic order. An edge $x$ of the tree separates these ends into two intervals, each of size at least two, by the embedding and the minimum degree. It gives two gaps between corners, on distinct nonadjacent sides of the chamber. Call their pseudolines $p,q$. Equivalently, contracting the other tree edges splits this chamber in two at $x$. A transverse arc through $x$ joins the two gaps. We call this a split on $p$ and on $q$. All these transverse arcs can be recorded simultaneously in each chamber. Take a small disk neighborhood of its tree, including the external half-edges up to its boundary. Disjoint short transverse arcs in that disk separate the incident leaves exactly as the corresponding tree edges do.

## Exchanging a split with a crossing

Let $C$ be the crossing of $p$ and $q$, writing $C$ also for its edge. The two sides containing the split are in one sector of the pair $p,q$. In that sector follow the two boundary arcs from the gaps to the common corner $C$. To specify them without ambiguity, lift the chamber to the sphere. Two lifted pseudolines cut the sphere into four disks, each bounded by semicircles between their two crossings. Either corner of the disk containing the chamber can be used. The little joining arc through $x$ and the two chosen boundary arcs bound a disk in this sector. Call the chosen arcs $P,Q$. Each other line crosses each at most once, and crosses both or neither by parity on that disk. Say $m$ other lines cross them. The other choice of corner uses the complementary set of $10-m$ lines.

The crucial claim is that $m$ is even and $C$ has label one. To see this, contract all of $F$ except $x$. In the medial picture, make a crossing at $x$ by bringing the two sides together through the chamber. More explicitly, there are four half-strands there, the ends of $P,Q$ and of their complementary arcs $P',Q'$ on $p,q$. The two ends belonging to $P,Q$ are consecutive, as are the ends belonging to $P',Q'$. The sectors between these two pairs are black, corresponding to the two sides of the tree edge. The straight continuations pair $P$ with $Q'$ and $Q$ with $P'$. The choice of the sector lift means that $P,Q$ approach $C$ in consecutive positions too.

At $C$ smooth the crossing by also joining $P$ to $Q'$ and $Q$ to $P'$. This gives two new simple projective pseudolines, one made of $P,Q'$ and one of $Q,P'$. Their constituent arcs have disjoint interiors, since the old lines met only at $C$. Each replaces one arc by the other across the disk just described, so it retains the nontrivial homology class. They meet just at $x$. Each other line still meets each of them exactly once because it met both chosen arcs or neither. The other ten lines have not changed. Thus the resulting black graph has face-width at least six, by the same radial crossing argument as for $H$.

The sector at $C$ between $P$ and $Q$ is black for even $m$ and white for odd $m$, since the chamber at the split is black and each intervening crossing reverses the adjacent color. Our smoothing pairs along the two sectors of the **other** color. Pairing along black sectors keeps the two black cells separate, deleting the graph edge. Pairing along white sectors joins the black cells, contracting it. If $m$ were odd, deleting $C$ from $D$ would consequently leave a model of width six after contracting the other tree edges. This contradicts minimality. For even $m$ the same contradiction follows by contracting $C$ if its label is zero. This proves the claim.

In particular the even case provides a second model in the **same** $D$, with tree edges
```math
 F'=(F\setminus\{x\})\cup\{C\}.
```
Indeed $C$ joined distinct original trees, so these edges form a forest. The resulting 66-edge embedding is minimal by the edge count. We do not use contraction of an odd edge to lift signed paths. We only change which tree model is used to analyze $D$.

## Finishing the proof

For any pseudoline with a split, the [disk calculation](splits.md) proves the following restriction, using only the preceding exchange claim and absence of a totally odd subdivision.

* There is exactly one split on that line. In one direction from the split to its partner crossing $C$ there are exactly two intervening crossings.
* The first intervening edge from the split is odd, the second is even. The only other odd crossing edge on the line is $C$.

Suppose $x$ is a tree edge. Apply this restriction to both of its lines. The two arcs with two intervening crossings are paired arcs $P,Q$ of the exchange, since the complementary arcs have eight. Change to the second model. The only split on either new line is the former $C$. To see this directly, the other split marks on the medial diagram lie on unchanged strands, since $p$ and $q$ had no other marks. In the transverse-arc picture the operations are local, leaving every arc away from the two surgery disks in place. Smoothing at $C$ introduces one mark on each new strand there, and crossing at $x$ removes the two marks there. In the new model the two-crossing arcs now run **from $C$ toward $x$**. Their first edge is the former second edge, which is even. This contradicts the same restriction applied to the second model.

Hence there are no tree edges. But the [eleven-edge circuits theorem](eleven.md) excludes a counterexample on $H$ itself. This proves the theorem.

## Sharpness

Use the five-by-five grid idea of [Gyárfás, Section 3.5](https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf#page=7) with a modification. Index rows and columns by 1 through 5. **Subdivide all 40 grid edges once**, in both directions. Add the five unsubdivided edges joining $(1,j)$ to $(5,6-j)$.

This graph is nearly bipartite. The five added edges run across the reversing seam of a Möbius band. Any cycle uses the ordinary grid edges in whole two-edge paths, so an odd cycle crosses the seam an odd number of times. Such a cycle is one-sided, and two such cycles cannot be disjoint, as is also clear by capping the band to a projective plane. Moreover the branch vertices of a subdivision must be original grid vertices if their degree is at least three. Every odd path between them needs a seam edge. There are only five, so six edge-disjoint odd branch paths are impossible. Now apply [Gyárfás’s Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf#page=2).

Five vertices suffice, by deleting the first row's five original vertices. After any four deletions some entire horizontal subdivided row $r$ survives. For each $j$, go from $(r,j)$ up column $j$ to row 1, across the seam to row 5, then up column $6-j$ to row $r$. These five walks have disjoint interiors off the row. At least one survives. Close it along the even horizontal path in the row, using a trivial path for $j=3$. The resulting cycle is odd. This proves that five is best possible.

### Why the subdivision convention matters

The account cited above says to subdivide horizontal edges. Under the reading that each such edge alone receives one new vertex, the following sets violate the independent-set condition. We give both coordinate conventions. This concerns only the stated construction.

In either case the selected vertices first decompose into paths alternating between original and inserted vertices, starting and ending at original vertices. A path with $a$ inserted vertices has a unique independent set of size $a+1$, consisting of all its original vertices. Call a path full if all these vertices are chosen. Otherwise it contributes at most $a$, attainable by taking its inserted vertices. A single original vertex also counts as a path.

* **Second coordinate varies horizontally.** Take all 25 original vertices. Take every inserted vertex except the one in the first gap in each of rows 1 through 4 and the one in the second gap in row 5. There are 40 vertices, split into two paths in each row. Each pair of successive rows, including rows 5 and 1 via the reversing matching, has a matching between the two paths of one row and the two of the other. Thus at most two of those four paths are full. Five full paths would force equality for each pair of rows and hence one full path per row. In rows 1 through 4 the choices must alternate between column 1 and columns 2 through 5. Row 4 cannot take columns 2 through 5 since they meet both choices in row 5. Hence row 4 takes column 1 and row 1 takes columns 2 through 5. Row 5 must then take columns 3 through 5, conflicting with row 1 across the seam. So at most four paths are full and the independence number is at most $15+4=19$. Taking both paths in rows 1 and 3 full and inserted vertices elsewhere attains 19.
* **First coordinate varies horizontally.** Keep the three paths with fixed second coordinate 2, 3 or 4 and omit the inserted vertex between $(1,3)$ and $(2,3)$. There are 26 vertices on four paths. The two outer paths are joined by a seam edge, the two middle pieces are joined by another seam edge and each middle piece has an edge to both outer paths. At most one path is full. Thus the independence number is $11+1=12$, attained by filling one path and choosing inserted vertices elsewhere.

The corrected construction above uses both directions throughout.
