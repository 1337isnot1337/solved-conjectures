# Cutting along the eleven-edge circuits

**First step for [Gyárfás's five-vertex conjecture](https://doi.org/10.37236/1293), 12 December 2026.** Let $H$ be a minor-minimal projective-plane embedding of face-width six. Label its edges modulo two so that the cycles of sum one are precisely the noncontractible cycles. Then $H$ contains a subdivision of $K_4$ with sum one on **each** of the six branch paths. In particular this holds for every choice of vertex switches.

Thus the obstruction in the [finite reduction](finite.md) cannot be just a subdivision of such a minimal embedding. There is also a restriction on expansion into trees, explained below. The [full proof](PROOF.md) handles the remaining expansions separately.

## A disk routing fact

A grove of a graph in a closed disk is a spanning forest in which every tree meets the set of boundary nodes. Its partition of the boundary records which nodes are in the same tree. A prescribed noncrossing partition is attainable if and only if there are vertex-disjoint connected subgraphs for the parts, each containing just its prescribed boundary nodes, provided every graph component meets the boundary. Indeed we may prune to trees and attach omitted vertices one by one.

We use the following form of [Lam, *Electroid varieties and a compactification of the space of electrical networks*, arXiv v4](https://arxiv.org/pdf/1402.6261v4), Theorems 5.28 and 5.32, Corollary 4.18 and Section 4.7. Give the edges positive conductances. By Theorem 2.13 and Proposition 4.4 we may use an electrically equivalent critical disk network without changing the attainable partitions. In a critical network the medial strands run between the $2n$ positions flanking the $n$ boundary nodes, without self-crossings or repeated crossings of a pair. Denote their matching by $M$. For a partition $P$, draw its noncrossing matching $M_P$ by joining the position just after each node to the position just before its cyclic successor in its part, including singleton parts.

For a matching $A$ put $c_A(I)$ equal to the number of pairs with exactly one end in the circular interval $I$ of positions. The criterion for $P$ is
```math
 c_{M_P}(I)\le c_M(I) \quad\text{for every circular interval } I.
```
Indeed the electroid criterion compares the numbers of pairs internal to each interval, with at least as many for $M_P$ as for $M$. Subtract twice the internal count from the size of the interval. Positivity of the grove weight is precisely existence. We will only need two immediate uses.

If every strand ends opposite its start, every noncrossing partition is attainable. In this case $c_M(I)$ is the smaller of the sizes of the interval and its complement.

Suppose there are twelve boundary leaves labelled cyclically $0$ through $11$. Suppose every six consecutive leaves can be linked by six vertex-disjoint paths to the other six. Then the partition
```math
 \{0,4,8\},\quad\{1,2,3\},\quad\{5,6,7\},\quad\{9,10,11\}
```
is attainable. In fact, on any interval of twelve positions consisting of both positions of six consecutive nodes, one of the given linkages has all twelve matching arcs crossing the cut. Thus $M$ saturates all such intervals, and also every shorter interval since each lies in one of these. A remaining interval of length twelve has $c_M$ at least ten by deleting one endpoint. For the displayed partition such an interval contains the two positions of at least five consecutive nodes. Among them are consecutive nodes of a common peripheral triple, so at least one matching arc is internal and the demand is at most ten. Complements finish the proof.

## Six odd edges suffice

More generally let a connected cellular projective graph have the signing in the theorem, transversal number at least six and exactly six edges of label one. The duals of these six edges form a mod-two cycle, by the facial sums. It is homologically nonzero by its intersection with a noncontractible cycle. In a decomposition into simple dual cycles some cycle is noncontractible. Its crossed edges meet every noncontractible primal cycle, so choosing one endpoint per crossed edge gives a transversal. It therefore uses all six.

Cut along this dual cycle and retain the cut ends as degree-one boundary vertices. They are paired oppositely in the twelve-term boundary order. Every remaining whole edge has label zero. The cut is a disk since the simple dual curve is one-sided. Every component meets the boundary by connectedness before cutting. For any six consecutive leaves, a separator of size at most five from the complementary leaves would give a transversal. Replace any separator leaves by their neighbors. Color the surviving disk components by bits so that those touching one half receive zero and those touching the other receive one. Restoring the cut edges then gives the prescribed labels as differences of endpoint bits, a contradiction. Hence the disjoint paths needed above exist by Menger's theorem.

Prune the four trees of the displayed partition to tripods. The leaves have degree one so the four centers are internal. Restoring the six cut edges joins the four tripods once per pair. This gives the required subdivision, with one odd edge on each path.

## A disk for each pseudoline

The medial description gives a checkerboard arrangement of twelve projective pseudolines, each pair meeting once, with no triple point. Here are the details of the input. [Randby's theorem as stated by Mohar, Theorem 4.3](https://users.fmf.uni-lj.si/mohar/Reprints/1997/BM97_MS47_Mohar_FaceWidth.pdf#page=12) gives 66 edges and connects all such minimal embeddings by star-triangle moves. Start with twelve straight lines in general position. The complement is checkerboard colorable since any closed curve transverse to them has even total crossing parity. Connect opposite black cells at each crossing. The radial graph is the chamber graph. Any noncontractible radial walk crosses each line, so the width is at least six. By the [face-width argument](finite.md) and Randby's edge count this 66-edge example is minimal. In the medial diagram each exchange is the passage of a pseudoline past the opposite crossing of an empty triangle. Its sides use three different pseudolines, and the move preserves the stated arrangement properties.

Fix one line $p$ and cut the surface along it. The other eleven pseudolines give simple arcs in the disk, each pair crossing once. Their ends on the boundary are paired oppositely. The black chambers touching the boundary give eleven different nodes. Indeed a chamber cannot reach two separated open boundary intervals, since on the shorter boundary arc between them some strand changes side exactly once. Successive boundary chambers alternate in color. The disk graph joining the black chambers at interior crossings is a critical network with these eleven arcs as medial strands. It is connected, as one can also see by walking around the white cells, where consecutive black neighbors are joined at a corner. Every noncrossing partition is therefore available.

Label the eleven boundary nodes `abcdefghijk` in cyclic order, using numbers $0$ through $10$ in that order. The missing eleven edges at the crossings on $p$ join nodes at cyclic difference five, since opposite boundary positions are identified and consecutive black intervals are two steps apart. They form one eleven-cycle. Call these edges exterior. All disk cycles are balanced, so disk paths have label the difference of endpoint bits. Each exterior edge completed by a disk path crosses $p$ once. Hence its label is one plus the difference of endpoint bits.

## The boundary calculation

Use disjoint internal paths for the five pairs `aj be cd fi gh`, with `k` a singleton. The following two rows each describe six paths joining the four indicated vertices once per pair. Consecutive letters use the indicated internal pair if available and otherwise an exterior edge. Every path uses an odd number of exterior edges.

| Branches | Paths |
| --- | --- |
| `cegj` | `cdj chg cifke ebg ej gaj` |
| `dehj` | `dch difke dj ebh ej hgaj` |

Consequently neither four-set can be monochromatic, also after rotation or reflection, unless the required subdivision exists. Of the 2,048 binary words, just 44 survive. In 22 there is exactly one exterior edge of label one. The other 22 are the rotations, reversals and complements of `01100110010`. The [standalone checker](check_eleven.py) verifies the path lists and this short enumeration.

For the latter word use the disjoint internal pairs `ab ef hj` and a tripod to `d g k` with internal center `z`. To see these are available, the partitions adding `cg` or adding `dk` separately to those three pairs are both noncrossing. Unspecified nodes are singletons. Choose the three peripheral paths as close as possible to their own boundary intervals. More precisely, for each pair take the two routes in the two linkages and the outermost path in their union next to the boundary interval between that pair. This path lies in both closed disks cut off by the corresponding routes on the side of that interval. To see this, trace the face of the union incident with the open boundary interval and erase any detours. The face cannot go through either route to its other side. All other routes of each linkage avoid its corresponding closed disk since they are disjoint and their ends are outside the interval. Thus the three chosen paths are mutually disjoint and avoid both additional paths. The latter two meet by alternation. Attaching `g` along the `gc` path up to its first meeting with `dk` gives the tripod.

Now use these two lists. A step between `z` and a leaf denotes a tripod arm.

| Branches | Paths |
| --- | --- |
| `bfjz` | `baf bgz bhj fej fkz jdz` |
| `aehz` | `abh afe agz ejh ekz hcidz` |

Again each path uses an odd number of exterior edges. The bits at `bfj` are one and those at `aeh` are zero. Either bit at `z` works.

If there is no totally odd subdivision, each of the twelve pseudolines therefore sees just one odd edge. Each edge belongs to exactly two line lists, those of its two crossing strands. There are exactly six odd edges, and the preceding six-edge argument finishes the proof.

## Scope and checks

Run `python3 results/gyarfas-nearly-bipartite/check_eleven.py` from the repository root. The check is finite. The topological reductions and disk routing arguments are written proofs. This is an author check without external review. The finite check is also [proved in Lean](FORMALIZATION.md).

In the [tree model of the finite reduction](finite.md#lift-before-shortening), one may absorb each attachment path into its inter-tree edge up to the first branch vertex. If all branch vertices in each tree have the same bit in a disk lift, the result applies. Indeed label each edge downstairs by the path between chosen representatives of its two trees. The six paths of a subdivision lift using the unique tree routes, with three contacts joined at their median at each branch. Moving a branch from its representative to that median costs zero by hypothesis. In general distinct medians in a single tree may have different bits. The argument above does not identify them.
