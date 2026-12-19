# Coupling the three incident triangles at five anchors

[Conway problem, #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Reproduction](check_five_anchors.py) · [Prior work and limits](five_anchor_sources.md)

**Partial result, 12 December 2026.** A nineteen-term inequality on induced eleven-vertex counts excludes the sample vector `gr0v`. It holds without symmetry, grid, prism, lattice, or rank hypotheses. This leaves the unrestricted question open. All scores in the proof below were checked with integers.

## The inequality

For a graph $H$ on eleven vertices let $N(H)$ count induced vertex subsets of this isomorphism type. Number the types as in the [induced-count project](https://github.com/1337isnot1337/solved-conjectures/tree/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags), starting at zero for the empty graph. Write $N_i$ for such a count. For convenience $S(I)$ denotes the sum of $N_i$ over indices in the list $I$. To specify each $H$ **independently of the numbering**, the [certificate, table `TERMS`](check_five_anchors.py) gives its complete lower-triangle code. Read the integer as a string of 55 bits in row order below the diagonal, most significant bit first, including initial zeros.

Define the lists

```math
\begin{aligned}
I={}&(482769,496591,507760,508152,508227,508411,510147,\\[2pt]
&\quad511288,511476,511973,512107,512134,512558),\\[2pt]
J={}&(507427,512162),\\[2pt]
K={}&(474578,506231,507422,508327).
\end{aligned}
```

Then every strongly regular graph with parameters $`(99,14,1,2)`$ satisfies

```math
S(I)+2S(J)-S(K)\ge0.
```

The sample counts are printed in the last column of the certificate. They give $`718+16-843=-109`$.

## Why the local test applies

Fix a vertex $o$. Its neighbors induce a matching, the seven axes of the rooted graph. Take two complete axes and a single end of a third one. Call the resulting unordered set of five neighbors $Y$. There are $`99\binom72\cdot10=20790`$ choices of $`(o,Y)`$. There are exactly eight nonedges in $Y$. Each has precisely one common neighbor other than $o$. These eight vertices are distinct and lie outside the closed neighborhood of $o$, since every nonneighbor of $o$ has exactly two common neighbors with $o$. Label them by their two neighbors in $Y$.

This is a subset of the twelve sites in the common exterior of the other four triangles through $o$. Its split uses membership in all three selected triangle exteriors. Four labels use the first and second axes. Two use the first and third and two use the second and third. We keep both kinds of edges within a cell, including an edge between the two sites involving the same single end.

Retain $o,Y$ and any five of the eight outer labels. This gives 56 eleven-sets per choice. Conversely take an eleven-set with a distinguished center having five neighbors inducing a matching of two edges and one isolate. Require the other five sites to have distinct two-element nonedge labels among these neighbors. Then the choice $`(o,Y)`$ and selected labels are uniquely recovered. In particular an eleven-set contributes with a multiplicity equal to its number of qualifying centers of the prescribed rooted type.

To compute its rooted type, label $Y$ in any order putting the two edges at positions $0,1$ and $2,3$. The eight nonedge labels are numbered lexicographically, then their 28 pairs are also numbered lexicographically. Record the five selected labels and the present edges among them as two bit masks, least significant bit for position zero. This records the entire rooted graph. All eight orders for $Y$ give the orbit under relabeling.

For each term take the graph and center given in the certificate. Give its rooted type weight equal to the **sign** of the term, with zero weight for all other rooted types. The check enumerates all possible centers in each of the nineteen graphs. Different rows have disjoint sets of rooted types, so their underlying graphs are distinct. Only the two rows in $J$ have two centers of the chosen type, all others have one. A matching rooted type in any graph necessarily gives the specified unrooted graph. Thus summing the weights over all choices and their 56 label subsets gives exactly the left side of the inequality.

## Exhausting one choice

Start with the fixed edges at $o$, in $Y$, and from each of the eight labels to its two anchors. Only the 28 pairs of labels remain undecided. The recursion visits each increasing sequence of added pairs once, including the empty sequence. At an insertion of $xy$ it maintains

```math
|N(a)\cap N(b)|+A_{ab}\le 2 \qquad(a\ne b)
```

inside the fourteen-site graph. The common-neighbor number of $x,y$ must be at most one before insertion. The other increases are by one at $x$ paired with an old neighbor of $y$, and symmetrically at $y$. The inequality is monotone under deletion, so no valid induced graph is lost. No quotient by symmetries, minimum degree assumption, or completion test is needed.

At every visited graph sum the weights of the 56 views, skipping zero weights. Running the [standard-library certificate](check_five_anchors.py) gives the following counts of **labeled** graphs.

| Score | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Frequency | 30646 | 11480 | 3376 | 1096 | 328 | 120 | 68 | 8 |

All 47,122 values are nonnegative. This proves the inequality by the counting argument. The proof uses only the local matching and common-neighbor properties, so it applies as well to other orders with the same adjacent and nonadjacent codegrees whenever three axes can be chosen.

## Reproduction

From the repository root run

```sh
python3 research/conway-99-triangle/check_five_anchors.py
```

The checker needs no file input. Each row contains the zero-based catalogue index, complete graph code, zero-based center, signed coefficient and sample count. The sample is used only for the final arithmetic check. See [the data provenance, control and correction](five_anchor_sources.md).
