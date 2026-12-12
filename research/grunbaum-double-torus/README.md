# Grünbaum colorings on the double torus

[Issue #1342](https://github.com/1337isnot1337/solved-conjectures/issues/1342) · Research in progress · 12 December 2026

Does every finite simplicial triangulation of the closed orientable surface of genus two admit an edge coloring with three colors in which every triangle has all three colors? Here and below, “triangle” in a coloring rule means a triangular **face**. In the dual, the question asks for a proper three-edge-coloring of every cubic graph with a polyhedral embedding on that surface.

This is the remaining surface in the orientable classification. See the [source and status check](SOURCES.md). A counterexample needs both a simplicial surface and a proof that **all** colorings fail. In particular a failure of four-vertex-colorability is insufficient, since edge colors can have nonzero periods around handles.

## Even simple triangulations

Two [new reductions](WIDTH-AUDIT.md) apply when every degree is even. An uncolorable double torus has either a nonseparating cycle of length at most four or a cycle of length at most nine separating the handles. If a square separates the handles, a nonseparating cycle of length at most four is necessary. See the [double-cover proof and general width bound](HEIGHTS.md), its [checker](check_heights.py) and the [square proof](SQUARE-PARITY.md). The low-width cases remain open.

## Even triangulations allowing parallel edges

[An 18-triangle example and minimum proof](EVEN.md) answer the representativity-two question of Kotrbčík et al. on this surface. A [verifier](check_even.py) checks the seven oriented cycles, two Petersen subgraphs after closing the cut, all perfect matchings, and all orientable Petersen rotations up to reversal. This answers a separate question. The example contains essential digons and fails the simplicity hypothesis above.

## Short separating cycles and the one-edge construction

The [two pentagon constructions](PENTAGON.md) and [small-cut argument](CLOSURES.md) give an equivalence. A counterexample with a cycle of length at most five separating the handles exists exactly when the toroidal one-edge alternative of Ulrigg’s §5 works. Both reduce to the A,D patch below.

A [bounded search](SEARCH.md) using published graph lists excludes every starting snark Y of order at most 32 in this construction. Any genus-two obstruction with a separating quadrilateral must have at least 52 triangles. The pentagon reduction can change the order.

## The planar alternative is excluded

[Two contracted edges in the plane](ANNULUS.md) proves that a bridgeless cubic graph is three-edge-colorable if contracting two independent edges gives a simple planar graph. This rules out the second of the two genus-two alternatives in Ulrigg’s §5. The toroidal alternative and the general case remain open.

## Two nonseparating triangular seams

[A cylinder test](CYLINDER.md) reduces one family to an exact six-word condition at two holes in a torus. It includes an explicit 16-triangle cylinder and a verifier.

## Shortest separating cycles

[Boundary folding](FOLDING.md) shows that on either side of a shortest separating cycle of length at least five, any designated pair of rim edges can be colored differently. At length five only two support conflicts remain. At length six this rules out [one symmetry of the supports](INVOLUTION.md) by a finite check.

## Separating quadrilaterals

Here is a reduction of this case to one precise extension problem on the torus. It does not settle genus two. The argument is a draft, including a use of the classification of uncolorable toroidal cubic graphs. A [second reduction](FIVE.md) gives ten possible conflicts at a separating pentagon and a homology test for both lengths.

A patch is a finite simplicial triangulation of a torus with one open disk removed and with a simple boundary of four edges. Record the boundary colors in order, ignoring global renamings but keeping the positions. Use these names.

| Type | Word | Pairs of equal positions |
| --- | --- | --- |
| D | 1111 | all |
| A | 1212 | opposite |
| B | 1122 | first two, last two |
| C | 1221 | first and last, middle two |

They exhaust the possibilities. Identify colors with the three nonzero elements of the Klein four-group. Summing around all triangles cancels the interior edges, so the boundary sum is zero. On four edges this forces every multiplicity to be even. Write the **support** for the set of realized types.

**Claim.** A genus-two counterexample with a separating four-cycle that cuts off a handle on each side exists if and only if some patch has support exactly A,D. The patch may have edges connecting opposite boundary vertices.

1. Two patches obtained by cutting such a surface have disjoint supports exactly when the surface is uncolorable. A common type gives identical boundary colors after one global permutation. Use the same positions on both sides.
2. Every patch admits both diagonal tests. Fill the quadrilateral with two triangles along a chosen diagonal. A coloring extends precisely when the two edges of the first triangle on the rim have distinct colors. The other two rim edges then have distinct colors with the same sum. The two tests require the support to meet both A,B and A,C. If a diagonal was already present, the capped map has a doubled edge. The [one-pair lemma](ONE-PAIR.md) handles that case.
3. Capping instead by a new vertex joined to all four corners gives a simple torus triangulation, hence a coloring by the torus theorem. A cannot occur around the cap. With boundary colors x,y,x,y, successive partial sums, starting at zero, visit all four group elements. The four spoke colors would be a translate of these, including zero. Thus the support meets B,C,D.
4. Every support has at least two elements. For D, take its boundary color and another. For two pairs, take the two colors used. In the cubic dual with a dangling edge at each boundary position, their union consists of cycles and two paths ending at the four positions. Interchanging the two colors on one path changes the equality pattern. For two pairs, flipping equal ends gives D and flipping unequal ends changes the pairing.
5. Two disjoint supports therefore have size two each. The one omitting A must contain both B and C by step 2. Its complement is exactly A,D.
6. Conversely, [the explicit patch](check_patch.py) has support B,C and neither boundary diagonal. Glue it by any orientation-reversing boundary identification to a patch of type A,D, using disjoint interior vertices. There is no duplicate edge off the seam and no shared triangular face, since every triple of rim vertices contains a diagonal. The links at rim vertices are obtained by joining two intervals at both ends. Euler characteristic adds to minus two, and the result is orientable and connected. The two supports stay disjoint under either orientation and every choice of starting edge.

The small B,C patch is supplied to make the argument reproducible. Ulrigg already gives an interface with the requisite exclusion using a 20-vertex snark. No novelty is claimed for that part. From this directory run `python3 check_patch.py`. It checks oriented edges, distinct triangles, connectedness, all vertex links, Euler characteristic, missing diagonals and all edge colorings modulo global permutation. There are ten colorings of each of 1122 and 1221 after normalization. Triangle propagation is exhaustive because a triangle with one color fixed has two completions and one with two distinct colors has one.

**Next test.** The missing patch has an equivalent cubic description. Attach two new adjacent vertices, joining one to stubs 1 and 3 and the other to 2 and 4. This graph is colorable precisely for B or C. Thus the question is whether this *crossed* closure can fail to be colorable. The two uncrossed closures are covered by step 2. Even if the crossed closure always works, the case with no separating quadrilateral remains.
