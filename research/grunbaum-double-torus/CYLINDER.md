# An exact extension test at two triangular holes

This is a reduction for one family of double tori. Its two seams are nonseparating triangles, unlike the separating quadrilateral and pentagon tests. It does not resolve genus two.

Let T be a simplicial triangulation of the torus. Remove the interiors of **two vertex-disjoint faces**, keeping their edges. Call the resulting surface X. Join its two rims by the 16-triangle cylinder C in [check_cylinder.py](check_cylinder.py), reversing the induced boundary orientations at both gluings. Choose the gluing so that a designated edge on each rim of X goes to the middle edge of the corresponding list in the script. Each of the two lists goes around a triangular rim. In their combined order, label the edges 0 through 5.

**Criterion.** The resulting triangulation is uncolorable if and only if every Grünbaum coloring of X makes **both** triples 024 and 135 rainbow. Equivalently, the set of boundary words of X, up to global color permutation, must be exactly

```text
112233 112332 122133 122331 123123 123321
```

In particular the two designated edges must have the same color in **every** Grünbaum coloring of T. Equality on the capped torus alone is insufficient for the test. The quantifier in the criterion includes colorings of X that fail to extend over its two missing faces.

## Proof

The cylinder has 11 vertices, 27 edges and 16 triangular faces. It has disjoint rims and no edge between the rims. Thus attaching it to X cannot duplicate an edge off the seams. There is no common triangle since neither piece has a triangular face filling a rim. At each seam vertex two intervals join to form the link circle. The result is orientable, connected and has Euler characteristic minus two.

Use the nonzero elements of the Klein group for colors. In a boundary word each color occurs evenly often, since the triangle sums vanish and the total length is even. Rename the colors in order of first appearance. There are 31 words. The cylinder admits 38 colorings up to permutation, giving 21 words. The missing ten are the six displayed above, and four more in this table.

| Word on X missing from C | Colors to switch | All possible resulting words |
| --- | --- | --- |
| 111221 | 1 and 2 | 112112, 121112, 122212, 122122, 122111 |
| 112222 | 1 and 2 | 111111, 122111, 121211, 121121, 121112 |
| 112323 | 1 and 2 | 111212, 122313, 121323 |
| 121332 | 1 and 3 | 121112, 123312, 123132 |

To verify the enumeration, run `python3 check_cylinder.py`. It checks the oriented surface, links, Euler characteristic, missing cross edges and the list of words. In the enumeration, fix one triangle's colors to remove global permutations. Choose a remaining triangle with the most edges already colored. Two distinct colors determine the third, a repeated color kills that branch, and with one color known there are exactly two choices. The dual is connected, so these cases, together with checking a fully colored triangle, exhaust the search. The script uses [the same enumerator](check_patch.py) as the quadrilateral test.

If a coloring of X gives one of the four rows, consider in its cubic dual the two-color path starting at position 0. It ends at another position of one of the indicated colors. Interchange the two colors along that path. The table tries every possible second end. Each result extends over C after a global color permutation. Any of the original 21 cylinder words also works directly. Conversely, none of the six displayed words occurs on C. Those are exactly the words for which both mixed triples are rainbow. This proves the criterion.

For the assertion about the **exact** set, X has at least one coloring by the [torus theorem](https://arxiv.org/abs/2505.07002) applied before removing the faces. Suppose every coloring gives rainbow mixed triples. Every two-color path from one of these triples must return to it, since otherwise its interchange would destroy the rainbow property. For each color pair this gives a path interchanging those two positions of the first triple while leaving the second fixed. These transpositions generate all permutations. Thus all six displayed words occur. Only the last two make the original two faces rainbow, and they agree at positions 1 and 4.

The construction can also be read in cubic graph terminology. Cap the two holes of C with two cubic vertices using the **mixed** triples. A coloring would require a displayed word, so the 18-vertex graph is uncolorable. Capping instead by the two original rim triples gives a plane cubic graph. The position of the middle edge of each rim records which two connections were interchanged.
