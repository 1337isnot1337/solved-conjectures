# Separating cycles of length at most five reduce to a single square

**Theorem.** The following three existence statements are equivalent.

1. A simplicial double torus without a Grünbaum coloring has a simple cycle of length at most five separating its handles.
2. Such a double torus has a simple separating quadrilateral.
3. Some simplicial torus with an open disk removed and boundary of length four has support exactly A,D in the [square notation](README.md).

Here each statement is existential. The construction can change the surface triangulation and its size. It leaves open whether any of these objects exists.

The equivalence of 2 and 3 was proved in the [square reduction](README.md), and 2 implies 1. To show that 1 implies 3, take a shortest simple cycle separating the handles. A triangle cannot work. Cap both sides by triangular faces, color each resulting torus and match the three colors by a permutation. The quadrilateral case is already done. For a pentagon the [support table](FIVE.md) and [folding theorem](FOLDING.md) leave just rows 2 and 3, up to exchanging sides and dihedral relabeling. In particular one side has one of the following supports, written as pairs of singleton edge positions.

- Row 2 gives 01, 02, 13, 24, 34.
- Row 3 gives 01, 03, 12, 23.

## Two small fans

Number the vertices of the current rim cyclically starting at zero, so edge i goes from vertex i to the next. A fan on m consecutive edges introduces a **fresh** vertex and joins it to all m+1 vertices of the arc. Fill the m resulting triangles. The new rim begins with the edge from the start of the arc to the new vertex, then the edge from there to the end of the arc, and continues along the unchanged portion of the rim. Every fan below uses distinct vertices along the arc. Attaching this disk preserves the topological type, and there is no new edge between old vertices.

For the computation, choose the color p of the first spoke from 1, 2, 3 in the Klein group. Each step through an old rim edge of color x changes the spoke color to p plus x. Discard the choice if any spoke becomes zero. This gives all extensions. The tables rename colors in order of first appearance, keeping the positions fixed.

For row 3, put a fan over edges 0 and 1. It gives exactly the row 2 support.

| Old pair | Old word | New words |
| --- | --- | --- |
| 01 | 12333 | 12333 |
| 03 | 12232 | 12131 |
| 12 | 12311 | 12322 |
| 23 | 11231 | 11123, 11213 |

Starting from row 2, either initially or after the first fan, put a fan over edges 1, 2, 3.

| Old pair | Old word | New words |
| --- | --- | --- |
| 01 | 12333 | 1212 |
| 02 | 12322 | none |
| 13 | 12131 | 1111 |
| 24 | 11213 | none |
| 34 | 11123 | 1212 |

The new boundary is a quadrilateral of support A,D. This proves 3, using three new triangles in row 2 and five in row 3. The 20-triangle B,C patch then gives a double torus by the square construction.

In fact the example from statement 3 would also have a separating pentagon. In the double torus from the square construction, move one seam edge across its incident triangle on the B,C side. The third vertex lies off the seam because the supplied B,C patch has neither diagonal.
