# Minimum even triangulations without a Grünbaum coloring

[Issue #1598](https://github.com/1337isnot1337/solved-conjectures/issues/1598) · Written proof with finite enumeration · 11 December 2026

**Lean status:** partial. [`GrunbaumEvenDoubleTorus.lean`](../../lean/Conjectures/GrunbaumEvenDoubleTorus.lean) proves that the 18-triangle example is an even, loopless double-torus map with a nonseparating digon and no Grünbaum coloring, using only the standard axioms. Minimality and uniqueness are not formalized. See the [formalization scope](FORMALIZATION.md).

A Grünbaum coloring assigns three colors to the edges of a triangulation, using all three on every triangle. An even triangulation has even degree at every vertex. Its **representativity** is the minimum number of points in which an essential simple closed curve meets its graph. On a triangulation this equals the length of a shortest essential cycle. We consider closed connected surfaces and require representativity at least two. **Parallel edges are allowed.**

[Kotrbčík, Matsumoto, Mohar, Nakamoto, Noguchi, Ozeki and Vodopivec, Table 1](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=3) ask whether every such triangulation of the orientable double torus admits a Grünbaum coloring. [Journal record](https://doi.org/10.1002/jgt.22169).

**Answer.** No. The smallest counterexample has **18 triangles on seven vertices**, and it is unique up to map isomorphism, allowing reflection. It has representativity exactly two. The [simple double-torus problem](https://github.com/1337isnot1337/solved-conjectures/issues/1342) remains open.

## Minimum on every surface

Write S for an orientable surface of genus g and N for a nonorientable surface with k crosscaps. The table gives the minimum among even triangulations of representativity at least two without a Grünbaum coloring. Every finite minimum is attained at representativity exactly two.

| Surface | Vertices | Triangles |
| --- | ---: | ---: |
| Sphere, projective plane, torus, Klein bottle | None | None |
| S, g = 2 | 7 | 18 |
| S, g ≥ 3 | 5 | $`4g+6`$ |
| N, k = 3 | 7 | 16 |
| N, k = 4 | 7 | 18 |
| N, k = 5 | 6 | 18 |
| N, k ≥ 6 | 5 | $`2k+6`$ |

The first row is [Kotrbčík et al., Theorem 1](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=3). Their Proposition 20 already establishes existence in the ranges g ≥ 3 and k ≥ 3. The [minimum proof](MINIMA.md) determines all the finite entries. The [enumeration](MAPS.md) also gives the number of minimum maps in orientable genus three and on the nonorientable surfaces with five and six crosscaps.

We first give the explicit double-torus example. Its construction and failure of three-edge-coloring can be checked directly, without an exhaustive search. Minimality and uniqueness use [small graph and embedding enumerations](EVEN-AUDIT.md).

## Seven oriented cycles

We construct the cubic dual first. Take polygons with these boundary cycles, in the listed directions, starting the face indices at zero.

```text
12  0  4  2  7  3  5  1 14 15
 7  6  1  5  4  0  8  3
 6  7  2  9 11 10 15 14 17 16
 6 16 10 11 13 17 14  1
11  9  8  0 12 13
 9  2  4  5  3  8
12 15 10 16 17 13
```

Glue reverse edges, matching labels. Each directed edge occurs once, as does its reverse. The graph is connected and cubic, and each cycle has distinct vertices. At each vertex the rule sending the incoming neighbor to the outgoing neighbor is a permutation of three neighbors without fixed points. Hence it is a single cycle, verifying that the gluing has a disk neighborhood there. We have a closed orientable surface with Euler characteristic

```math
18-27+7=-2.
```

Its dual is our triangulation. Each vertex of the cubic graph lies on three different facial cycles, so the dual triangles have three distinct corners. The degrees in the dual are 10, 8, 10, 8, 6, 6, 6. There are no loops. The edges 0–4 and 1–5 both border faces 0 and 1. Their duals give a simple digon. Deleting the two edges keeps the cubic graph connected, so this digon does not separate the surface. Otherwise cubic vertices on its two sides would be disconnected. It is essential. Representativity equals the shortest essential cycle length in a triangulation, so it is two here.

## Why no coloring exists

The cubic graph is a Blanuša snark. Here is a direct check. Use the Petersen notation consisting of an outer cyclic list of five vertices and a corresponding inner list, with the inner edges joining positions two apart and the spokes joining corresponding positions.

Take the induced subgraph on {0, 2, 3, 4, 5, 7, 8, 9}. The edges leaving it are 0–12, 7–6, 5–1, 9–11, in that order. There are two Petersen graphs hidden in the display.

- On this side add adjacent vertices 18 and 19. Join 18 to 0 and 7, and 19 to 5 and 9. The lists are (0, 4, 2, 7, 18) and (8, 5, 9, 3, 19).
- On the complementary side add edges 12–6 and 1–11. The lists are (1, 6, 16, 10, 11) and (14, 12, 17, 15, 13).

In a Tait coloring the four cut colors sum to zero in the Klein group. If the first two differ, so do the last two, with the same sum. The first Petersen graph would be colored by assigning that sum to 18–19. If they agree, so do the last two, and the second Petersen graph would be colored. Both are impossible. Indeed every perfect matching in Petersen leaves two pentagons, whereas the complement of a color class has alternating even cycles. For the perfect matching check, the number of spokes must be odd. Three would require the remaining two indices to be adjacent on both pentagons. Five leaves the two pentagons, and with one spoke the rest of the matching is forced and gives two pentagons again.

As a computational check the displayed cubic graph has 19 perfect matchings. The complement lengths are 5 and 13 in twelve cases, 9 and 9 in four, and 5, 5 and 8 in three.

## Proof and checks

- [Minimum sizes and constructions on the other surfaces](MINIMA.md)
- [Classification of the small maps and explicit facial cycles](MAPS.md)
- [Source comparison, attribution and verification commands](EVEN-AUDIT.md)
