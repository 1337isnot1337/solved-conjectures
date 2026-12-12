# The minimum sizes

We prove the table for even triangulations on closed surfaces with representativity at least two and no Grünbaum coloring. Denote the orientable surface of genus g by $`S_g`$ and the surface with k crosscaps by $`N_k`$. See [the original definitions, Proposition 2 and Lemma 6(i)](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=4). A contractible loop forces an odd vertex, and an essential loop violates the width condition. Conversely a loopless triangulation has representativity at least two. Thus in the even case the condition is precisely looplessness. In a loopless triangulation every face has three distinct corners.

## General lower bounds

Write v, e and f for the numbers of vertices, edges and triangles. Let h be the Euler genus, twice g or equal to k. Using $`3f=2e`$ in Euler's formula gives

```math
f=2v+2h-4.
```

Thus minimizing vertices and minimizing triangles are equivalent on a given surface.

Any proper vertex coloring with at most four colors induces a Grünbaum coloring. Label the vertices by elements of the Klein four-group and assign each edge the sum of its endpoints. A triangle has three distinct nonzero edge sums. In particular any loopless example without a Grünbaum coloring must have at least five vertices, whether even or not.

## Reducing the cubic dual

A Grünbaum coloring is exactly a proper three-edge-coloring of the cubic dual. We reduce any loopless uncolorable triangulation, without requiring that intermediate degrees stay even.

A cut of size at most three in the connected dual corresponds in the triangulation to the mod-two boundary of a union of faces. It has even degree at every vertex. There is no one-edge cut, and a cut of size two or three gives a simple digon or triangle. This cycle separates the surface. The union of faces on one side of the cut gives a choice of side along the whole cycle, with the two sets of face interiors on opposite sides. Equivalently, the simple cycle has zero mod-two homology class.

Whenever a cut of size two or three separates cycles in the dual, split along the corresponding cycle and close each side.

- For a triangle add a triangular face.
- For a digon identify the two boundary edges matching their endpoints. This amounts to capping the digon and collapsing the cap across to an interval. No distinct vertices are identified. No triangle can contain both sides of the digon, since its corners are distinct.

These are closed loopless triangulations. If both could be colored, one could permute the three colors on one side to match the triangle or the single identified edge. The original would be colorable. Retain an uncolorable side. Each step decreases the number of triangles. At a triangular cut the discarded side contains a dual cycle, hence more than one vertex of the dual. A dual loop is impossible because a face uses three distinct edges. At a digon no new triangle is added.

In the final dual there is no two-edge cut and every three-edge cut isolates one vertex. Indeed, in a cubic graph a connected acyclic side with n vertices has $`n+2`$ outgoing edges. A cut side with multiple components and at most three outgoing edges is impossible since each component would require at least two. A loop would imply a bridge, and a parallel pair would imply a two-edge cut apart from the colorable two-vertex graph. A triangle would yield a cyclic three-edge cut except in the colorable complete graph on four vertices.

The final graph is therefore a **weak snark** in the convention of [Brinkmann, Goedgebeur, Hägglund and Markström, §2 and Table 2](https://arxiv.org/pdf/1206.6690#page=8). It is simple, cubic and uncolorable, of girth at least four, with no cut of fewer than four edges separating cycles. The table gives one such graph at order ten, none at 12, 14 or 16, and two at 18. For the lower endpoint, a bridgeless cubic graph has a perfect matching by Petersen's theorem. If its complement had only even cycles we could color the matching and alternate two other colors. There must be at least two odd cycles since the order is even, each of length at least five.

Below order 18 the only possibility is Petersen. The [map enumeration](MAPS.md) gives all possible Petersen cores. Every one has odd degrees in its dual triangulation. The only orientable type is toroidal, with four odd vertices. Here we use that each facial walk of the final cubic map is a simple cycle. An edge cannot occur twice on such a walk since the triangulation has no loops. Two visits to a cubic vertex would require four distinct incident edges.

## How many odd vertices can be repaired?

A closed loopless triangulation with three vertices has even degrees, since each triangle uses every vertex and the number of triangles is even. With four vertices, let $`m_i`$ count the triangles missing vertex i. For each pair of vertices, the sum of the two complementary counts is twice the number of edges between that pair. Hence all four counts have the same parity, as do all four degrees $`f-m_i`$.

Consider one reduction step. Let s count the discarded vertices away from the cut. The vertex count drops by s. Both closed pieces retain the boundary vertices, and vertices away from the cut keep their degrees. At each such vertex the original degree is the sum of its degrees in the two closed pieces, modulo two. For a triangular cut one subtracts two duplicate incidences from the degree sum. For a digon, identifying the two edges on each side has already made that correction.

- If s is zero, only a triangular cut is possible, as a loopless triangle needs three vertices. The discarded closed piece has three vertices and changes no degree parity.
- If s is one and the current triangulation is even, the discarded closed piece has at most four vertices. Its vertex off the cut has even degree. By the preceding parity observation the entire piece is even. The retained side stays even.

Consequently, if the initial triangulation is even and has at most six vertices, every reduction preserves evenness. Indeed the final uncolorable core still has at least five vertices, so the total loss is at most one. A Petersen core is impossible. Thus

```math
v\le6 \quad\Longrightarrow\quad f\ge18.
```

At equality with at most six vertices no reduction can have occurred, since the only smaller core is Petersen.

There is one additional point for the orientable double torus. At seven vertices there are 18 triangles. If a reduction occurs the core must be Petersen, still orientably embedded. At most two vertices are discarded in total. If no step discards two vertices, the core stays even. Otherwise all other steps discard zero, changing no parities even after the two-vertex loss. That one exceptional step can change the parities of at most three boundary vertices. Both possibilities contradict the four odd vertices of the orientable Petersen core.

It follows that a minimum example on the double torus with 18 triangles must itself have an 18-vertex weak snark as dual. The [enumeration](MAPS.md) gives precisely one map up to isomorphism there, exhibited by the seven oriented cycles. For $`S_3,N_5,N_6`$ the equality cases with 18 triangles on at most six vertices are likewise completely classified.

Combining the two inequalities $`v\ge5`$ and $`v\le6\Rightarrow f\ge18`$ with Euler's formula gives every finite lower bound claimed. The four surfaces with no examples are covered by [Kotrbčík et al., Theorem 1](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=3).

## Constructions

We use connected sums along triangles, as in [Kotrbčík et al., Lemma 18 and Propositions 19–20](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=15). Delete an open triangle on each surface and identify the two boundary cycles. The degree at a shared vertex becomes the sum of the two old degrees minus two. An uncolorable summand stays an obstruction. Indeed, in a coloring of the union assign the edge colors the three nonzero elements of the Klein four-group. Summing the triangle equations on one side leaves zero on the boundary, so its three colors are distinct and the removed face can be restored.

For $`S_2,S_3,N_5,N_6`$ take the [explicit cubic maps](MAPS.md) with respectively 7, 5, 6 and 5 faces, each on the same 18-vertex snark. Their duals are even, loopless and uncolorable.

For $`N_3`$ start with the [Petersen map on the Klein bottle](MAPS.md). Its dual has five vertices with exactly two odd vertices on a common triangular face. Correct both by gluing in a projective plane with five vertices whose only odd vertices also share a face. Match the odd vertices. This gives $`5+5-3=7`$ vertices and hence 16 triangles.

Here is the projective-plane summand explicitly. Use the vertices $`\infty,0,1,2,3,4`$ and the following faces, taking indices modulo five.

```math
(\infty,i,i+1),\qquad (i,i+1,i+3) \qquad (0\le i\le4).
```

Each edge occurs twice. The links are simple two-regular graphs on five vertices, hence cycles. The surface has Euler characteristic one. Contract the edge from infinity to zero, deleting its two incident faces and identifying the two sides of each resulting digon. This local contraction preserves the surface. The other common neighbors of the endpoints give parallel edges, which we keep. The merged vertex has degree six, vertices 1 and 4 have degree four, and vertices 2 and 3 have degree five and share a face with the merged vertex. No loop has been introduced.

Finally we may raise genus without adding vertices.

- For an orientable handle take a triangular-lattice torus. Use edges in the three directions $`(1,0),(0,1),(1,-1)`$ and quotient by the translations $`(u,v)`$ with $`u-v\equiv0\pmod3`$. There are three vertices of degree six. All three directions change the residue class, so every triangle has three distinct vertices.
- For one crosscap take the dual of the three quadrilateral cycles in the complete graph on four vertices. Each pair of edges incident at a vertex occurs in one of the three cycles. Gluing gives a closed surface of Euler characteristic one with all faces of length four. Its dual is a loopless triangulation on three vertices of degree four.

Gluing the first summand to the example on $`S_3`$ gives all higher orientable genera. Gluing the second to the examples on $`N_3`$ and $`N_6`$ gives $`N_4`$ and every $`N_k`$ with $`k>6`$.

All seeds from the weak snarks and Petersen have more edges than a simple graph on the given number of vertices can have in the dual triangulation. A digon there cannot separate the surface, since the cubic graph has no two-edge cut. Such a digon stays essential under each triangular connected sum. A continuous map back to the old surface fixes the old punctured surface and sends the inserted summand into the old face by contracting its boundary along a collar to the face center. A contraction of the digon after gluing would give one before gluing. This verifies representativity exactly two in every construction.
