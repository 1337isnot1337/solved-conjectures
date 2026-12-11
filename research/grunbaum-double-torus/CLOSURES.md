# Small cuts in the two square closures

**Proposition.** Let X be a simplicial punctured torus of support A,D or B,C. Replace triangulated disks bounded by triangles with single triangles until none of these disks has more than one face. The support is unchanged. Take the cubic dual inside X, leaving four dangling edges in order. Perform one of two operations.

- For A,D, add two adjacent vertices u and v. Attach opposite positions to u and the other opposite positions to v. Call this graph Y.
- For B,C, join the opposite dangling ends into two edges. Call this graph S.

In either case the result is a simple cyclically four-edge-connected cubic graph with no Tait coloring. Moreover Y with the edge uv contracted, or S with the two new edges subdivided at one common vertex, has a cellular embedding in the torus with alternating rotation at the new vertex, simple facial cycles, and no two faces sharing more than one edge.

## The patch and its closures

Disk replacement works in both directions. Any disk coloring gives three distinct boundary colors by the Klein sum. Every prescribed such triple extends by planar vertex four-coloring and permutation. No other part of the rim of X can be in the interior of the disk, and the triangle on its boundary cannot already be a face outside the disk. The resulting patch is still simplicial.

The dual fragment is connected, and the four terminals are at distinct vertices. Opposite edges of the rim cannot be on the same triangle. Any adjacent pair can be made equal in some coloring of either support, also excluding a common triangle. Write T for the torus obtained by capping X with one quadrilateral. Its dual H has the rotation and face properties in the proposition by simplicity of the edges and links of T. It is exactly the modified graph specified in either case.

Y would need different colors at opposite positions to color uv, and S would need equal colors there. Both requirements fail by hypothesis. It remains to check the connectivity conditions.

## Small boundaries on one side

For a nonempty subset U of the old triangles let its boundary count include all exposed rim edges. This is the size of its cut in H. In T the cut is the mod-two boundary of those triangles, so it is even at each vertex and null-homologous. Because the graph of T is simple, the count is at least three. If it is three, the three edges form a simple separating triangle. It bounds a disk on the torus.

If U is the disk side, it is a single face by the replacements. If U is the punctured torus side, replacing U by one triangle gives a planar disk with the same four-edge support. Indeed every rainbow triple extends across U by the torus theorem on its triangular cap. The disk would have an ordinary vertex four-coloring, impossible by the [opposite-path test](FIVE.md) for these supports. Thus a count of three always isolates a single old triangle.

We also need the following fact. Suppose the old triangles split into two nonempty sets, each incident with an opposite pair of rim edges and no other rim edge. At least **four interior edges** separate the two sets. Otherwise in X the separating interior edges would have precisely the four corners of the rim as odd vertices. With at most three edges they must be two paths of lengths 1 and 1, or 1 and 2, joining opposite corners. Indeed a length-one interior connection must be a diagonal. A three-edge star centered at a corner would duplicate rim edges, and a length-two path joining the remaining opposite corners cannot pass through another corner. A single edge cannot give four odd vertices.

The two paths would be disjoint properly embedded arcs joining alternating pairs on the rim. The first cannot separate the surface, since the other two ends would then be on different sides. Cutting along it gives an annulus, and the second arc spans its two boundary circles, leaving a disk after the second cut. The complement is therefore connected, whereas the two sets of triangles would be separated. This contradiction proves the fact.

## Checking the cuts of Y and S

For Y, if u and v are on the same side of a cut of size at most three, the other side is a single old vertex by the boundary count. Otherwise put u on one side, v on the other, and write U and V for the old vertices on the respective sides. If either set is empty the cut isolates u or v. Otherwise let d count the edges between U and V, a the edges from u to V, and b the edges from v to U. Then

```math
1+d+a+b\le 3.
```

The boundary counts of U and V are respectively d+2−a+b and d+2−b+a. Both are at least three. If d is one, this forces a=b=0, so U and V meet opposite pairs. If d is two, again a=b=0. A zero d is impossible by connectivity. Both remaining cases contradict the two-path argument.

For S, partition the old vertices into two nonempty sides U,V by a cut of size c at most three. If p and q of the two new edges are internal to U and V respectively, the two boundary counts are c+2p and c+2q. If either p or q vanishes we have c=3 and a single vertex on that side. Otherwise p=q=1 and the two-path argument applies directly.

Thus neither graph has a cut of size below three, and each cut of size three isolates one vertex. A loop in a connected cubic graph of this order would give a bridge and a parallel pair would give a cut of size at most two. Both graphs are simple, completing the proof.

## Relation to the open construction question

Consequently the three [existence statements](PENTAGON.md) are also equivalent to the toroidal, one-edge alternative in [Ulrigg, §5](https://arxiv.org/abs/2612.12823). In one direction use the A,D patch for Y and the [given B,C patch](check_patch.py) for S. The disk replacements introduce no new edges, so this second patch still has neither diagonal. This is exactly the extra condition on opposite faces at the subdivision vertex in Ulrigg's Lemma 2. Both orders alternate, and the contraction of Y is simple since the four terminals are distinct.

Conversely, in that alternative Ulrigg's gluing gives an uncolorable orientable polyhedral graph in genus two. In the dual the four distinct faces incident with each joining vertex give four distinct corners of a separating square. Equivalently, cut the two dual quadrilateral faces out before gluing. They leave simplicial punctured tori. Each dual edge has different endpoints since facial boundaries are cycles, and there is at most one edge per endpoint pair by the face intersection hypothesis. Each triangular face has distinct corners. Two triangular faces with the same three corners would use the same three edges and exhaust the surface, which is impossible here. A nonalternating order for Y cannot obstruct a coloring, since the corresponding diagonal closure always works by the [square reduction](README.md). Thus the Y side has support A,D, on precisely two fewer triangles than the order of Y.
