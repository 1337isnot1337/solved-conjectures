# A lower bound at a separating quadrilateral

**Computer-assisted partial result, relying on published graph lists.** If a simplicial double torus without a Grünbaum coloring has a simple quadrilateral separating its handles, it has at least **52 triangular faces**. Its A,D side has at least 32 faces and its B,C side has at least 20. In the one-edge toroidal alternative of Ulrigg, the starting snark Y must have at least 34 vertices, regardless of the auxiliary snark. This is not a lower bound of 52 for arbitrary counterexamples.

The [small-cut reduction](CLOSURES.md) explains why lists of cyclically four-edge-connected graphs suffice even though the original question allows snarks with smaller cuts. The closures after disk reductions have orders equal to the two reduced triangle counts plus two for Y, and plus zero for S. They are cubic and triangle-free, since a triangle would give a cyclic three-cut. The Petersen graph is the smallest snark. We use the [House of Graphs catalogue](https://houseofgraphs.org/meta-directory/snarks), **girth at least four**, including graphs with four-cycles. The coverage assertion relies on those exhaustive lists. The program checks the graph6 input, cubic degrees and absence of triangles. It does not regenerate the catalogue or assume a girth-five restriction.

## Direct search

The [C++20 program](contract.cpp) contracts each surviving marked edge uv to one vertex X with the two neighbors from u alternating with those from v. Up to reversal this fixes the order at X. In auxiliary mode it instead subdivides two disjoint edges at a common new vertex X, again using alternating order. Write H for the modified graph. The desired orientable cellular torus embedding has simple facial cycles and any two faces share at most one edge.

1. Every facial cycle is induced. A chord has an ordinary cubic endpoint and at most one end at X. A face on a side of the chord shares a boundary edge of the given cycle at the cubic endpoint. Choose the side that shares one at the other endpoint too, possible even at X since there are only four slots and the two used by the given face are consecutive. The shared edges are different in a simple graph. This is forbidden.
2. Write F for the number of faces. By Euler’s formula this equals the number of edges of H minus its number of vertices. A face has length at most F−1 because there must be distinct neighboring faces on its edges. Enumerate all induced cycles up to this length. Start from the least vertex, extend a path forbidding neighbors of earlier internal vertices, close when the next vertex sees the start, and take one direction only. At X reject a cycle turning between nonconsecutive slots.
3. A corner is a consecutive pair of incident edges in a reference cyclic order. There are three at a cubic vertex and four at X. Each candidate covers one corner at each of its vertices and specifies the rotation signs there, up to reversing all signs on the cycle. Take the reference sign at X. Recursively select an uncovered corner at a vertex with fixed sign. Try every candidate containing that corner with no covered corner, consistent signs in one of its directions and no two shared edges with a selected face. This is exhaustive. As long as corners remain, one is at a vertex with fixed sign, since otherwise the used vertices would be closed under adjacency, contrary to connectivity.
4. Accept only a cover with F faces. Consistent rotations give an orientable cellular embedding by gluing a disk to each facial walk of the rotation system. Every selected directed cycle follows the rotations, and all corners are used exactly once, so there are no further walks. Euler characteristic is zero.

## The optional short-cycle screen

The main mode first uses a necessary condition for each pair of four- or five-cycles of the cubic input. These cycles are induced because the input is simple and triangle-free. A short cycle is forced to be facial after contraction **unless exactly one of its vertices is an endpoint of the marked edge**.

Here is the proof. If neither endpoint is on the cycle, it is still induced with only cubic vertices. If both are on it, the marked edge is a cycle edge. Its contraction gives an induced cycle of length at most four that turns between adjacent slots at X. These are the only cases to prove.

Direct the cycle and consider the two local sides, defined consistently by orientability. A break on one side is a vertex with an extra edge on that side. With zero breaks that side is a face. With just one, the face along the entire remaining path would have to visit the break twice. With exactly two breaks, both cubic, the two segments between them must be in different faces, or a vertex would be repeated. The two faces share the off-cycle edge at each break. These are different edges since the cycle is induced. Thus a side whose breaks are all cubic has either zero or at least three. This proves the assertion when the cycle has only cubic vertices, as its length is at most five. In the other case consider the side with no extra edges at X. Three cubic breaks would leave only X as a break on the other side, which is impossible. This argument adapts the local-side count in [Brinkmann, Tucker and Van Cleemput, Lemma 2](https://arxiv.org/abs/2008.09467).

Two distinct forced cycles remain distinct after contraction since the other edges retain their identities. If they shared at least two edges before contraction, either the marked edge leaves the vertex set of at least one cycle, or they shared exactly two and the mark is one of them. The screen intersects these necessary conditions. The option `--no-screen` bypasses this step.

## Counts and controls

| Y orders | Graphs | Marks | After screen | Hits |
| --- | ---: | ---: | ---: | ---: |
| 10 through 28 | 14,009 | 583,149 | 213 | 0 |
| 30 | 139,854 | 6,293,430 | 1,505 | 0 |
| 32 | 1,764,950 | 84,717,600 | 12,852 | 0 |
| Total | 1,918,813 | 91,594,179 | 14,570 | 0 |

For S the auxiliary mode tests all 2,919 disjoint edge pairs of all nine graphs through 20 vertices, with no screen. There are eight hits, all of order 20, agreeing with the alternating cases in [Ulrigg, §3](https://arxiv.org/abs/2612.12823). No additional restriction on opposite faces is imposed. Thus S has order at least 20. Since Y has even order at least 34, the stated bounds follow.

As a positive contraction control, take the supplied B,C patch in face-list order and add two adjacent vertices 20 and 21 at the two opposite pairs. It is colorable, and reversing the contraction must recover a torus embedding. With and without screening the only mark found is 20–21.

## Reproduction

Run from the directory containing the program in a fresh working copy. The files are from the girth-four column of the catalogue, with SHA-256 digests in [catalogue.sha256](catalogue.sha256). The sizes 12, 14 and 16 have zero entries.

```bash
set -euo pipefail
g++ -std=c++20 -O3 -Wall -Wextra -Werror contract.cpp -o contract
for n in 10 18 20 22 24 26 28 30 32
do
    file="$n.04.sn.cyc4.g6"
    if ((n >= 30))
    then file="$file.gz"
    fi
    curl -fsSL "https://houseofgraphs.org/data/snarks/Generated_graphs.$file" -o "$file"
done
sha256sum -c catalogue.sha256
cat {10,18,20}.04.sn.cyc4.g6 | ./contract --aux
cat {10,18,20,22,24,26,28}.04.sn.cyc4.g6 | ./contract
gzip -dc 30.04.sn.cyc4.g6.gz | ./contract
gzip -dc 32.04.sn.cyc4.g6.gz | ./contract
printf '%s\n' 'UQ???GAKGO?GA_C@O?ACG?AG_AGBO?GBAG??P??G' | ./contract --no-screen
```

Each hit is written to standard output with zero-based vertex endpoints in contraction mode and zero-based graph6 edge indices in auxiliary mode. Counts go to standard error.
