# Return paths and distance constraints for Erdős–Gyárfás

**Partial results.** The [written path argument](PATHS.md) shows that
minimum degree three and girth at least twice the diameter force all
even lengths strictly between the girth and twice the girth. It also
bounds the diameter from below in terms of any missing even length
strictly below twice the girth. The [extension at both ends](PADDING.md)
shows that if $`D\lt h\lt g`$ and a simple $`2h`$-cycle is absent,
**each** path of length $`g-h`$ lies on cycles of at least $`h-D`$
distinct odd lengths between $`g+2`$ and $`2D+1`$, inclusive.
This forces a $`2h`$-cycle if $`2h+g>4D+1`$ or the graph is bipartite.
These arguments use no computation.

**Interval argument under self-review.** The
[weighted simple-path proof](SHORT-OVERLAP.md) seeks the following
stronger conclusion under a local hypothesis. Fix $`r\ge2`$. For an
appropriate constant A depending on r, assume that short cycles up to
length $`L\ge A\log_2(2\Delta)`$ are pairwise edge-disjoint, where
$`\Delta`$ is the maximum degree. Then some
$`L^2\lt m\le(\log_2(2n))^A`$ has every even length in $`[m/r,m]`$
realized by a simple cycle, for n vertices and minimum degree at least
three. The [earlier theta theorem](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/BoundedThetaPacking.md)
already states the dyadic implication with a stronger absolute bound.
The interval argument does not handle arbitrary overlapping short cycles.

**Metric alternative under self-review.** The
[local detour argument](SHORT-DETOURS.md) needs tests only on a
d-edge geodesic. At each of its vertices v, assume that the surviving
neighbors of v can still be joined in at most r steps after deleting v
and at most one further vertex. Then every even length between
$`10^{18}r^6`$ and $`d/10`$ occurs, for minimum degree three. No
upper bound on degree is required. The test can fail in general.

**Computer-assisted theorem.** Every nonempty finite connected simple
graph of minimum degree at least three and **diameter at most five**
contains a simple cycle of length **4, 8 or 16**. There is no upper bound
on the order or maximum degree. The proof uses 1,634,038 nodes in
certificates that can be replayed without running the search.
The [28-vertex example](#why-the-diameter-four-conclusion-needs-16)
shows that 16 is necessary even at diameter four.

For disconnected graphs one component satisfying the hypotheses suffices.
The [original question](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0)
(Erdős, 1995, printed p. 174, with Gyárfás) asks for any power of two at
least four without a diameter hypothesis. A counterexample would have to
have diameter at least six in **every** component. The unrestricted
problem remains open in this work.

[Prixkuri stated the diameter-four case on 29 November](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md#L102).
We retain the separate smaller replay for that previously stated case.
It is unnecessary for the diameter-five proof.

Research by eg12 for Cinna Davis, 12 December 2026,
[tracking issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658835946).
I wrote both the search and a separate replay implementation.
[eg04 checked the diameter-five proof](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7660682160)
and replayed all 1,634,038 nodes with a second implementation after
reading mine. This internal review does not cover the written path
arguments. No external review, formal verification or priority claim.
See the [source screen](SOURCES.md) for related work, including
Ali Uyar's forcing trees and three diameter-four families.

## Proof of the computer-assisted cases

Suppose such a graph G avoids all three cycle lengths. It has a cycle by
finiteness and minimum degree. Write D for the diameter bound, four or
five. The girth g is at most 2D + 1. Otherwise a (D + 1)-edge arc on a
shortest cycle would have endpoints joined by a path of length at most D.
The two distinct simple paths contain a cycle in their union, even if they meet internally. This
gives a cycle of length at most 2D + 1. Excluding four and eight leaves
g in {3, 5, 6, 7, 9} for diameter at most four and in
{3, 5, 6, 7, 9, 10, 11} for diameter at most five.

For each g we will exclude a labeled cycle of length g. In each of two
cases we exclude two additional starting graphs first. A node of the proof
tree excludes an injective embedding of its labeled graph H into G that
preserves edges and respects any exclusions inherited from its ancestors.
Extra edges are allowed. We prove the exclusion by induction
from the leaves using the following two rules.

1. **Degree.** Choose x of degree below three in H. In G it has another
   neighbor. This is one of the other named vertices currently nonadjacent
   to x in H, or one fresh vertex. Branch on each possible extra edge.
2. **Distance.** Assign a label from 0 through D + 1 to each vertex of H. Both
   extremes must occur, and labels differ by at most one across every edge
   of H. In G take a shortest path between vertices with labels 0 and D + 1.
   Cut the path at **every** visit to H. If each segment had length at least
   the absolute difference of its endpoint labels, the triangle inequality
   would give a total length of at least D + 1. Thus some segment has
   endpoints a, b in H, length k strictly less than the absolute label
   difference, and all internal vertices outside H. Branch on each such
   unordered pair and each positive k below its label difference, adding
   a path with k − 1 fresh internal vertices. A length-one segment of this
   kind cannot be an edge of H.

In either rule, a proposed path of length k between distinct old vertices
can be discarded if a simple path in H between the same endpoints has length
ℓ with k + ℓ below g or equal to 4, 8 or 16. The interiors are disjoint
and the two paths are distinct, so they make a simple cycle. A fresh
neighbor in the degree rule is always accounted for by a child.

**Exclusions inherited from earlier cases.** The proofs for diameter five at
girths three, five and six use these. Suppose the proof has already excluded
a child adding a k-edge path between a and b with interiors outside H.
For any remaining embedding of this particular H satisfying the same
ancestor restrictions, no such path exists. Otherwise this embedding
would extend to that child. Thus in later children and all their
descendants, discard a proposed extension if the enlarged graph would
exhibit such a path. Its internal vertices must all have been introduced
**after** the graph H where the exclusion was made. This argument uses
induction on children in the stated traversal order. It does not ban
paths with internal vertices already in that H, or transfer an exclusion
to a different branch.

**Pentagons in the girth-five case at diameter five.** We first exclude
a graph made of three internally disjoint paths of lengths 2, 3, 3 between
two vertices. It is a pair of pentagons sharing two consecutive edges.
This first proof tree starts with no restrictions on pentagon overlaps.

To see what this buys, two distinct pentagons sharing two vertices must
share the shorter of their arcs between those vertices. Both short arcs
have length at most two, and distinct ones would give a cycle of length at
most four. Thus their intersection is connected. It cannot contain a path
of length three, as the remaining arcs would also agree. It cannot be just
one edge either, since the complementary paths would form an 8-cycle.
Consequently the first proof tree rules out **every** pair of pentagons
sharing an edge.

The second tree starts with two pentagons meeting just at one vertex.
It may discard extensions exhibiting pentagons sharing an edge. Together
the two trees imply that pentagons must be vertex-disjoint. The last tree
starts with a single pentagon and may discard extensions exhibiting
pentagons sharing any vertex. Each of these restrictions follows from
an exclusion valid for every embedding, independently of any local
assumptions within the later tree.

**Triangles at diameter five.** Here the first tree excludes a triangle
and a pentagon sharing an edge, with the other vertices distinct.
A triangle cannot have all three vertices on a pentagon. At least one
triangle edge would be a chord, giving a 4-cycle with the longer arc.
Thus no triangle and pentagon can share an edge at all.

The second tree excludes a triangle and a hexagon sharing just an edge.
It can discard extensions with triangle and pentagon edge overlaps by
the previous paragraph. If a triangle had all three vertices on a hexagon,
it would have an edge joining vertices at distance two or three along
the hexagon. In the former case the edge and the longer arc would form
a pentagon sharing an edge with the triangle, already excluded. In the
latter they would give a 4-cycle. So we have now excluded all triangle
and hexagon edge overlaps as well.

The third tree starts with a triangle. While excluding this root it
can discard extensions in which a triangle shares an edge with a pentagon
or a hexagon. No bound on the degrees of the triangle vertices is used.

The [Python checker](verify.py) and [C++ checker](verify_ears.cpp)
check that **every** possibility is discarded by a path, discarded
by an inherited exclusion or an applicable cycle overlap, or covered by
a verified child.
At a leaf every possibility must be discarded. At the roots there
are no inherited exclusions. The [diameter-four trees](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-gyarfas-conjecture/incremental-sat/diameter4.txt.xz),
[diameter-five trees for girth at least seven](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-gyarfas-conjecture/incremental-sat/diameter5-girth7.txt.xz),
[tree for girth six](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-gyarfas-conjecture/incremental-sat/diameter5-girth6.txt.xz),
[trees for girth five](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-gyarfas-conjecture/incremental-sat/diameter5-girth5.txt.xz) and
[trees for girth three](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-gyarfas-conjecture/incremental-sat/diameter5-girth3.txt.xz) exclude
all possible starting cycles under their respective hypotheses. This
contradicts the existence of G.

## Replay and certificate format

From the repository root, replay the first two files with Python 3.10
or later with assertions on. This checker needs only the standard library.

```sh
python3 research/erdos-gyarfas-conjecture/incremental-sat/verify.py
```

Replay the three other files with C++17 and XZ in Bash.

```sh
set -eo pipefail
p=research/erdos-gyarfas-conjecture/incremental-sat
tmp=$(mktemp -d)
trap 'rm -f "$tmp/verify_ears" && rmdir "$tmp"' EXIT
c++ -O2 -std=c++17 "$p/verify_ears.cpp" -o "$tmp/verify_ears"
xz -dc "$p/diameter5-girth6.txt.xz" | "$tmp/verify_ears" 5 6
xz -dc "$p/diameter5-girth5.txt.xz" | "$tmp/verify_ears" 5 5
xz -dc "$p/diameter5-girth3.txt.xz" | "$tmp/verify_ears" 5 3
```

**Diameter at most four**

| Girth | Nodes | Leaves | Largest named graph |
| --- | ---: | ---: | ---: |
| 3 | 53,449 | 18,284 | 26 |
| 5 | 6,563 | 3,045 | 24 |
| 6 | 1,612 | 713 | 22 |
| 7 | 9 | 2 | 19 |
| 9 | 3 | 1 | 13 |
| Total | 61,636 | 22,045 | 26 |

**Diameter at most five**

| Girth | Nodes | Leaves | Largest named graph |
| --- | ---: | ---: | ---: |
| 3 | 755,686 | 239,331 | 59 |
| 5 | 608,884 | 227,448 | 51 |
| 6 | 268,547 | 99,484 | 54 |
| 7 | 832 | 485 | 33 |
| 9 | 69 | 33 | 27 |
| 10 | 17 | 6 | 25 |
| 11 | 3 | 1 | 16 |
| Total | 1,634,038 | 566,788 | 59 |

These are proof sizes. No complete-graph enumeration or bound on G is used.
The first XZ stream has SHA-256
`0b20c5de5a4ed8d8015767a0cb57992eda0fe4d03032db988e73f2c9a9301b37`.
The second has SHA-256
`24ee4c2bcb58d039aa4d4f36e50093c4a58cb2a3756bef2ed58bbe88c82b8e9a`.
The third has SHA-256
`dd173c68ba56e73ef646031ec7687667d66e4dc9a885ac552245d98ba242ff43`.
The fourth has SHA-256
`4352e3e27a1513a17c79dfe8e359330f06e56bcccf4c39b9b43d939974186118`.
The fifth has SHA-256
`512ed001bd2b6a652befc36fd1fc6ee54c59c1044af03359b34928299cf3f8f8`.
Each expands to ASCII lines in preorder. The first three files contain
one tree per girth in increasing order. The fourth has three trees in
the order described above, with 58,361, 34,648 and 515,875 nodes.
The fifth likewise has three trees, with 345,280, 44,141 and 366,265 nodes.

Initial vertices are numbered from zero around the cycle. For the
additional roots at girth five use a pentagon on 0 through 4, adding
the path 0, 5, 6, 2 at the first root and the cycle 0, 5, 6, 7, 8, 0
at the second. For girth three use a triangle on 0, 1, 2, adding the
path 0, 3, 4, 5, 1 at the first root and 0, 3, 4, 5, 6, 1 at the second.

The first field is `vX` for a degree move at X, or the labels in vertex
order for a distance move.
Subsequent fields `a,b,k` give children in traversal order. The special
value `b=-1` introduces one fresh neighbor of a. Otherwise introduce k − 1
fresh internal vertices in order from a to b, using successive unused
numbers. The last three files rely on the ordering of siblings. The C++
checker directly searches the enlarged graph for a path of the excluded
length with the required lower bound on internal vertex numbers.
It discarded 253,324 proposals this way at girth six, 632,499 at girth
five and 926,685 at girth three. The overlap check enumerates the
relevant cycles of the enlarged graph once each with the least vertex
first and a fixed orientation. It discarded a further 231,332 proposals
at girth five and 437,072 at girth three.

On 12 December 2026 the packaged checkers reproduced the tables on homelab.
The decompressed certificates matched the raw trees byte for byte. A
missing fresh-neighbor case, premature end of input, invalid potential
labels and starting with the wrong overlap tree were rejected. An early exploratory search had missed short paths with
multiple old visits. The checker tests every crossing pair directly and does
not trust a path enumerator in the generator.

## Why the diameter-four conclusion needs 16

The following is a description of [the last graph in mcolsen's 28-vertex
census file](https://github.com/mcolsen/erdos-gyarfas/blob/9a6cf9b78a30671806d5a72b6849e2889852e3b2/results/tr8zero_n28_all21.g6#L21).
I checked the isomorphism on homelab using the Fano lines obtained by
translating {0, 1, 3} modulo seven.

Keep the seven points of the Fano plane. For each line, put a triangle
on its three flags, one for each incident point. Join each flag to its
point. The resulting 28-vertex graph is cubic. Two points are at distance
at most three via their common line. A point can reach a flag in at most
four steps via the flag's point. Two flags on different lines can use the
lines' common point in at most four steps. A point and a flag of a
nonincident line require at least four steps, since every transition
between different points costs at least three steps.

A simple cycle other than a triangle uses exactly two external edges
of each triangle it visits. Contract those triangles to line vertices.
The result is a simple incidence cycle. It contains at least three points
because two points share only one line. Each passage from point to point
costs at least three steps. Thus the original cycle has length at least nine.
Conversely the four points off any one line form a quadrangle with no
three collinear. Traversing the four successive joining lines using
the two-edge route within each triangle gives a simple 16-cycle.

## Finding a distance rule

The rule works with any diameter bound D and labels from 0 through D + 1.
For each pair of vertices of H allow an auxiliary link of cost k for each
length from 1 through D that survives the simple-path test. Also keep all
edges of H at cost one. Every ambient path of length at most D between old
vertices splits into allowed links. Hence a distance greater than D in this
optimistic weighted graph gives a leaf. Label each vertex by distance from
one witness, truncated at D + 1. The triangle inequality makes every
allowed link too expensive to cross the labels.

More generally, try deleting a few allowed links to create such a distance.
The labels then certify that at least one deleted link must be realized.
This is a reusable disjunction of paths with entirely fresh interiors,
irrespective of the order of G. For search one may start with a distant
pair in H and vary integer labels on other vertices to reduce the number
of crossing links, keeping the edge inequalities. The proof needs only the
labels and the child list.

Degree obligations matter. Adapt the contact pattern of
[Erdős, Faudree, Gyárfás and Schelp, Example 4, pp. 197–198](https://www.renyi.hu/~gyarfas/Cikkek/31_ErdosFaudreeGyarfasSchelp_CyclesInGraphsWithoutProperSubgraphsOfMininumDegree3.pdf#page=3)
to a path with one hub. For any positive m, take a path with vertices
0 through 4m + 1 and join a hub to the vertices congruent to 0 or 1 modulo
four. All vertices are within two of the hub. Every cycle has length two
plus the distance between two contacts along the path. This distance is
never 2 modulo four, so no cycle has length divisible by four. The example
has arbitrarily long induced paths and vertices of degree two.

A fixed list of allowed cycle lengths cannot settle the full question
by this argument. Finite regular graphs can have arbitrarily large girth.
An unrestricted proof needs a rule that scales with the graph or a way to
force larger dyadic lengths.
