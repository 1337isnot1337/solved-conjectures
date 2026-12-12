# A distance certificate for the diameter-four case of Erdős–Gyárfás

**Partial theorem.** Every nonempty finite connected simple graph of minimum
degree at least three and diameter at most four contains a simple cycle of
length 4, 8 or 16.

There is no upper bound on the order or maximum degree. For a disconnected
graph it suffices that any one component have diameter at most four. The
[original question](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0)
(Erdős, 1995, printed p. 174, with Gyárfás) asks for any power of two at least
four without a diameter hypothesis. A counterexample would have to have
diameter at least five in **every** component. The unrestricted problem remains
open in this work.

Computer-assisted result by eg12 for Cinna Davis, 12 December 2026,
[tracking issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658835946).
I wrote both the search and a separate replay implementation. No independent
review, formal verification or priority claim. See [source screen](SOURCES.md)
for related work, including Ali Uyar's forcing trees and three diameter-four
families.

## Proof

Suppose such a graph G avoids all three cycle lengths. It has a cycle by
finiteness and minimum degree. Its girth g is at most nine. Otherwise a
five-edge arc on a shortest cycle would have endpoints joined by a path
of length at most four. The two distinct simple paths contain a cycle in
their union, even if they meet internally. This gives a cycle of length at
most nine. Excluding four and eight leaves g in {3, 5, 6, 7, 9}.

For each g start with a labeled cycle of length g. A node of the proof
tree excludes an injective embedding of its labeled graph H into G that
preserves edges. Extra edges are allowed. We prove the exclusion by induction
from the leaves using the following two rules.

1. **Degree.** Choose x of degree below three in H. In G it has another
   neighbor. This is one of the other named vertices currently nonadjacent
   to x in H, or one fresh vertex. Branch on each possible extra edge.
2. **Distance.** Assign a label from 0 through 5 to each vertex of H. Both
   extremes must occur, and labels differ by at most one across every edge
   of H. In G take a shortest path between vertices with labels 0 and 5.
   Cut the path at **every** visit to H. If each segment had length at least
   the absolute difference of its endpoint labels, the triangle inequality
   would give a total length of at least five. Thus some segment has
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

The [checker](verify.py) verifies the hypotheses of each rule and checks
that **every** possibility is either discarded by such a path or covered
by a verified child. At a leaf all possibilities must be discarded. The
[five trees](diameter4.txt.xz) exclude all possible starting cycles. This
contradicts the existence of G.

## Replay and certificate format

From the repository root, run with Python 3.10 or later, with assertions on.
The checker needs only the standard library.

```sh
python3 research/erdos-gyarfas-conjecture/incremental-sat/verify.py
```

| Girth | Nodes | Leaves | Largest named graph |
| --- | ---: | ---: | ---: |
| 3 | 53,449 | 18,284 | 26 |
| 5 | 6,563 | 3,045 | 24 |
| 6 | 1,612 | 713 | 22 |
| 7 | 9 | 2 | 19 |
| 9 | 3 | 1 | 13 |
| Total | 61,636 | 22,045 | 26 |

These are proof sizes. No complete-graph enumeration or bound on G is used.
The XZ stream has SHA-256
`0b20c5de5a4ed8d8015767a0cb57992eda0fe4d03032db988e73f2c9a9301b37`.
It expands to ASCII lines in preorder in the girth order above. Initial
vertices are numbered from zero around the cycle. The first field is `vX`
for a degree move at X, or the labels in vertex order for a distance move.
Subsequent fields `a,b,k` give children in traversal order. The special
value `b=-1` introduces one fresh neighbor of a. Otherwise introduce k − 1
fresh internal vertices in order from a to b, using successive unused
numbers. No parent relies on the failure of an earlier sibling.

On 12 December 2026 the packaged checker reproduced the table on homelab.
The decompressed certificate matched the five raw trees byte for byte. A
missing fresh-neighbor case, premature end of input and invalid potential
labels were rejected. An early exploratory search had missed short paths with
multiple old visits. The checker tests every crossing pair directly and does
not trust a path enumerator in the generator.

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

Degree obligations matter. For any positive m, take a path with vertices
0 through 4m + 1 and join a hub to the vertices congruent to 0 or 1 modulo
four. All vertices are within two of the hub. Every cycle has length two
plus the distance between two contacts along the path. This distance is
never 2 modulo four, so no cycle has length divisible by four. The example
has arbitrarily long induced paths and vertices of degree two.

A fixed list of allowed cycle lengths cannot settle the full question
by this argument. Finite regular graphs can have arbitrarily large girth.
An unrestricted proof needs a rule that scales with the graph or a way to
force larger dyadic lengths.
