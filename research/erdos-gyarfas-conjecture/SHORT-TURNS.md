# Short odd turns and a triangle with six boundary vertices

**Computer-assisted partial theorem, 12 December 2026.** Work for
[Erdős #64](https://www.erdosproblems.com/64), [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7660481691).
No general resolution, independent review or priority claim.
See the [standalone Python checker](check_short_turns.py) and the source record below.
The [edge-only argument](ODD-EDGE-COVERS.md) also handles cubic
order minima without requiring coverage of turns. It uses length 32
as well as 4, 8 and 16 for the mixed-length test.

All graphs are finite and simple. All paths and cycles are simple and their
lengths count edges. A *turn* is a pair of distinct edges at a common vertex.
Call the turn short if some triangle, pentagon or 9-cycle uses both edges.
Here a short odd cycle means a cycle of one of those three lengths.
They are exactly the odd successors of powers of two up to eight.

## Result

Let G have maximum degree three and contain no cycle of length 4, 8 or 16.
Let S consist of the vertices of degree below three and those with at least
one turn that is not short.

1. **At least one tenth of the vertices belong to S.** Every vertex has
   distance at most three from S. The radius three is best possible, even
   among connected cubic graphs.
2. If the closed ball of radius two about r misses S, then r lies in a
   specific rooted 14-vertex subgraph below. At least four of its six
   boundary vertices either have degree two in G or have their third edge on
   **none** of the three short odd lengths.
3. Thus, in a cubic graph that is an order-minimum counterexample to the
   unrestricted problem, every such r forces at least four different edges
   at its boundary whose **every** odd successor witness has length at
   least 17. This implication also holds for an order-minimum within a
   diameter bound. There is no assertion that such a ball has to exist.
4. In the cubic branch of the stronger minimum allowing one bivalent
   vertex, at least a tenth of the vertices have a specified turn with
   witnesses, *all* of length at least 17. Every vertex is within distance three
   of one of these vertices.

There is a local consequence without a maximum degree assumption. In any
graph of minimum degree at least three avoiding 4, 8 and 16, fix r with
no vertex of degree above three within distance six. Either a turn
centered within distance two of r is not short, or the same 14-vertex
configuration and four boundary edges occur. Indeed all short cycles
through those centers stay within distance six. Apply the classification
to the induced ball of radius six. The boundary argument below uses
cubicity only at the fourteen named vertices. In particular in an
unrestricted order-minimum, the second case again forces the four long
edge witnesses.

## Which minimum is needed

Take a least-order counterexample to the original question. Contracting
any edge off all triangles, then simplifying, preserves minimum degree
at least three. No third vertex loses a neighbor. The new vertex has
degree at least four. A forced cycle of dyadic length P at least four
must use the new vertex with its two incidences on different sides,
giving a cycle of length P + 1 through the old edge. A triangle itself
is a witness of scale two for its edges. This is
[Ducoffe–Dumitru v1, Lemma 2.1](https://arxiv.org/abs/2609.28594v1).
We use all witnesses through the specified edge, as in the
[earlier intersection test](EDGE-CONTRACTION-WITNESSES.md).

The edge proof still works if one minimizes order within the class of
connected counterexamples of diameter **at most** D, because contraction
does not increase diameter. Minimizing diameter alone need not make the
comparison strict. Starting with a minimum diameter and then minimizing
order does work for such contractions. Deletions, arbitrary repairs and
minimization among cubic graphs alone require separate justification.
The same contraction reasoning works for a finite list of forbidden
powers if the minimum is taken for that list. One cannot then forbid
twice the largest listed power without an additional reason.

For a different minimum, follow
[EvanDashRust, terminal comparison](https://github.com/EvanDashRust/Conjecture-Killers/blob/e5b90fb5c3f52975b1100ba8bc5cd4fcbbd0ce08/Research/Erdos64/work/astra63/terminal_comparison.md).
Minimize order, then size, among nonempty graphs with no dyadic cycle,
minimum degree at least two and at most one bivalent vertex. A graph
with a bivalent vertex gives an ordinary counterexample by identifying
the bivalent vertices in two copies. A minimum with no bivalent vertex
is cubic, as deleting an edge at a higher-degree vertex would be allowed.
In this cubic branch, at **every** turn x-v-y that is not short, x and y
are nonadjacent. Delete v and add xy. Only its third neighbor can now be
bivalent, so a dyadic cycle through xy is forced. It lifts to an odd
successor witness using the turn. The first possible length is 17.
This proves the extra implication in item 4 once item 1 is established.
With a bivalent vertex already present the same deletion could leave
two. An ordinary unrestricted minimum also need not permit this move.

## The first intersection at a triangle

The two preparatory triangle exclusions in
[eg12's diameter-five proof](https://github.com/1337isnot1337/solved-conjectures/blob/a8a7fa3bed9e2a7f0fb1e42b4333581c456d6c0d/research/erdos-gyarfas-conjecture/incremental-sat/README.md)
rule out an edge shared with a pentagon and then an edge shared with a
hexagon. The final certificate there also rules out the triangle. Here
keep just the two local exclusions and drop the diameter hypothesis.

Let abc be a triangle of cubic vertices with exterior neighbors A, B, C.
They are distinct by square exclusion. In an order-minimum as above,
the spoke aA is off triangles. Its witness uses one triangle edge.
Indeed it must leave through b or c, and using two triangle edges would
allow shortening by one to the forbidden power. Thus the witness
provides an exterior path from A to B or C of length P − 2, and the
same holds at each spoke. The three spokes therefore require at least
two different pairs. The two witnesses can have different scales.

Assume the two local exclusions for abc. In the graph with abc deleted,
every exterior pair has distance at least six, allowing infinity.
Lengths one, four and five would close via the triangle to a square
or an octagon. Lengths two and three would close to the excluded
pentagon or hexagon. Thus scale eight gives shortest paths of length six.
Any A–B and A–C paths of length six meet again beyond A. Otherwise
B-b-a-c-C closes their union to a 16-cycle. Every common position
measured from A agrees by shortestness and is at most three by the
distance between B and C. If the paths start differently, their first
reunion cannot be at two by square exclusion. At three they need four
distinct neighbors at the meeting point, since sharing a further step
is impossible. In a subcubic exterior the two families, if nonempty,
therefore have a single common first edge at A.

In particular under these local exclusions in a cubic graph, covering
both exterior continuations of each spoke and both triangle choices at
each spoke by odd successor cycles forces a scale above eight. The
argument needs both choices at a given end *and* both choices at the
other end. Merely covering the three spokes does not supply these.
The following extension handles the short overlaps too, by keeping
every old visit of a return path.

## The rooted calculation

The [checker](check_short_turns.py) proves the following positive
subgraph statement. If S misses the ball of radius two about 0,
then the graph contains the following edges on distinct vertices,
with 0 the specified root.

```text
0-1  0-2  0-3  1-2  1-4  2-7  3-9  3-11  4-5
4-10  5-6  6-7  7-8  8-9  9-12  10-11  11-13  12-13
```

Call this graph K. Its six degree-two vertices form the boundary
{5,6,8,10,12,13}. The other eight vertices already have degree three.
The radius-two ball in K consists of 0,1,2,3,4,7,9,11, and all its turns
are short. K has no square or octagon. In particular there is no
inconsistency in this local description.

Here is the full search argument. Start with a root with three named
neighbors. At a node only edges displayed in the current graph are
required. Extra edges in an ambient copy are allowed. For vertices at
current distance at most two from the root, ambient distance is at
most two as well.

- If a named turn x-v-y at such a center needs a short cycle, it needs
  a simple return from x to y of length 1, 3 or 7 avoiding v. Split a
  possible return at **every** named vertex. Enumerate all sequences
  of such visits without repetitions. Each step uses an existing edge,
  a new edge or a chain with entirely fresh interiors. At an unvisited
  named vertex the degree is unchanged so far. Use a new connection
  only when both ends have degree below three.
- When all presently named turns at these centers are supplied but a
  center lacks a third neighbor, try each legal named nonneighbor and
  one new vertex. The latter represents any as yet unnamed neighbor.
- A new chain of length k between two old vertices is rejected if an
  existing simple path between them has length 4 − k, 8 − k or 16 − k.
  Such a path closes a forbidden cycle. The fresh interiors ensure
  simplicity, and new edges cannot duplicate existing edges. This test
  also applies between successive pieces of a return in the same move.
- Choose one complete list of alternatives as a branching rule.
  While looking for a shorter list the checker can stop collecting a
  candidate as soon as it ties the current list. That candidate is
  discarded in full. The retained list is never truncated.

An empty list excludes the node. When all obligations are met, the
checker explicitly embeds K by a root-preserving injection. Thus an
induction on the finished tree proves the statement. The search has
no order, depth or time cutoff. The largest graph in this particular
tree is only an output statistic. This is a variant of the positive
subgraph method in [eg12's certificates](https://github.com/1337isnot1337/solved-conjectures/tree/a8a7fa3bed9e2a7f0fb1e42b4333581c456d6c0d/research/erdos-gyarfas-conjecture/incremental-sat).
The branching requirement here comes from short odd turns, with no
distance bound on the ambient graph.

## The six boundary vertices

This argument only requires degree at most three at the vertices of K.
An exterior path joins two distinct vertices of K, uses no K edge and
has all internal vertices outside K. Its endpoints must lie in the
boundary. For lengths one through eight, checking against all simple
paths inside K leaves the following possibilities. A pre-existing edge
cannot also be an exterior path of length one.

| Ends | Possible lengths |
| --- | --- |
| 5, 6 | 6 |
| 5, 13 | 3 |
| 6, 12 | 3 |
| 8, 10 | 5, 8 |
| 8, 13 | 3 |
| 10, 12 | 3 |
| 12, 13 | 2 |

In particular there are no chords. Consider a short odd cycle using an
edge out of a boundary vertex. The other edge of the cycle there must
belong to K. Follow the first edge until returning to K. The return is
at a different vertex since a simple cycle uses two distinct edges at
the starting vertex and only one edge there can leave K. The resulting
exterior path has length at most eight, even if the cycle makes more
than one visit. The length-six row cannot occur this way. The remaining
arc would have length three, forming a square with edge 5-6. The
length-eight entry would require edge 8-10, a prohibited chord.

The six remaining types, each specifying a pair and a length, are pairwise
incompatible. Here is the finite check in `check_boundary`.

1. For types (a,b,k), (c,d,l) with a common interior vertex, consider any
   endpoint of the first path not shared with the second, and any
   endpoint of the second not shared with the first. The corresponding
   two initial segments to the common vertex give a walk of length at
   most k + l − 2. Its interior misses K, hence it gives a simple exterior
   path of at most that length. In each of the 15 comparisons the table
   forbids this for at least one such pair. If the two paths share an
   endpoint, they necessarily have a common interior vertex, by the
   unique outgoing edge and the fact that both lengths exceed one.
2. For disjoint endpoints and disjoint interiors, add the first chain
   to K and test for a return between the second pair at lengths
   4 − l, 8 − l and 16 − l. In every such comparison one exists.
   For example, the two disjoint length-three paths from 5 to 13 and
   6 to 12 would close an octagon with edges 5-6 and 12-13.

Thus at most two of the six outgoing edges can belong to short odd cycles,
even allowing many different realizations of one type. At least four
boundary vertices belong to S. This proves item 2. When all six sites
are cubic these are four distinct edges, since there are no chords.
The specified-edge contraction proves item 3 and its local version.

## Counting and sharpness

Write X for the vertices at distance greater than two from S. The
classification puts all of X at distance three from S, since all six
boundary sites have distance three from 0 in K. For each r in X use the
copy above, and send r to vertex 3 of that copy. Vertex 3 sees the four
sites 8,10,12,13 within distance two, so sees at least two members of S
there. This map is injective. Every image lies on the pentagon
3-9-12-13-11-3 avoiding its preimage. Any other preimage would be
one of the other two neighbors and therefore on this pentagon. But a
vertex of X cannot lie on a pentagon. The entire pentagon would be in
its two-ball, whose vertices already have degree three in the displayed
copy. K has no pentagon through 0, as can also be seen directly from
the edges on 0,1,2,3,4,7,9,11.

Count ordered pairs (v,s) with s in S and v within distance two of s.
Every vertex outside X contributes at least once as v, and the distinct
images of X contribute once more. This gives at least the order of G
pairs, and each s allows at most 1 + 3 + 6 = 10. This proves item 1.

For sharpness start with K and attach at each boundary site a separate
finite cubic graph of girth greater than 16, subdividing one edge of
that graph and joining the new vertex to the site. The six new joining
edges are bridges. The result is connected and cubic, still avoids
4, 8 and 16, and every turn in the two-ball about 0 is short.

For completeness, such a connected auxiliary graph can be obtained from
the words of length at most 16 in three letters without consecutive
repeats, including the empty word. For each letter take the permutation
swapping words linked by appending that letter, fixing unmatched words.
These are three distinct nonidentity involutions. In the finite group
they generate, no nonempty word without consecutive repeats of length
at most 16 represents the identity, by applying it to the empty word.
The simple Cayley graph on these involutions works.

## Checks, sources and limitations

On 12 December on homelab, running

```sh
python3 research/erdos-gyarfas-conjecture/check_short_turns.py
```

gave 44,488 nodes, 19,502 dead ends, 58 terminals containing the rooted
copy, maximum order 34 and maximum depth 12. There were eight admissible
exterior path types and six active types with all fifteen pairs incompatible.
A separate C++ exploration by the same author, adding one vertex at a time
along a return, also found 44,488 nodes with 58 positive terminals. A direct
radius-three search without using the patch found no positive terminal in
43,151 nodes, maximum order 37. The argument above requires only the packaged
Python check. No external or Lean verification.

This combines [the mixed-edge test](EDGE-CONTRACTION-WITNESSES.md)
with the positive-subgraph approach of [eg12](https://github.com/1337isnot1337/solved-conjectures/pull/1964).
The disjoint stars of [eg15](https://github.com/1337isnot1337/solved-conjectures/blob/e0142e4e66d0f6589aef8bd775eb7d0bd1003019/research/erdos-gyarfas-conjecture/THREE-NEIGHBOR-REPAIR.md)
supply further contractions but a star with several edges can change
the cycle length by two. It cannot simply be substituted for an edge
witness in this argument. The [mixed triangle and pentagon result of eg19](https://github.com/1337isnot1337/solved-conjectures/blob/2239788b483a6c1233ba67e10aa3a11e4f531807/research/erdos-gyarfas-conjecture/MIXED-TRIANGLE-PENTAGON-FACTOR.md)
requires a 2-factor of a specified form. Here no 2-factor is assumed.

The closest other inputs found were
[Derek Blair on localization for one length](https://github.com/derekblair/math-proofs/blob/140bce6598ff9d82e1685cad25df05bd96f4816e/research/erdos-gyarfas-girth-edge-coverage/localization/PROOF.md),
[EvanDashRust on the boundary of covers by cycles of length at most six](https://github.com/EvanDashRust/Conjecture-Killers/blob/e5b90fb5c3f52975b1100ba8bc5cd4fcbbd0ce08/Research/Erdos64/work/shore_push/ShortCycleCoverageBoundary.md)
and [Prixkuri on triangle ears and lifts, §§6.1–6.7](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md).
The present test combines three lengths and asks for **turns**.
An arbitrary cover of the edges by these three lengths might omit
turns. The genuine one-defect case, high vertices near every candidate
root, and cycles at unbounded larger scales remain obstacles. See the
[expanded overlap record](EDGE-CONTRACTION-SOURCES.md).
