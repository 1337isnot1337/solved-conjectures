# Chvátal’s toughness conjecture: exact slack for a shared clique

**Status:** sharp sufficient condition for lifting a prescribed spanning
path cover across a single clique separator, and obstruction below that
condition in the uniform missing-neighbor model. Not a conjecture
resolution or toughness lower bound. Self-audited only; no priority claim.

Let S be a clique of size s and suppose that G−S has a prescribed
spanning cover by r≥1 disjoint paths. Choose an orientation for each path,
writing a_i for its entrance and b_i for its exit; a_i=b_i is allowed
for a singleton. Suppose the r entrances have a matching to distinct
vertices of S, and each exit has at least r+1 neighbors in S. Then G has
a Hamilton cycle that uses every edge of every prescribed path, in the
chosen orientations.

In particular, if both endpoints of every path each miss at most q
vertices of S, then s≥r+q+1 suffices, with no restrictions on the pattern
of missing edges. For q≥1 this is best possible as a uniform statement.
For q=0 the complete-interface bound s≥r holds when the graph has at
least three vertices and the prescribed system can be placed cyclically
(the sole exceptional tiny instance is s=r=1 with a singleton path).

## Proof

Assign each entrance its distinct matched vertex σ_i in S. Create one
object for each oriented sequence (σ_i,a_i,...,b_i) and one dummy object
for each remaining vertex of S, using that vertex alone. Every object has
a distinct head in S; there are s objects, r real and s−r dummy.

For a real object put a directed arc to any object whose head is adjacent
in G to its exit. A dummy has directed arcs to every object; allow its
loop for the intermediate argument only. Thus every real row has at
least r+1 allowed successors, and every dummy row is full. There is a
permutation of allowed successors by Hall: a nonempty set of only real
rows has at most r rows and at least r+1 successors, while a set with a
dummy row has all s successors. Such a permutation is a cycle cover
with loops allowed.

Choose a cycle cover with as few cycles as possible. If two different
cycles contain dummy objects, swapping their dummy successors would merge
the cycles and remain legal. Hence all dummies are in one cycle. If
another cycle exists, take any real object x on it. There are s−r
distinct successors of dummy objects in the dummy cycle. As x forbids
at most s−r−1 successors total, it can use one of these, say the
successor of dummy y. Swap the successors of x and y; the new arc of x
is legal by choice, and the new arc of y is legal because its row is
full. Two disjoint directed cycles merge into one. This contradiction
proves that the minimizing cover is a single cycle.

There are at least two objects since some exit has at least r+1 distinct
neighbors. The final cyclic order therefore has no loop. Expanding real
objects back into their actual paths yields the Hamilton cycle: the final
arc from a real object is an actual exit-to-head edge, and an arc from a
dummy is an actual edge between distinct vertices of S. Since r≥1,
there are at least three graph vertices; even a two-object directed
cycle lifts to a valid simple cycle rather than two uses of one edge.

For the uniform corollary, s−q≥r+1 also makes the entrance Hall condition
automatic. At s=r+q with q≥1, take r independent singleton paths and let
their vertices see exactly the same r vertices of S, with all other S
vertices invisible to them. Any Hamilton cycle would spend both cycle
incidences of every one of the r accessible separator vertices on the
r singletons. There would be no cycle edge from these 2r vertices to any
of the extra q vertices, impossible. This is a port obstruction, not a
high-toughness counterexample. The complete-interface case with s=r
is the ordinary alternating construction (when r=s=1 use the single
clique vertex to close the nontrivial path).

The two sides of a separator may use this theorem jointly: take the
union of their prescribed path covers, let r be the **total** demand,
and test entrance matching and exit neighborhoods against the **same**
clique. Testing each side on its own does not account for this budget;
see [the torso obstruction](CLIQUE-SEPARATOR-OBSTRUCTION.md). The
underlying ingredients are Hall’s theorem and elementary directed
cycle-cover switches, not novelty claims about those methods. Compare
the broader but different semicomplete-digraph results in [Bang-Jensen
and Gutin, Digraphs, §6](https://www.math.ucdavis.edu/~saito/data/digraphs/bang-jensen-gutin_digraph-book.pdf).
