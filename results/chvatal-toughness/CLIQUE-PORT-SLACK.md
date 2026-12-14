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

## Proof of the fixed-orientation bound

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

## Exact criterion when endpoints may be reversed

There is a stronger result at the degree threshold r. Assume s>r and
every endpoint sees at least r vertices of S. Allow the prescribed paths
to be oriented in either direction. Then the graph obtained by retaining
only the path edges outside S, the actual cross edges and the clique
has a Hamilton cycle using all prescribed paths **if and only if**
not all path endpoints have exactly the same r-element neighborhood in S.
In particular, a single endpoint with more than r neighbors suffices.
For the original graph this is always sufficient; necessity applies to
a lift routing each gap through S, not to unrelated cross-path edges.

To prove it, make an abstract directed graph with s separator symbols and
r path symbols. Orient each path symbol; incoming arcs from S use its
entrance and outgoing arcs to S use its exit. Arcs between all ordered
pairs of separator symbols, including intermediate loops, are allowed.
Two independent Hall matchings give an initial cycle cover: choose
distinct incoming separator symbols for all paths and independently
choose distinct outgoing separator symbols. Each nonempty collection of
at most r path ends has at least r neighbors, so the matchings exist.
Match the remaining q=s−r separator sources bijectively to the remaining
q separator targets. Exactly q arcs of each cycle cover go directly
between separator symbols.

Minimize the number of cycles over all orientations and all these
directed cycle covers. The q direct arcs must lie on one cycle C:
if two lie on different cycles, swapping their successors joins those
cycles and both replacement direct arcs are legal. Let U be the q
distinct tails and T the q distinct heads of these direct arcs.
Any other cycle alternates between path and separator symbols. For a
path symbol on it, its exit misses all of T: otherwise swap its successor
with the successor of a direct-arc tail on C, merging the cycles.
Likewise its entrance misses all of U, by swapping the successors of
its separator predecessor and a direct-arc tail on C. Reverse the entire
other cycle and all its path orientations; this still has the same
minimum cycle count and leaves C untouched. Its former entrance now
also misses all of T. Since every endpoint misses at most q symbols,
this forces U=T.

If U=T, each separator symbol in U has both its cycle incidences among
the direct arcs on C. Thus C consists wholly of U and contains no path
symbol. Consequently, if the minimum cover has more than one cycle,
every path was outside C, and both of its ends see precisely S−U
(each misses at least q and at most q). This is exactly the exceptional
case. Conversely that case saturates the 2r available cycle incidences
on S−U, leaving U separated, as in the uniform example above. If there
is just one abstract cycle it contains s+r≥3 symbols, so it uses no
separator loop and expands to a simple Hamilton cycle in the original
path-and-clique graph. This proof does not require toughness.

**1-tough component corollary.** Suppose G has at least three vertices,
S is a clique, G−S has r≥1 components each Hamilton-connected (allowing
the trivial singleton and two-vertex cases), and every vertex outside S
has at least r neighbors in S. Then G is Hamiltonian if it is 1-tough.
Necessarily s≥r. If s=r, use the complete-interface construction.
If s>r and all vertices outside S have the same r-neighborhood R,
deleting R leaves the r exterior components and the nonempty clique
S−R, contradicting 1-toughness. Otherwise choose a spanning path in
each component so that the exception fails: make an exterior vertex
with more than r neighbors an endpoint, or make two vertices with
distinct r-neighborhoods endpoints. The latter may be from the same
component (use them both) or different components. Hamilton-connectedness
allows all these choices, using singleton vertices if necessary.
Thus the exact criterion supplies the lift. This is not the general
toughness conjecture; it requires both the clique and component linkage.
