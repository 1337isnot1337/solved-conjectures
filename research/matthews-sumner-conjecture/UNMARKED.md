# Every cyclic four-edge cut must have a mark on each side

Consider the auxiliary matching question for
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
Write $K$ for a smallest finite simple cyclically 4-edge-connected
cubic graph with a matching of three edges lying on no dominating
cycle. Mark those edges. All paths, systems of paths and cycles
used as witnesses must dominate the indicated graph, meaning that
their vertices must meet every edge.

**Theorem.** On each side of any cyclic four-edge cut of $K$ there
is an internal marked edge.

We use two conclusions from **A prescribed edge on a minimal side of a
four-edge cut**. All smaller simple cyclically 4-edge-connected cubic
graphs admit a dominating cycle through any one, two or three distinct
edges unless three form a star. All admissible four-terminal fragments
of order at most $|V(K)|+1$ satisfy the
[three four-terminal conditions](https://github.com/1337isnot1337/solved-conjectures/blob/246e97038ce8b9c02fae4c4963de9432aee99883/research/matthews-sumner-conjecture/ONE-CUT.md#statement).

## Four-port pieces

A set in a subcubic graph has intrinsic boundary three times its size
minus twice the number of edges it induces. For any proper vertex set
in $K$ having at least two vertices on each side this is at least
four. We use pieces induced by sets of boundary four. Each such piece
here has at least two vertices and at least two outside it. If its order
is two it is just an edge. Otherwise it has even order at least four
and its four link ends, called ports, are distinct. Deleting a vertex
with two or more links would contradict the boundary bound. Thus it is
an admissible four-terminal fragment. If it has order four it is a
square.

A split means a two-edge cut inside a piece separating two ports from
two. The two new pieces again have boundary four. If an original piece
has order at least four, on any two-vertex part of a split each vertex
has one original port and one end of a splitting edge.

We use two simple closures.

* Gluing two admissible four-terminal fragments by any matching of the
  four ports between them gives a simple cyclically 4-edge-connected
  cubic graph. Each fragment has internal edge connectivity at least
  two. Indeed on a side of a cut with at most two terminals use the
  boundary bound, or degree at least two for a singleton. A cut
  splitting both fragments thus costs at least four. A cut splitting
  just one obeys its boundary bound on the side contained in it.
* Given a partition of the four ports into pairs, add two adjacent
  vertices, joining each to one pair. This is cyclically 4-edge-connected
  unless a split exists for that partition. A nontrivial cut of size
  at most three must separate the new vertices. With one old vertex on
  one side that cut has size at least four. With at least two old
  vertices on each side it must keep both pairs with their assigned
  new vertices, so exactly two old edges cross.

A piece of order greater than four has at most one partition with a
split. Two different partitions would give four nonempty intersections
each with one port. The sum of the two cut sizes is four, so the sum of
the internal boundaries of each two opposite intersections is at most
four. Each intersection has internal boundary at least two, with
equality only for a singleton by the intrinsic boundary bound.
Thus the whole piece would have order four.

## Paths in a piece with one internal mark

Consider a piece $C$ with one internal edge $e$ required, with its
ports grouped as $p,q$ and $i,j$. In this section a pairing means
two vertex-disjoint paths pairing the four ports, dominating $C$
and using $e$. Call a pairing across if it joins $p,q$ separately
to $i,j$. A path is full if it visits all four ports. We need the
following facts for pieces of order at least four with at least
four vertices of $K$ outside them.

1. From either of $p,q$ there is a path to one of $i,j$ through $e$.
2. For at least one of $p,q$ such a path can visit the other of
   $p,q$ as well. If there is no pairing across, both choices can.
3. If no pairing exists at all, either of $p,q$ admits a full path
   through $e$ to one of $i,j$, provided at least four vertices of
   $K$ lie outside $C$.

For the first two statements, subdivide $e$ at $t$ to get a piece
$L$ with five ports. It still has boundary at least four on every
set of at least two vertices. Indeed a set including $t$ gains at
least one over the old boundary on removing $t$ and restoring $e$.
Add $z$ adjacent to $i,j$, leaving terminals $p,q,t,z$.

We may use the four-terminal conditions for requests visiting $z$.
Here is the verification even when this last addition makes the
fragment inadmissible. Every violating set of at least two vertices
consists of $z$ and a set $W$ of boundary four in $L$ containing
$i,j$. Take such a $W$ maximal by inclusion. It contains no further
port. If it contained $r\ge3$ ports its complement would have
boundary $9-2r$, impossible since for $r=3$ it contains two distinct
ports, and for $r>3$ no nonempty set has such small boundary.
Contract $W$ together with $z$ to one terminal. The two external
neighbours are distinct since otherwise adding their common vertex
to $W$ would violate the boundary bound in $L$. A violating set in
the contraction would give a larger choice of $W$ by lifting.
The resulting fragment is admissible.

Any witness visiting the contracted terminal lifts. For an internal
passage pair the two outer links of $W$ separately to $i,j$ in $W$,
which is possible by condition 1, and connect through $z$. For an
endpoint arriving on one link use a full path in $W$ to one of
$i,j$ by condition 3 and end at $z$. For $|W|=2$ use both singleton
paths for a passage, or traverse the edge to end at $z$. All needed
fragments have at most $|V(K)|+1$ vertices in the applications below,
where $C$ has at least four vertices outside.

Now condition 2 gives a path from $p$ to $z$ through $t$ and similarly
from $q$. Condition 3 gives at least one of these pairs a path through
both remaining terminals. A path between $p,q$ through $t,z$ would
give a pairing across by cutting at $z$. When this is impossible,
both pairs $p,z$ and $q,z$ admit full paths by condition 3. Cutting
off $z$ and undoing the subdivision proves statements 1 and 2.

For statement 3, a square always has a pairing through its mark, so
at most one partition can have a split. For either specified $p$,
choose one of $i,j$ so that the partition grouping it with $p$ has
no split. In the adjacent-vertex closure prescribe $e$ and both
edges from their new vertex to this pair. The other new vertex must
be omitted since otherwise we would have a pairing. Both its
neighbours in $C$ are visited. This gives the full path.

For a two-vertex piece with the groups each incident once to each
vertex, using the edge gives a full path from either prescribed
port to the opposite group, interpreting full as covering both
vertices. We use this convention also for unmarked two-vertex pieces.

## Reducing an unmarked side

Suppose $S$ is a side of a cyclic four-edge cut without internal
marks. Write $B$ for its opposite side. If $S$ has order greater than
four, replace it by a square with any deficient pairs of $S$ opposite.
This is possible by condition 3. Keep the marked links. The smaller
cubic graph has a dominating cycle through the marks. This cycle
must use links since each side contains edges. With all four links,
choose a pairing of $S$ different from the pairing on $B$ by condition
1. With two links adjacent on the square use a full path on $S$.
With two opposite links use a path visiting the same intermediate
port as the passage on the square, by condition 2. The other link is
already covered on $B$. Thus the cycle lifts, a contradiction.

Hence $S$ is a square. Close $B$ by adjacent vertices assigned the
opposite pairs of the square. If there is no split for this partition
the closure gives a smaller cubic graph to which the requests apply.
The projected marks cannot form a star, since each new vertex has
just two old links and their ends in $B$ are distinct. If both new
vertices are used separately choose a compatible pairing of the
square. If they are used together their two links correspond to
adjacent square vertices, so take a full path. If one is omitted,
both its old neighbours are visited, so a path between the opposite
ports of the square works as well. This again lifts the cycle.

There is therefore a split $C,D$ of $B$. Write $p,q$ for the two
direct links between $C,D$. The two links of $S$ to $C$ meet
opposite vertices of the square, and the other two lead to $D$.
Each of $C,D$ whose opposite piece has at least four vertices either
has an internal mark or has a marked link to $S$. Otherwise its union
with $S$ would be an unmarked side of a cyclic four-edge cut of order
greater than four.


## No marked link at the square

Remove $S$ and join its two links on $C$ to its two links on $D$
in either order, keeping $p,q$ in place. If both pieces have order
at least four, each choice gives a smaller simple cyclically
4-edge-connected cubic graph by the gluing observation. When one
piece, say $C$, has order two and the other has order greater than
four, at least one choice also works. Indeed these are the two
adjacent-vertex closures grouping $p,q$ separately with the other two
ports of $D$, and only one partition can fail.

If any link at $S$ was marked then the new cycle can be required
to use its replacement. A replacement edge is required once even if
both its old links were marked. The projected requests cannot form
a star, since the two replacement edges are independent and the
surviving old marks are independent. With both new edges used, lift
them through $S$ by two disjoint edges of the square. With one used,
lift it by a path through all four vertices. Both lifts work because
each vertex in the first opposite pair is adjacent to both in the
second. Thus no link at $S$ is marked.

Here are the cases left out of this reasoning.

* If both pieces have order two, $B$ is a square. Its internal marks
  form a matching, so one of its two edge pairings uses them all.
  Match against a different pairing in $S$, using all four links.
* If $C$ has order two and $D$ is a square, we need only consider
  the case where both closures just described fail. Then the ends
  of $p,q$ in $D$ are opposite. Indeed each must be adjacent on that
  square to both of the other two ports. When the edge of $C$ is
  unmarked, use each of its vertices as a passage joining its two
  external links. We can choose an edge pairing on $D$ through all
  its internal marks and a different edge pairing on $S$, giving a
  cycle using all links. When the edge of $C$ is marked, traverse it
  between $p,q$. Use both links from $S$ to $D$, joined through a
  three-vertex path in $S$. Its omitted vertex has its remaining
  neighbour in $C$ visited. Any edge pairing on $D$ through its
  internal marks now works, since it pairs the ends of $p,q$
  separately to the two links from $S$. A marked edge of $C$ also
  precludes a marked link from $C$ to $S$.

These exceptional cases give a cycle directly.

## How the remaining marks can be placed

Each piece now contains an internal mark. This follows from the
unmarked-side bound above if both pieces have order at least four.
If $C$ has order two and $D$ has order at least four, the edge in
$C$ must be marked by that same bound. Then neither $p$ nor $q$
is marked by independence, leaving two marks inside $D$.

Group the ports on either piece into the two direct links $p,q$
and the two links to $S$. If both pieces have pairings through their
marks and at least one pairing is across, a cycle is obtained by
using $p,q$ and all four links at $S$. Indeed the two ways to join
the links on $S$ by disjoint edges allow us to avoid identical
pairings. When a piece has only two vertices we do not use a pairing
through its internal mark.

Suppose one of $p,q$, say $p$, is marked. Both pieces have one internal
mark and neither has order two by independence. Unless we have just
obtained a cycle, one piece has no pairing across. On that piece
take a path from $p$ to a square link through its mark and the end
of $q$ by statement 2. On the other piece use statement 1 for $p$.
Join by $p$ and a path through the whole square. This covers $q$
and gives the desired cycle.

It remains that neither direct link is marked. Let $C$ contain one
internal mark and $D$ two. It suffices to find a path through both
marks of $D$ from a direct link to a square link, in any of the
following situations.

* If $C$ has no pairing across we can match either direct link,
  covering the other on $C$ by statement 2.
* If $C$ has a pairing across we can prescribe one direct link that
  works by statement 2, say $p$. A path on $D$ starting from $p$
  suffices. A path starting at $q$ and visiting the end of $p$
  also suffices by statement 1 on $C$.

Again use a path through the whole square between the two links
selected. For a two-vertex $C$ either direct link works and both
vertices are covered.

## Obtaining the path through two marks

Call the two groups on $D$ the first pair $p,q$ and the last pair
leading to the square. If there is no split for these groups,
use the adjacent-vertex closure with new vertices $U,V$ respectively.

If either starting link works, prescribe the two marks and $UV$.
This gives the desired path. If a specific starting link $p$ is
required because $C$ has a pairing across, prescribe the two marks
and the edge from $U$ for $p$. When $UV$ is used we are done. If
both $U,V$ are used separately we get a pairing on $D$, already
sufficient. Otherwise $V$ is omitted. Then $D$ has a path joining
$p,q$ that visits the ends of both square links. Use the pairing
across on $C$ and join its two remaining links through a three-vertex
path on $S$. The link at the omitted vertex of $S$ is covered on $D$.

Now suppose there is a split. Call the resulting pieces $D_1,D_2$,
with $D_1$ meeting the first pair and $D_2$ the last. The piece $D_2$
contains at least one internal mark. Otherwise $D_2$ together with
$S$ would be an unmarked side of boundary four and order at least six,
with at least four vertices opposite. This argument applies at every
later split towards the square.

While both marks are in $D_2$, set aside the unmarked piece $D_1$
and continue on $D_2$, using the two splitting links as the new
first pair. If any piece has been set aside an eventual path may
start on either link of the current first pair. Indeed, work back
through the unmarked pieces in reverse order. In each one use
condition 2 from the incoming link to an outgoing link through
the other incoming link end. We can choose the outgoing link
arbitrarily, in particular $p$ on returning to the original first
pair. On a two-vertex piece use its edge to exit on the opposite
vertex, which covers both first-pair ends if this is the last step.
Thus all unused splitting links are covered. If we reach a piece
with no further split, the adjacent-vertex construction with $UV$
prescribed finishes the argument.

At a split where the marks are no longer together on $D_2$,
call the splitting links $s,t$. One mark is internal to $D_2$.
If the second is a splitting link, use it and a path through the
mark of $D_2$ to one of the last pair by statement 1. Extend
through the unmarked $D_1$ as in the preceding paragraph.

Finally suppose each of $D_1,D_2$ has one internal mark. With
either start allowed, from one of $s,t$ we can find a path on
$D_2$ through its mark and the other of $s,t$ to a last link, by
statement 2. Match it on $D_1$ by statement 1. In using these
statements the two-vertex convention still applies.

If the particular start $p$ is required, no piece has been set
aside, and $C$ has a pairing across. If both $D_1,D_2$ have
pairings through their marks and at least one is across their
respective two groups, joining along $s,t$ gives a pairing on $D$.
Indeed joining makes a separate cycle only when both pairings join
$s$ to $t$. This finishes that case. Otherwise the following
possibilities suffice.

* If $D_1$ has no pairing at all, use a full path from $p$ to one
  of $s,t$ by statement 3 or the two-vertex convention, then match
  it on $D_2$ by statement 1.
* In the remaining case $D_2$ has no pairing across. Use a path
  on $D_1$ from $p$ to one of $s,t$ through its mark by statement
  1. Match it on $D_2$ covering the unused splitting link, by
  statement 2 or the two-vertex convention.

Every construction gives a dominating cycle through all the marks,
proving the theorem.
