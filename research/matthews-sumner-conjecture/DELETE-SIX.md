# Deleting the six ends of a failed matching

Consider a graph $K$ of minimum order among finite simple cyclically
4-edge-connected cubic graphs with three independent edges on no
dominating cycle, as in
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
Call the edges of the failed matching marks. A cycle or path system
dominates if its vertices meet every edge of the indicated graph.

**Theorem.** Delete the six ends of the marks. If the remainder is
disconnected it has exactly two components, and every deleted vertex
has one neighbour in each component.

We also obtain restrictions on paths within the components. We use
the preceding results that the marks are induced, that every cyclic
four-edge cut misses the marks and has an internal mark on each side,
and that a side holding one mark is a square or the six-vertex piece
in **Only two possible pieces opposite a minimal side with two marks**.
We use the four-terminal conditions for admissible fragments of
order at most $|V(K)|+1$.

## Counting incidences

For any vertex set its boundary is three times its order less twice
the number of induced edges, so it counts the edges to the rest of
$K$. Any set of at least three vertices missing all internal marks
and lying in a piece considered below has boundary at least five.
Indeed the complement has at least two vertices, and a cut of size
four would be cyclic by the forest formula.

There are twelve edges from the deleted vertices to the remainder.
No component is a singleton, by the one-missed-edge theorem. A
neighbour of a marked endpoint must have some neighbour that is
not a marked endpoint. Nor can a component consist of an edge.
Its two vertices would each have two neighbours among the marked
ends, belonging to two different marks by triangle-freeness. Some
mark would occur at both vertices, with its opposite endpoints
at them, forming a square. Each vertex would then be in a square
of one mark while adjacent to an end of another, contrary to the
square lemma of **A cycle missing just one edge, at a prescribed
neighbour**.

Thus there are at most two components. Suppose there are two,
$U,V$, in order of increasing boundary. Their boundaries are five
and seven, or six and six. For any mark the four edges out of its
two ends cannot all run into the same component. Adjoining both
ends to it would give a set of boundary at most three.

In the five and seven case each deleted vertex has at most one
neighbour in $U$. Otherwise adjoining it gives boundary four
with no internal mark. So five of the six deleted vertices each
have one neighbour in $U$, with their other neighbour off their
mark in $V$. Call the sixth vertex $s$ and its matched partner
$r$. Write $e=rs$ and denote the other marks by $f,g$.

In the six and six case exactly two of the four edges at each
mark run to each component. Indeed adjoining the ends of a mark
with three edges to one component gives boundary four there.
The enlarged side has at least six vertices, so it would be the
six-vertex piece. But one end of the mark still has an edge out,
whereas both ends of the mark in that piece have internal degree
three. A mark can have one end with both neighbours in $U$ and
the other with both in $V$. At most one mark can have this form,
since adjoining two such ends from different marks to $U$ gives
an unmarked side of boundary four.

## Two preparations

We give the path facts used to exclude the two unwanted distributions.
A contact denotes a specific edge leaving a piece, and we identify
it with its vertex in the piece when specifying a path.

**Five contacts.** In an unmarked piece of boundary five and order
at least five, every set of at least three vertices has boundary at
least five. Its contacts are distinct, since deleting a vertex having
two contacts would violate the bound. For each fixed contact $p$ at
least three of the four others can be joined to $p$ by a dominating
path. For any two candidates, add a vertex adjacent to the two.
The resulting four-terminal fragment is admissible by the
[five-port argument](https://github.com/1337isnot1337/solved-conjectures/blob/34df29a2978b8a1cdc596d7399110b60200f99ff/research/matthews-sumner-conjecture/PENTAGON.md#adding-a-vertex-to-a-large-side).
Use condition 2 between $p$ and the added vertex through either
remaining port, then delete the added vertex. The same five-port
argument gives two different pairings by disjoint dominating paths
on any four contacts. These applications are within the order
bound, as are the two-vertex additions below.

**Six contacts.** Let $T$ have boundary six with no internal mark.
Partition the contacts into three pairs. Denote one pair by $q,h$.
Assume each pair has distinct ends, and each vertex has at most two
contacts. At each of the other two pairs add a vertex joined to its
two ends, giving added vertices $X,Y$. We can use condition 2 in
the resulting graph with terminals $X,Y,q,h$ for any request
visiting both $X,Y$. In the applications $T$ has order at least four
and each subset of at least three vertices has boundary at least five.

Here is the possible exception to admissibility. If adding one of
$X,Y$ reduces a boundary to at most three, the old set must be a pair
of adjacent vertices incident with its two contacts. This gives a
triangle. With both added vertices, a violation needs all four
contacts and an old set of boundary at most five. An old singleton
cannot give this. If the old set contains $j\ge4$ contacts of $T$,
its complement in $T$ has boundary at most $5+6-2j$. With four
contacts in the set the complement contains the distinct ends
of $q,h$. With more, a nonempty complement cannot have so small a
boundary. The whole of $T$ has boundary six. This excludes the
violation with both vertices.

Contract each exceptional triangle to a terminal. The triangles are
disjoint since otherwise their union would violate the bound with
both added vertices, by submodularity. Neither remaining terminal
$q,h$ belongs to a triangle. Indeed at an old vertex of the triangle
an additional contact would give that vertex degree one in $T$.
In our uses the triangle comes from the two contacts to opposite
ends of one mark, hence from a square in $K$. A further contact at
one of those vertices goes to an endpoint of a different mark,
contrary to the square lemma. In the five and seven case below the
terminal $q$ is itself an added marked endpoint and has no contact
to either of the other marks.

By lifting sets, the contraction has boundary at least four on
every set of at least two vertices. There are no loops after
discarding internal edges of the triangles, and parallel edges
would violate this bound. A traversal of a contracted terminal
lifts through the two old ends and the added vertex between them.
For an endpoint enter through one old end and finish by the other
and the added vertex. This visits all three and proves the required
use of condition 2.

## Five and seven

Write $p$ for the contact of $U$ at $r$. The other four contacts
correspond in pairs to the two ends of $f$ and of $g$. There is
a mark among these two, say $f$, such that either of its ends can
be selected in advance and $p$ joined to its contact by a dominating
path in $U$. For $U$ of order at least five this follows from the
five-contact observation. At order three $U$ is a path, with
two contacts at each end and one at the centre. The two contacts
of a single mark cannot coincide by triangle-freeness. They cannot
be adjacent either, as this gives a square of that mark with the
end of the path adjacent to a different marked endpoint. Thus each
of $f,g$ has one contact at each end, and $p$ is at the centre.
The two-vertex paths suffice.

Put $`T=V\cup\{s\}`$, with boundary six. Take $q$ at $s$ on its
edge to $r$, and $h$ at the other neighbour of $r$ in $V$. The
remaining pairs come from $f,g$. Add $X$ at the contacts of $f$
and $Y$ at those of $g$. The six-contact observation applies.
The two ends within each pair are distinct, since $q$ is outside
$V$ and coincidence in either of the other pairs gives a triangle
in $K$. No vertex has three contacts since $V$ is connected and of
order at least three, and $s$ has one.

Obtain a dominating path from $q$ to $X$ through $Y$. Replace the
passage at $Y$ by the two actual contacts of $g$ with the edge $g$
between its ends. The end at $X$ uses one specified end of $f$,
which we keep. Continue over $f$ into $U$ at its other contact.
Use the path in $U$ to $p$, then the link to $r$ and $rs$ to
return to $q$. The two paths in the pieces dominate them, and
all six marked endpoints are visited. This is the forbidden cycle.

## Six and six with one mark forced across

Suppose $e=rs$ has its two other edges at $r$ going to $U$ and
those at $s$ going to $V$. Adjoin $r$ to $U$ and $s$ to $V$.
Both enlarged pieces are unmarked and have boundary five and
order at least five. As above choose $f$ among the other two marks
so that either of its contacts on the first piece can be joined
to $r$. In the second piece choose any contact of $f$. Pair $s$
and this contact separately to the two contacts of $g$, by the
five-contact observation. Connect across $g$ and use the opposite
contact of $f$ on the first piece as before. This also gives a cycle
through the three marks dominating $K$, proving the theorem.

## Restrictions in the remaining case

Each deleted endpoint now has one neighbour in each component.
Fix $e$ and number the ends of $f$ and $g$ by $0,1$ on both sides.
For each component form two tables with the choice of end at $f$
as row and at $g$ as column.

* Table $P$ contains a cell if its two contacts can be paired
  separately to the two contacts of $e$ by disjoint paths dominating
  the component.
* Table $Q$ contains a cell if its contacts can be joined by a
  dominating path.

Each row and column of $P$ contains an entry. In the six-contact
observation add $X$ on the $e$ pair and $Y$ on the $g$ pair.
Join either specified contact of $f$ to $Y$ via $X$ by condition 2.
Cutting at $X$ and deleting $Y$ gives the assertion for rows.
Interchange $f,g$ for columns. Also $Q$ is nonempty, by adding
$X,Y$ at $f,g$ and joining them via an $e$ contact.

No cell of $P$ in one component is opposite a cell of $Q$ in
the other, where opposite changes both indices. Such a pair of
cells would give a dominating cycle with $e$ used within the
first piece and $f,g$ across. In particular each $Q$ is contained
in a two-cell matching of rows and columns. This applies for each
choice of $e$. The case satisfying these restrictions and the
connected remainder both remain open.
