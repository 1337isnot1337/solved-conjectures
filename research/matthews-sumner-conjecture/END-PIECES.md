# Two minimal nonsquare sides cannot split the marks one and two

This is a reduction for
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
Suppose $K$ has minimum order among finite simple cyclically
4-edge-connected cubic graphs with a three-edge matching $M$ lying on
no dominating cycle. Call the three edges marks. A side of a cyclic
four-edge cut is minimal if it contains no proper side of any cyclic
four-edge cut of $K$.

**Theorem.** There is no cyclic four-edge cut disjoint from $M$ for
which both sides are minimal of order greater than four and one
contains one mark while the other contains two.

We assume such a cut exists, with sides $A$ and $B$ holding one and
two marks respectively. We use the earlier single-mark, two-mark and
chain arguments. We recall what they give, then prove a five-port
lemma and use a smaller cubic graph to obtain a contradiction. All
paths and systems of paths in a piece must dominate it, meaning their
vertices meet every edge. The marks on $B$ are $f,g$.

## The remaining chain

Label the ports of the cut on both sides by $a,b,c,d$ in corresponding
order. In $B$ they are independent. The side $B$ has girth at least
five, and each proper set of at least three vertices has intrinsic
boundary at least five, with boundary computed as three times the
order minus twice the number of induced edges.

By the two-mark argument just one partition, say $ab,cd$, can be
separated by three edges of $B$. In $J=B+ab+cd$ these separating cuts
are exactly the nontrivial three-edge cuts, and smaller cuts are
impossible. They are nested and there are at least two. The smallest
sides containing $ab$ and $cd$ are the end pieces $S,T$. We use these
letters for the induced pieces in $B$ without the two new edges.
By the chain argument no mark is on any separating cut and both
marks are internal to $R=B-(S\cup T)$. No dominating cycle of $J$
through $f,g$ can use even one of $ab,cd$.

On $A$ each of $ab,cd$ can be joined through its mark visiting either
of the two complementary ports, with a separate path for each visit.
Each cross pair $xy$, with $x$ among $a,b$ and $y$ among $c,d$,
allows exactly one extra visit, and each port fails to occur as
an allowed extra visit just once. In particular for each fixed $y$
we can choose $x$ so that $A$ supplies the other of $c,d$, since
otherwise that port would be missing twice. The analogous assertion
holds with the groups interchanged. Therefore a path in $B$ through
$f,g$ between the groups, visiting both originals of one group, is
enough if we can choose the endpoint in that group after fixing the
other endpoint. If all four ports are visited, any cross pair suffices.

## Two pairings with the fifth port visited

Consider an end piece $S$ of order at least five. It has five distinct
ports, namely $a,b$ and the ends $i,j,k$ of its three links to the
rest of $B$. Indeed removing a vertex of internal degree at most one
would violate the proper-set bound. The three link ends are pairwise
nonadjacent, since removing an adjacent pair would leave a smaller
side of the same kind containing $a,b$. In particular $S$ cannot
have order five, as it would then be a pentagon. The following lemma
is the extra condition needed when a link crosses two cuts.

**Lemma.** For either original port, say $a$, at least two of $i,j,k$
can be joined to $a$ while the other two link ends are joined by a
disjoint path, with $b$ visited and $S$ dominated.

It suffices to avoid any one partition, say $ai,jk$, by a pairing
of $a,i,j,k$ visiting $b$. If $a,i$ are adjacent remove both, replacing
them by the ends of their other two edges in the remainder. These
new ends are distinct and nonadjacent by girth. The remainder has
boundary five and order at least five, so all five ports are distinct
by the same deletion bound. A desired pairing on it extends to one
on $S$ by restoring the removed vertices at the ends of their
respective paths. Thus we have a piece $L$ with five ports, one to
be visited and four to be paired, with neither pair of the forbidden
partition adjacent. Keep the same labels for the ports after this
possible change. The boundary bound of five holds in $L$ on every
set of at least three vertices.

At order five, $L$ is a pentagon. Pair the two neighbours of $b$
through $b$ and the other two along their edge. This avoids the
forbidden partition since one of these pairs is adjacent.
At order at least seven no three ports of $L$ span a path, since
deleting them would leave a set of at least four vertices of boundary
at most four.

Suppress $b$ to an edge $e$, giving a four-terminal piece $H$. The
graph is simple by girth and both pairs $ai,jk$ are still nonadjacent,
since otherwise three ports would have spanned a path. Every set of
at least two vertices in $H$ has boundary at least four. For a set
containing both ends of $e$, restore $b$ and use the bound of five
on the enlarged set, whose boundary is one more. For a set not
containing $e$ internally we retain the bound of five for order at
least three.

Add $ai,jk$ in $H$ to form a cubic graph $D$. Every nontrivial cut
of size at most three must separate these new edges since otherwise
one side contains neither new edge internally. Such a cut has size
at least three. A side without $e$ internally has at least three
vertices, by nonadjacency of its assigned port pair, and therefore
has boundary at least five in $H$. Thus $D$ has edge connectivity
three and all its nontrivial three-edge cuts separate the new edges.

The proof of Theorem 1 in the single-mark note now gives a dominating
cycle of $D$ through $ai,jk,e$. For clarity, that argument needs the
stronger boundary bound only on a side of a separating cut that
does not contain the prescribed mark internally. Such a side here
is induced in $L$ and has boundary five. It satisfies the same bound
on all its sets of order at least three. Its two original ports are
nonadjacent. The [five-port pairing argument](https://github.com/1337isnot1337/solved-conjectures/blob/34df29a2978b8a1cdc596d7399110b60200f99ff/research/matthews-sumner-conjecture/PENTAGON.md#adding-a-vertex-to-a-large-side)
applies since the vertex additions stay below the four-terminal
order bound. Therefore any link pair can be traversed using the
assigned new edge, and at least two choices can cover the unused
link end. A three-vertex side has the same properties by inspection
of the triangle in $D$. If $e$ crosses a cut one can choose the
same pair containing it on both sides, strong on one. Otherwise
contract the maximal exteriors missing $e$ and prescribe $e$ and
a designated link or new edge at each end as in that proof, including
its star exception. The factor is smaller than $K$ and cyclically
4-edge-connected by lifting cuts. This gives the asserted cycle.
Cutting at $ai,jk$ and restoring $b$ proves the lemma.

## Choosing links

Use $i,j,k$ for the links of $S$ and $h,l,q$ for those of $T$,
and also for their ends when the side is understood. Each end piece
has order three or at least seven. If there is a large one call it
$S$.

For large $S$ choose $k$ so that a path from $k$ to either specified
one of $a,b$ can visit the other. For each endpoint at least two
links work by adding a vertex on any two links and using condition 2
from the endpoint to the new vertex through the other original port.
Hence the two sets intersect. Also, with all three links used, the
lemma allows us to end at either specified original port and visit
the other, avoiding any one forbidden partner for the endpoint.

At large $T$ add a vertex $z$ on $c,d$. Condition 3 gives a choice
of $l$ for which both of the following hold.

* Each link pair containing $l$ can be joined separately to $c,d$
  by disjoint paths covering the third link end.
* Either $h$ or $q$, specified in advance, admits a path to one
  of $c,d$ through the other two link ends.

Indeed a deficient pair among the three link ends prescribes its
opposite link for $l$, and a deficient pair consisting of $z$ and
one link prescribes that link. If both occur, the two prescriptions
agree since deficient pairs are disjoint. Cut the full paths at $z$.
For $l$ alone a path to one of $c,d$ without extra conditions is
available by condition 2. With all three links used, the lemma on
$T$ gives at least two possible partners for either endpoint,
visiting both originals.

For a three-vertex end $c,w,d$ take the centre link for $l$.
A single end link extends through the whole path to the opposite
port. With the centre link alone either endpoint is possible if the
two end links are covered outside. With all three links used each
original port can be joined to its own link, the centre being joined
to the other end. Both originals are visited, and there are two
different possible partner links overall. Each pair containing the
centre link can be joined separately to the two original ports
while covering all three vertices. If $S$ is also short choose its
centre link as $k$.

## Two-vertex differences

For any two nested separating cuts, the number of edges leaving the
difference of the two shores is six minus twice the number of links
common to the two cuts. This difference has positive even order,
with no original port. If there is a common link the proper-set bound
forces the difference to consist of two adjacent vertices. The cuts
must then be consecutive.

In particular the two end pieces have no link directly between them
since $R$ contains the four distinct endpoints of $f,g$. Suppose a
link of $S$ also crosses a later cut. Write $r,s$ for the adjacent
vertices in the difference just described. Each has one link to $S$
and one to the opposite side. Indeed both are incident to a total of
two links on each side combined, and if one of $r,s$ had two links to
$S$, adjoining it to $S$ would give a side of boundary four and order
at least four. The symmetric argument applies at the other end.

Neither $r$ nor $s$ can meet a mark. By the chain argument only the
edge $rs$ could be marked. If it is, contract the two exterior sides
in $J$ to vertices $P_0,Q_0$. The factor on $P_0,r,s,Q_0$ is a
complete graph on four vertices. The two cycles in order
$P_0,r,s,Q_0$ and $P_0,s,r,Q_0$ offer two strong traversals at the
cut towards $Q_0$ through $rs$, after expanding $P_0$ by a strong
traversal on $S$ with its added edge optional. The third link at
$Q_0$ is covered in either case by $r$ or $s$. On the opposite side
the one-internal-mark lemma of the chain note gives at least two
choices through the remaining mark and its added edge. The opposite
side has order at least five, since no mark lies in an end piece.
Joining on a common pair gives the forbidden cycle in $J$.
This proves the assertion, which also applies to $T$.


## A smaller cubic graph

Contract $S,T$ in $J$ to vertices $P,Q$, discarding loops. This
gives a simple cubic graph with edge connectivity three by lifting
cuts. The vertices $P,Q$ are nonadjacent, and every nontrivial
three-edge cut separates them. Subdivide the link at $P$ labelled
$k$ at $U$, the link at $Q$ labelled $l$ at $V$, and add $UV$.
Call the result $N$.

All nontrivial cuts of size at most three in $N$ isolate triangles
of the following kinds.

1. The two subdivided links may have the same end $z$ in $R$. This
   gives the triangle $U,V,z$.
2. If $k$ crosses a second separating cut there is a triangle $P,r,s$
   from the two-vertex difference just discussed. The analogous
   triangle may occur at $Q$.

Indeed if there are at least two old vertices on each side of such a
cut, projection gives a separating cut with no increase in cut size.
Hence $U,V$ are on the same side. If they are on the side of $Q$,
then the link at $P$ labelled $k$ must have crossed the projected
cut. Thus this cut isolates $P,r,s$ as asserted. The other case is
symmetric. A side with at most one old vertex has at most three
vertices and so must be a triangle if it gives a nontrivial cut
of size at most three. This is the first kind.

These triangles are disjoint. A common end $z$ is outside the
two-vertex differences at both ends since the subdivided links
pass over those differences. The two differences, if both present,
are disjoint by nesting and $|V(R)|\ge4$. Contract all these
triangles to single vertices. The result has order at least four.
Indeed $N$ has even order $|V(R)|+4\ge8$, and three disjoint
triangles would require at least ten vertices. The contracted graph
is simple and cyclically 4-edge-connected by lifting cuts. It is
smaller than $K$.

Require $f,g$ and the edge from $U$ towards $R$ along $k$, except
that with $S$ short we require $PU$ instead. If the edge is internal
to the first kind of triangle, require its opposite exterior link,
the one at $V$, instead. The two marks survive disjointly since they
avoid the triangles of the second kind and at most one meets $z$.
Thus the smaller-order result gives a dominating cycle through the
requests. Expand each visited triangle through all three vertices.
For a triangle of the first kind the expansion includes the required
edge because the opposite link is used. This triangle is always
visited. We obtain a single cycle in $N$ using the required edges.

The cycle may omit a whole triangle of the second kind. In this case
its three external neighbours are visited. The edges inside any such
omitted triangle still need to be covered. We account for them in
the expansion below.

## Lifting to the two sides

If $UV$ is unused, a triangle at $P$ or $Q$ cannot be omitted. For
example, omitting $P,r,s$ requires $U$ to be visited, which would
force use of $UV$. Thus in this case the cycle dominates $N$. It
uses $P,U$ and two links at the first end, and at least one of $Q,V$
since their edge is dominated. It therefore uses two links at the
second end. At that end use a traversal via $cd$ covering the unused
link. A pair containing $l$ allows this by construction. Otherwise
$V$ is omitted and the end of $l$ in $R$ is visited, so an ordinary
traversal via $cd$ suffices. At the first end take a strong traversal
with $ab$ optional, as in the chain argument. Replacing the passages
on the cycle by these two traversals gives the forbidden cycle in $J$.

Now suppose $UV$ is used. Each end uses one or three links. At a
large first end the link $k$ is used, and $P$ is either omitted or
pairs $i,j$ separately. With a short first end just one end link is
used and extends through all three vertices to the opposite original
port. At the second end a single link is either $h$ or $q$ via $Q$
or it is $l$ with $Q$ omitted. With three links the cycle uses $l$
and pairs $h,q$ separately at $Q$.

For the single-link case at a large first end we can extend $k$ to
either specified original port, visiting both. Ordinarily the other
two link ends in $R$ are visited because $P$ is omitted, so our choice
of $k$ suffices. At the second end the single-link choices give a
path to some $y$ covering the unused links by the same reasoning
when $Q$ is omitted, and by the choice of $h,q$ otherwise.

Here is the modification if an entire triangle at either end is
omitted. Say it is $P,r,s$. Then $i,j$ meet $r,s$ respectively,
and the two neighbours beyond them in $R$ are visited. Apply the
five-port lemma in $S$ to pair a chosen original endpoint with a
link other than $k$ and the other two links with each other, visiting
both originals. Joining these paths by the two links through $r,s$
and their edge gives a single path from $k$ to the chosen original.
This covers all edges at $r,s$, including those of the omitted
triangle that correspond to links of $S$. The same modification
works at a large $T$. At a short $T$ both three-link choices have
partner different from the centre link, so this modification works
there too. With a short $S$ the edge $PU$ was required, so no such
modification is needed at that end.

We finish by checking that the paths form one path through the two
marks, with the original ports covered where needed. The paths left
in $R$ by the cycle may include a single vertex if two link ends
coincide.

* With one link at each side, extend at the second end first. At
  a large first end choose the compatible $x$ for that $y$ and
  visit both originals. If both ends are short, the first endpoint
  is fixed and both originals there are visited. A single end link
  on the second side visits both its originals, and for a centre
  link one can choose the compatible $y$.
* With three links at the first end and one at the second, the path
  in $R$ from that single link reaches one of the three first links.
  Use the two available partners for the desired first endpoint,
  avoiding the link just reached as its partner. This joins both
  paths into one and visits both first originals. The first end in
  this case is large. With three links at the second end only,
  avoid the link reached there from the first end. For a large
  second end the lemma gives this choice and visits both originals.
  For a short one choose a partner different from the forbidden
  one among the two end links, again visiting both originals.
* With three links at each side, the three paths in $R$ either all
  run across or just one does. If all three run across, choose any
  available first partner, then forbid the second partner paired
  to it in $R$. If only one runs across, forbid its link on each
  side as partner. There are at least two choices per side. These
  choices give a single path visiting both originals on each side.

Thus in every case a path in $B$ joins to one through the mark of
$A$, covering the unused links. This contradicts the choice of $K$
and proves the theorem.

This argument does not treat all cyclic four-edge cuts or a graph
with no such cut. It does not prove the matching assertion or
Thomassen's conjecture.
