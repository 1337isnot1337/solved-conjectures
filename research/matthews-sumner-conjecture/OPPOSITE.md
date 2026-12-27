# A forbidden request at one end of a sequence of three-edge cuts

This continues the investigation of the matching assertion in
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
Suppose $K$ has minimum order $m$ among simple cyclically 4-edge-connected
cubic graphs with a matching of three edges lying on no dominating cycle.
Call these edges marks. We use the smaller-order results of the
single-mark note and the consequence in **One marked edge on an
arbitrary side of a cyclic four-edge cut**. In particular each cyclic
four-edge cut misses all marks and has an internal mark on each side.
A cycle or path dominates if it visits a set meeting every edge.

## Requests at opposite ends

**Lemma.** Let $J$ be a simple 3-edge-connected cubic graph of order
less than $m$. Suppose two specified edges $p,q$ are separated by
every nontrivial three-edge cut, meaning that they are internal to
opposite sides. Then $J$ has a dominating cycle through $p,q$ and
any third edge $h$, unless these form a star.

A nontrivial cut has at least two vertices on each side. With no
nontrivial three-edge cut this follows from the smaller-order result
for cyclically 4-edge-connected cubic graphs. Otherwise the cuts are
nested from $p$ towards $q$ by the odd-cut argument in the single-mark
note. The end pieces are the smallest sides containing $p,q$
respectively. Form the successive factors as in **The two marks lie
inside the chain**, by contracting the two exteriors of a piece to
individual vertices, or the one exterior at an end. Each factor is
simple and cyclically 4-edge-connected. All cuts lift, and the factors
have order at least four by parity of the sizes of the sides.

A traversal of a side joins two of its three links by a path dominating
the side. A strong traversal also visits the end of the unused link.
From the $p$ end up to any cut, every link pair admits a traversal
through $p$, and at least two of the pairs admit strong ones. For the
first cut, use the two links and $p$ as requests in the end factor.
For strength use the local observation of the chain proof, which
deletes the contracted vertex and subdivides $p$, then applies the
four-terminal conditions. Further factors preserve the two strong
choices by that same observation, requiring at the incoming contracted
vertex a link common to two already available strong choices.

Here is the check that the ordinary choices persist. Require the
designated incoming link and the two prescribed outgoing links in the
next factor. The only possible star has the designated incoming link
going directly to the outgoing vertex, and the prescribed pair omits
it. In this case change the designation to either other incoming link.
The cycle then uses the two nondirect incoming links, a pair available
by induction without strength. The omitted direct link goes to the
outgoing boundary, so it needs no coverage within the enlarged side.
This proves the assertion and the same holds from the $q$ end.

If $h$ crosses a cut, choose a strong pair containing it on one side
and the same pair on the other. Otherwise take the factor containing
$h$. Require $h$ and at each end either the specified edge $p$ or $q$
itself, if present, or a link common to two strong choices for the
contracted exterior there. If these requests form a star, its centre
is an original vertex on $h$. Change a designation to a different
link at the same contracted vertex. There is a designation to change
since we have at least one cut. This removes the star. Expand the
cycle using strong choices except possibly at this changed vertex.
If the former designation was omitted, its original end is visited
via $h$, so ordinary coverage suffices. Repeated requests are counted
once. This gives the required dominating cycle.

## A side with two marks

Let $B$ be a side minimal by inclusion among sides of cyclic four-edge
cuts of $K$ containing two marks, say $f,g$. Denote its four ports
by $a,b,c,d$. The result excluding a split within $B$ shows that
the ports are independent and that there is no two-edge cut of $B$
separating them into pairs. Put $J=B+ab+cd$.

**Theorem.** Suppose $J$ has no dominating cycle through $f,g,cd$.
Then $B$ has a three-edge cut separating $a,b$ from $c,d$.
The smallest side containing $a,b$ among these cuts has no mark
internal to it or on its three links.

In $J$ a nontrivial cut of size at most three has an added edge
internal to each side, since otherwise one side has intrinsic
boundary at most three in $K$. It thus separates $ab$ from $cd$
and has size three by the result excluding a split. In particular
$J$ is simple and 3-edge-connected. There must be a separating cut,
since otherwise the smaller-order result applies to $f,g,cd$.
The cuts are nested, so let $S$ be the smallest side containing $ab$.
No mark can be internal to $S$, by the lemma with that mark and $cd$
as the two specified edges.

We recall two observations on sides of these cuts, in each case
including the added edge of $J$ when taking traversals.

1. On a side with no internal mark, every pair of links admits a
   traversal using the added edge, strong for at least two pairs.
   Every pair admits a strong traversal with the added edge optional.
   Indeed before the addition this side has intrinsic boundary five.
   Every subset of order at least three has boundary at least five,
   since one of boundary four would be a cyclic side without an
   internal mark. These are the five-port hypotheses used in the
   chain proof. The side of order three is a triangle after addition,
   with the same assertions.
2. On a side $T$ of order at least five with just one internal mark
   $g$, at least two pairs admit traversals through $g$ and the added
   edge. We explain the change in the one-internal-mark lemma of
   the chain proof. Contract the other side to $x$, and prescribe
   any link $\alpha$ at $x$ along with $g$ and the far added edge,
   say $cd$. The proof by propagation from $x$ works as written
   when $g$ crosses a later cut, or when its factor has a contracted
   far side. That far side has no internal mark, so observation 1
   applies. If $g$ is in the final factor, a star could only occur
   at $c$ or $d$, say $c$, with the incoming designation reaching
   $c$ and $g$ incident with $c$. When the incoming designation
   represents a processed part, change it to either other incoming
   link. As in the chain proof the only obstruction to ordinary
   expansion is if the omitted link is $\alpha$ itself running all
   the way from $x$ to $c$. If the incoming vertex was already $x$,
   the star likewise requires $\alpha$ to go to $c$. In that event
   $c$ has degree one in the original induced piece on $T$ before
   adding $cd$. Deleting $c$ from that piece leaves at least four
   vertices of intrinsic boundary four without an internal mark,
   since $g$ met $c$. This is impossible.

If both marks are on the links of $S$, use that pair strongly on
$S$ and through $cd$ on its unmarked opposite. If only $f$ is
on a link, use observation 2 on the opposite side, choosing a pair
containing $f$, and match this strongly on $S$. For an opposite side
of order three its triangle instead has a two-edge path using $g,cd$
through all vertices. The only omitted link there is incident with
$g$, so it cannot be $f$ by disjointness. All cases contradict the
hypothesis and prove the theorem.

## If either added edge is forbidden

Suppose $J$ has no dominating cycle containing $f,g$ and at least
one of $ab,cd$. Applying the theorem in both directions shows that
both end pieces are untouched by the marks. There is more than one
separating cut. No separating cut can contain a mark. Indeed, for
two marked links use observation 1 on the two sides. For one marked
link use observation 2 on the side with the other mark and a strong
traversal on the unmarked side. The side with an internal mark
cannot have order three since it contains an untouched end piece.

**Further consequence.** Whenever two separating cuts have a common
link their nested sides differ by just two adjacent vertices, neither
incident to a mark.

Let $W$ be the difference of the nested sides. It has positive even
order, with no original port. Its intrinsic boundary is six minus twice
the number of common links, so it is four and there is just one common
link $j$. There are two other links from each exterior to $W$. If
$W$ has order at least four, it is a proper cyclic side and contains
just one mark $f$, by minimality of $B$. If it has order two, it is
an edge and we suppose for contradiction that the edge is $f$.
The other mark $g$ is in an exterior $T$. Write $S$ for the unmarked
exterior.

On the side $S\cup W$ we obtain two strong choices through $f$,
with the added edge optional. At $W$ call the contacts with $T$
the right contacts. For a path through $f$ from a right contact to a
left contact visiting the remaining right contact, use this path and
extend it over a strong traversal of $S$ from that left link to $j$.
This supplies the pair of the chosen right link and $j$. By statement 2
under **Paths in a piece with one internal mark** in the unmarked-side
proof, at least one right contact works. If both work we are done.
Otherwise that same statement gives a pairing across the groups of
contacts, through $f$. Use this pairing and a strong traversal of $S$
between the two left links. This supplies both right links as a strong
pair, covering $j$ in $S$. For a two-vertex $W$ each vertex has one
left and one right contact, since the respective cut links have
distinct ends in a 3-edge-connected cubic graph at a nontrivial
three-edge cut. Either right contact works directly.

The opposite side $T$ has order at least five since it contains
$g$ and also an untouched end piece. Observation 2 gives two choices
through $g$ and its added edge. Joining on a common pair is impossible
by hypothesis. This proves the further consequence. The inference
about incidence uses the fact already proved that no mark crosses a
separating cut.
