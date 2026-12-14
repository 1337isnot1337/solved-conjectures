# Three-edge cuts and pentagons in a smallest fragment failure

**Partial reduction for [#502](https://github.com/1337isnot1337/solved-conjectures/issues/502),
[ProofAtlas rank 478](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-thomassen-s-conjecture-on-hamiltonicity-of-4-connected-line-graphs).**
The [four-terminal reduction](FOUR-EDGE-CUT.md) gives a sufficient condition
for Thomassen's conjecture on Hamiltonicity of 4-connected line graphs.
We sharpen the structure of a smallest failure of that condition.

Recall that a fragment has four terminals of degree two and all other
degrees three. Use the intrinsic boundary

```math
b(S)=3\lvert S\rvert-2\lvert E(H[S])\rvert.
```

Admissibility means boundary at least four on sets of at least two
vertices. All paths or pairs of disjoint paths requested below must
dominate the graph in question, meaning that their union meets every
edge. The three conditions are

1. two different terminal pairings are realizable by disjoint paths,
2. any two terminals can be joined through any prescribed third terminal,
3. the endpoint pairs that cannot be joined through all four terminals
   form a matching.

Call the pairs in condition 3 deficient. Let $H$ be a smallest admissible
fragment failing any of the conditions. By the earlier descent, it has girth
at least five, no adjacent terminals, and every proper set of at least
three vertices has boundary at least five.

**Theorem.** Any cut of three internal edges separating two terminals
from the other two must have a three-vertex side. In that case conditions
1 and 3 hold in $H$. A failure of condition 2 must have one endpoint on
each side and request the other terminal of the larger side. In particular
no pentagon of $H$ contains two terminals.

Thus, if $H$ fails condition 1 or 3, **every** partition of its terminals
into two pairs gives a cyclically 5-edge-connected completion by the
adjacent-vertex construction in the earlier reduction. The same conclusion
holds if no two terminals have a common neighbor. This follows from the
[necessary three-edge obstruction](FOUR-EDGE-CUT.md#closing-the-remaining-fragment).

## The two sides

Write $A,B$ for the sides, with original terminals $a,b$ and $c,d$
respectively. Name the three cut edges or links $1,2,3$. Inside a side
use the same labels for their ends. Each side has boundary five, hence
odd order at least three. Call a side large if it has at least five
vertices. On a large side the two original terminals and the three link
ends are distinct vertices of internal degree two. Indeed removing a
vertex of internal degree at most one would leave at least four vertices
of boundary at most four. Call these five vertices the ports. No other
vertex has internal degree less than three.

Among the three link ends at most one pair is adjacent. Otherwise they
induce a three-vertex path. The complement of that path within the side
has boundary four, since its only incidences are the two original
terminals and two edges to the path. It must therefore be a single edge,
contrary to nonadjacency of the original terminals.

A path on a large side is called full if it visits all five ports.
As everywhere below it must also dominate the internal edges.

## Adding a vertex to a large side

Choose two ports $s,t$ of a large side $Q$. Add a vertex $u$ adjacent to
both. The four new terminals are $u$ and the three remaining ports.

If $s,t$ are nonadjacent, this fragment is admissible. For an old set
$S$ joined to $u$, its boundary changes by three minus twice the number
of $s,t$ in $S$. With both present the old boundary is at least five,
also for a two-vertex set by nonadjacency. A singleton joined to $u$
gives boundary at least four. If $s,t$ are adjacent, the only violating
set is the triangle $u,s,t$. Contract the triangle to a vertex $u'$.
The two neighbors outside the triangle are distinct by girth. Sets of
size at least two containing $u'$ lift to sets strictly containing the
triangle with the same boundary. Thus the contraction is admissible.

Either admissible fragment is smaller than $H$, so it satisfies all three
conditions. In the triangle case a request that **visits** $u'$ lifts to
one visiting $u,s,t$. For internal passage use the segment $s,u,t$ or
its reverse. At an endpoint enter at $s$ and finish via $t,u$, or
interchange $s,t$. We make no inference from an omitted contracted
vertex. Below a request requiring $u$ means a request at $u'$ followed
by this expansion if necessary.

Use this construction on $A$ with its original terminals $a,b$. All
statements apply equally on $B$ with $c,d$ and with the original terminals
interchanged.

* **Two pairings.** For any four ports at least two of their three
  pairings are possible. For any forbidden pairing add $u$ to one pair
  and join the other pair through $u$ by condition 2. Cutting at $u$ gives
  one of the two other pairings. In particular for any two links we may
  join $a,b$ separately to those links.
* **Paths to single links.** For at least two links $i$ there is an
  $a$ to $i$ path through $b$. Indeed for any two links add $u$ to
  those links and join $a$ to $u$ through $b$. Deleting $u$ gives
  one of the two choices. The same reasoning for a fixed link instead
  of $a$ gives a path to one of the other two links through either
  prescribed original terminal.
* **Two paths using three links.** Write $F(a)$ for the set of indices
  $i$ for which $a$ can be joined to $i$ while the other two link ends
  are joined to one another by a disjoint path, with $b$ visited.
  Write $F_0(a)$ for the options without requiring $b$. Then
  $\lvert F_0(a)\rvert\ge 2$ by the two-pairing assertion.
  For any given $i$, at least one of $F(a),F(b)$ contains an index
  different from $i$. Add $u$ to the other two links. By condition 3
  one of the pairs $a,i$ and $b,i$ has a path visiting all four
  terminals. Cutting it at $u$ proves the claim.
* **Full paths when choices are limited.** Let $i,j,k$ be distinct.
  Suppose $F(a)$ is contained in the singleton consisting of $i$.
  If $j,k$ are nonadjacent, there is a full $a$ to $i$ path. Add $u$
  to $j,k$ and join $a$ to $i$ through $b$. Visiting $u$ would give
  a different member of $F(a)$ after cutting. Omitting it forces both
  $j,k$ to be visited by domination. Consequently if $F(a)$ is empty
  at least two links allow full paths from $a$, since at most one
  pair of links is adjacent.

The following additional implication will handle pairs on the same side.
If $F(a)$ is contained in the singleton consisting of $i$, then either
there is a full path between two link ends, or **both** $a$ to $j$ and
$a$ to $k$ have full paths. To see this, add $u$ to $a,i$. A path
from $j$ to $k$ through $b,u$ is impossible, since it would yield
a different member of $F(a)$. If $a,i$ are nonadjacent, ask for the
path through $b$ alone. It omits $u$, so visits $a,i$, as desired.
If $a,i$ are adjacent, $j,k$ is a deficient pair in the contracted
fragment. Therefore each of $j,k$ has a path to $u'$ visiting all
four terminals by condition 3. Expanding and then removing $u$ gives
full paths to one of $a,i$ from each of $j,k$. A path ending at $i$
already joins two link ends. This proves the implication.

## When both sides are large

**Condition 1.** Pick two links. On one side take a pairing of the
original terminals to the link ends that visits the unused link end as
well. Such a choice is possible for at least two of the three choices
of link pair. Indeed add $u$ to the two original terminals and use
condition 3 among the three pairs of link ends to get a path through
$u$ and the remaining link end. Cut at $u$. On the other side use the
two available pairings for these four ports. Gluing with the two links
gives distinct pairings in $H$, since the first side just extends each
link to a different terminal. The unused link is dominated.

**Condition 2.** For $a,b$ as endpoints use one of the two link pairs
just obtained on $A$ and on $B$ join its ends through the requested
terminal. At least two of the three pairs work on $B$, since each
link end can reach at least one other through that terminal. Thus there
is a common choice.

For $a,c$ as endpoints, request $b$. If $F(a)$ is nonempty, choose
one index in it and a different one in $F_0(c)$. Gluing along all
three links gives a single path. Indeed it starts using the index
from $a$, returns on the third link and ends using the index from $c$.
If $F(a)$ is empty, at least two links allow a full path from $a$.
At least two admit a path from $c$ through $d$. Use a common link.
The two unused links are dominated on $A$. Interchange the sides for
the request through $d$.

**Condition 3.** Suppose $a,c$ is deficient. The argument with one
link shows neither $F(a)$ nor $F(c)$ is empty, and using three links
shows they cannot have different choices. Hence both sets are the same
singleton, say with member $i$.

The pair $a,d$ cannot also be deficient, since at least one of
$F(c),F(d)$ contains a different index. To see that $a,b$ is not
deficient, apply the additional implication on $B$ to $c,i$. A full
path between two link ends on $B$ suffices by joining $a,b$ separately
to those links on $A$. The alternative supplies full paths from $c$ to
both other links. At least one of those links also has a path from $a$
through $b$, contradicting deficiency of $a,c$. This excludes every
intersection of two deficient pairs, by symmetry.

## When a side has three vertices

Such a side is a path $a,g,b$ with links $i,k,j$ respectively. The
original terminals are the ends by nonadjacency. The two sides cannot
both be paths since each terminal has two nonterminal neighbors, requiring
at least eight incidences at nonterminals. Thus $B$ is large.

For condition 1 use links $i,k$ with the single vertex $a$ and the
edge $bg$ on $A$. These paths cover $A$ and two pairings are available
on $B$. For condition 2 with endpoints $a,b$, join $k$ to one of $i,j$
on $B$ through the requested terminal, using all three vertices on $A$.
In fact $c,d$ admit a path through all four terminals by joining them
separately to $i,j$ and traversing $a,g,b$. For $a,c$ through $b$
use the three links with $a$ attached to $i$ and $b,g$ joining $j,k$.
Choose an index other than $i$ in $F_0(c)$. This leaves only the
request from $a$ to $c$ through $d$ and its symmetric versions.

If $a,c$ is deficient, then $F(c)$ is contained in the singleton
consisting of $i$ by the same three-link construction. Also there is
no path from $c$ to $j$ through $d$, since it could be extended along
$b,g,a$. If $F(c)$ were empty, the full-path argument for link $j$
works unless $i,k$ are
adjacent on $B$. Such adjacency would give a four-cycle with $a,g$
and their two links, impossible.

Now $b,c$ cannot be deficient, since this would force $F(c)$ to be
contained in the singleton consisting of $j$. Neither can $a,d$ be
deficient, by the different-index property for $F(c),F(d)$. Finally,
apply the additional implication to $c,i$. A full path from $c$ to
$j$ is impossible. Thus there is a full path between two link ends
on $B$. If the two links are $i,j$, join them directly to $a,b$,
leaving $g$ unvisited. Its link $k$ is dominated on $B$. For either
other pair use all three vertices of the path side. Hence $a,b$ is
not deficient. This proves condition 3 and the exceptional-case claim.

## Pentagon consequence

A pentagon carrying two original terminals would be one side of the
cut in the theorem, since girth five excludes chords. The opposite
side would have to have order three. In fact order eight is impossible
for a smallest failure. On eight vertices the four terminals subdivide
four edges on four nonterminals. The four edges are all distinct and
different from the two unsubdivided edges by girth. This gives the
complete graph on four vertices before subdivision. The unsubdivided
edges are disjoint, since otherwise a triangle gives a cycle of length
at most four. Every terminal therefore belongs to two pentagons, one
for each triangle containing the edge it subdivides. This contradicts
the [two-pentagon exclusion at a required endpoint](FOUR-EDGE-CUT.md#no-two-five-cycles-through-the-endpoint).

The remaining cases include fragments with no three-edge separation and
the exceptional request on a three-vertex side described above. This
argument does not resolve the conjecture. It is a written reduction
without independent review or formal verification.
