# Only two possible pieces opposite a minimal side with two marks

This concerns the matching assertion in
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
Let $K$ be a minimum-order simple cyclically 4-edge-connected cubic
graph with a matching of three edges on no dominating cycle, if one
exists. Call the edges of the matching marks. Suppose $K$ has a cyclic
four-edge cut. We use the results on an arbitrary one-mark side, on a
split within a two-mark side, and on requests at opposite ends.

**Theorem.** Let $B$ be inclusion-minimal among sides of cyclic
four-edge cuts of $K$ holding two marks. Its opposite side $A$ has
one of the following forms.

* A square with one edge marked.
* Two vertices joined by the mark and two disjoint three-edge paths
  between them, disjoint except at the endpoints.

In each case the four degree-two vertices of $A$ are the ports of
the cut. The second case has six vertices.

## Restrictions on paths

Label the ports on each side $a,b,c,d$ in correspondence under the
four links. Let $f,g$ be the marks of $B$. The cut has no marked
link. The ports of $B$ are independent and no two edges in $B$ split
them into pairs. Every proper vertex set of $B$ with intrinsic
boundary four and order at least three is a cyclic side containing
exactly one mark, with no mark on its boundary. Here the intrinsic
boundary is three times the number of vertices less twice the number
of induced edges, so it counts edges of $K$ leaving that set.

Paths and systems of disjoint paths in a piece are required to
dominate it and use all its marks. Domination means that their
vertices meet every edge. A pairing uses two such paths joining the
four ports in pairs. For a pair $p$ of ports let $I(p)$ consist of
the other ports individually possible as visits on a path with
endpoints $p$ in $A$. Put $p$ in $D$ if $I(p)$ has size two.

Suppose $A$ is neither of the pieces stated in the theorem. Then
there are at least two pairings on $A$ by the one-mark theorem. Each
port belongs to at least two of the three possible sets $I(p)$ by
the same theorem. Consequently $D$ has at least two elements.

* A pairing on $B$ is impossible since we could join it to a
  different pairing on $A$.
* If $I(p)$ contains a port $x$, then a path in $B$ with endpoints
  $p$ cannot visit the fourth port other than $x$ and the pair.
  Otherwise the two paths cover both unused links.

In particular, for $cd$ in $D$, no dominating cycle in $J=B+ab+cd$
contains $f,g,cd$. If it also used $ab$ it would give a pairing.
If it missed $ab$ it would still visit at least one of $a,b$.
By the opposite-ends theorem there is a three-edge cut separating
$ab$ and $cd$, and the smallest side containing $a,b$ is untouched
by the marks, including its three links. We associate this side
with the pair $ab$ opposite $cd$.

## Two members of D with a common port

Suppose $ad,cd$ are in $D$. Take the associated sides for $bc,ab$.
These overlap and each contains just the two specified ports of $B$.
Name the four corners of this crossing $X,Y,Z,R$ by their ports
$a,b,c,d$, respectively. The associated sides are $X\cup Y$ and
$Y\cup Z$. Both marks are internal to $R$. For each corner $W$
write $d_W$ for its number of edges to the other corners in $B$.
Write $h_{PQ}$ for the number between $P$ and $Q$. Then

```math
 d_R+d_Y=6-2h_{XZ}.
```

Now $d_R\ge4$ since $R$ has two marks and a smaller two-mark side
of boundary four is impossible. Also $d_Y\ge2$, so equality holds
in both bounds, $Y$ is just $b$ and $h_{XZ}=0$. The cut at
$X\cup Y$ gives $d_X=1+2h_{XY}$, whence $h_{XY}\ge1$.
Similarly $h_{YZ}\ge1$. Thus these are both one and $d_X=d_Z=3$.
Neither $X$ nor $Z$ has order greater than two, since that would
give an unmarked cyclic side of boundary four. Each therefore
consists of an edge, and port independence gives an induced path

```math
 a,u,b,v,c.
```

The rest is $R$, with boundary five. Denote the other neighbours
of $a,u,v,c$ by $i,k,l,h$ in $R$. Together with $d$ these are five
distinct ports. Indeed $R$ has odd order at least five since it
holds both marks. Removing a vertex of degree at most one in $R$
would leave at least four vertices of boundary at most four. That
would either retain both marks or put a mark on a cyclic cut.
Both are impossible.

We next prove the same implication as Claim 2 in **Two minimal
sides with the marks split one and two**, now allowing proper
four-edge cuts inside $B$.

**Claim.** If on $B$ the pair $ac$ cannot visit $b$ and the pair
$ab$ cannot visit $c$, then the pair $bc$ can visit $d$ and the
pair $ab$ can visit $d$.

Suppose one conclusion fails. The path extensions of Claim 2 apply
unchanged since the induced path $a,u,b,v,c$ and all its links are
unmarked. We recall the constraints they give in $R$.

1. No path out of $k$ can end at $i,h,d$. No path out of $l$ can
   end at $d$.
2. No two paths can pair the sets $d,k,l,i$ or $d,k,l,h$, or pair
   $d,i,h,k$ while visiting $l$, or pair $d,i,h,l$ while visiting
   $k$. No two paths can pair $i,h,k,l$.
3. A path joining $k,l$ cannot visit both $p,d$, where $p=i$ if
   $bc$ cannot visit $d$ and $p=h$ if $ab$ cannot visit $d$.

For detail, a path from $k$ or $l$ to $d$ or either of the first
four systems in item 2 would extend to a pairing on $B$. For a
path from $k$ to $d$ extend through $u$ to $a$ and take $b,v,c$
as the second path. For the systems with $k,l$ use $u,v$ separately,
taking an exit to $b$ and exits to $a,c$. With just one of $k,l$
use its link for $b$ and omit the other centre, whose neighbour
in $R$ is visited. A path from $k$ to $i$ extends to $ac$ through
$b$, and one from $k$ to $h$ extends to $ab$ through $c$. For
a pairing of $i,h,k,l$ join the paths along $k,u,b,v,l$ to get
$ac$ through $b$, unless they pair $ih,kl$. Then join them along
$h,c,v,l$ to get $ab$ through $c$ via $a,i$ and $k,u,b$.
Finally in item 3 omit $a$ or $c$, respectively, using the visit
at $p$ for the omitted port's edge to $R$.

At order five $R$ is a pentagon and deleting an unmarked edge at
$k$ violates item 1 or 3. In larger orders choose two nonadjacent
ports $s,t$ among $i,h,d$. Use $p,d$ if nonadjacent. Otherwise
any nonadjacent pair works, since a path from $k$ to $l$ visiting
either of the adjacent degree-two vertices $p,d$ uses both.
A nonadjacent pair exists since $K$ is triangle-free. Write $r$
for the third of $i,h,d$.

Add a path $U,V,W$ to $R$, joining $U$ to $k,r$, $V$ to $l$,
and $W$ to $s,t$. Call the cubic graph $L$. It has smaller order
than $K$. There can be no dominating cycle through $Uk,f,g$.
Indeed from $k$ through $U,r$ the remaining contacts must be
$l$ and one of $s,t$, or $s,t$ with $l$ visited, violating item 2.
From $k$ through $U,V,l$ we have a path visiting $s,t$ or a
pairing of $k,l,s,t$, both impossible. From $k$ through $U,V,W$
we contradict item 1.

## Obtaining the cycle when there are additional cuts

For a nontrivial cut of size at most three in $L$, take its side
with at most one new vertex. It must have exactly one, either $U$
or $W$, with both its contacts in the old part $T$ of the side.
Indeed the old part alone has boundary at least four for order
at least two, and adjoining one vertex reduces that by at most one.
A side of two vertices cannot give such a cut. Thus every such cut
has size three and $T$ has boundary four. Its order is even.
At order two we have a triangle, necessarily $U,k,r$.
At order at least four, $T$ holds exactly one mark and no mark
crosses its boundary. It contains exactly two ports of $R$.
If it held $j\ge3$ ports the complement in $R$ would have boundary
$9-2j$, impossible since for $j=3$ it holds two distinct ports,
and for larger $j$ a nonempty set cannot have so small a boundary.

Without the triangle the opposite-ends lemma applies with $f,g$
and $Uk$, since every nontrivial three-edge cut separates $f$ from
$g$. This contradicts the preceding impossibility.

If present, contract the triangle. The new graph is simple and
3-edge-connected by lifting cuts. Its nontrivial three-edge cuts
come only from the larger sets $T$ above. To get $Uk$ on expansion,
require the exterior link at $r$ as well as $f,g$ when neither mark
is $kr$. The latter marks are still separated by every nontrivial
three-edge cut. The requests cannot form a star, since the marks
can meet after contraction only if one is the link at $r$. Expand
through all three vertices using $Uk$.

Suppose instead that $f=kr$. Require the exterior link at $r$, the
edge $UV$ and $g$. These requests do not form a star and the two
links force a passage through both $kr$ and $Uk$. It remains to
find two requests separated by every nontrivial three-edge cut of
the contraction. For a set $T$ on the $U$ side, the link at $r$
is internal to $T$ before contraction. Otherwise the vertex $r$
would be incident with two edges leaving the cyclic four-edge side
$T$ in $K$. If there is any such $U$ side, take the smallest.
Every $W$ side of the above form is disjoint from it. Indeed all
these cuts separate the contracted vertex from $W$, hence are nested,
and the one-new-vertex sides at the two ends both omit $V$.
Thus the link at $r$ and $g$ are separated by every cut in question.
If there is no such $U$ side, $UV$ is internal to the side opposite
every $W$ side and $g$ is internal to each $W$ side. Use $UV,g$
instead. This proves the claim by the opposite-ends lemma.

## Locating D

Suppose again that two members of $D$ meet. Each pair opposite a
member of $D$ then gives an untouched three-vertex side by the
crossing calculation, since each such pair meets at least one other.
At a common port the centres of these sides are distinct by the
same calculation. Thus the graph of opposite pairs has maximum
degree two. A triangle gives a cycle of six vertices with three ports
and at most three edges to the remaining vertices of $B$. That
remainder has boundary at most four and contains both marks, which
is impossible. A four-cycle similarly uses eight vertices with at
most four edges to the remainder, again impossible.

There are therefore at most three members of $D$. With three,
their opposites form a path and we can label the members of $D$
as $ab,ad,cd$. Either $I(ac)$ misses just $b$ or $I(bd)$ misses
just $c$. Otherwise $I(ac)$ misses $d$ and $I(bd)$ misses $a$,
so $I(bc)$ has both $a,d$, since no port can be missing twice.
This is impossible. By interchanging $a,d$ and $b,c$ if necessary
we take the first case. Now on $B$ the pair $ac$ cannot visit $b$
and $ab$ cannot visit $c$ or $d$, contradicting the claim.

With just two meeting members, label them $ad,cd$. There are at
least eight available intermediate visits, so each other pair
allows exactly one and each port is missing once. Only $I(ac)$
can be missing $b$. Up to interchanging $a,c$ the remaining missing
ports are $c$ for $ab$, $d$ for $bc$ and $a$ for $bd$. The claim
gives the contradiction again. This proves that $D$ consists of
two complementary pairs.

## Complementary pairs

Write $D$ as $ab,cd$. Again each other pair has exactly one extra
visit and each port is missing once. No dominating cycle in
$J=B+ab+cd$ through $f,g$ uses either added edge. The opposite-ends
theorem and its further consequence therefore give the following.

* The end pieces $S,T$ of the separating cuts are untouched by the
  marks. Both marks are internal to the region between them. No mark
  crosses any separating cut.
* Shared links of nested cuts are possible only for a difference
  consisting of two adjacent vertices untouched by the marks.
  In that case each of these vertices has one link to each exterior,
  since nontrivial three-edge cuts of a 3-edge-connected cubic graph
  have distinct link ends on either side.

These are precisely the remaining hypotheses needed in **Two minimal
nonsquare sides cannot split the marks one and two**. To detail the
application, every set of order at least three within either end
piece has boundary at least five since those pieces hold no mark.
Thus the five-port lemma and the choices of links in that proof
apply there. The minimality used for the three link ends to be
independent at a large end is minimality among separating cuts
containing its own added edge. The two-vertex difference argument
has just been replaced by the second bullet. No bound of five
is needed in the intervening region. The contraction of the end
pieces has all its nontrivial three-edge cuts separating the two
contracted vertices by lifting to $J$. Subdividing the chosen link
at each vertex and joining the two subdivisions therefore creates
only the possible small cuts treated under **A smaller cubic graph**
in that proof. The two marks avoid the two-vertex differences, and
the resulting graph is smaller than $K$. The cycle prescription and
the entire argument under **Lifting to the two sides** now apply
without change. They use on $A$ only the just proved description
of $D$ and its four other extra visits. This gives a contradiction
and finishes the theorem.

This leaves the two listed pieces and the case with no cyclic
four-edge cut. It does not settle the matching assertion or the
original conjecture.
