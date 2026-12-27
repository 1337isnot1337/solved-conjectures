# A smallest four-terminal obstruction has at most one three-edge separation

This is a partial result for [issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
The [four-terminal descent](https://github.com/1337isnot1337/solved-conjectures/blob/ba2ebdce8e1a9acf62b956c83dd519a1f2157621/research/matthews-sumner-conjecture/FOUR-EDGE-CUT.md)
gives sufficient conditions for every cyclically 4-edge-connected cubic
graph to have a dominating cycle. We restrict the possible failures of
those conditions. The existence of a dominating cycle in general remains open.

## Statement

A fragment is a finite simple graph with four degree-two vertices, called
terminals, and all other vertices of degree three. For a set of vertices
define its boundary by

```math
b(S)=3\lvert S\rvert-2\lvert E(H[S])\rvert.
```

Admissibility requires boundary at least four whenever the set has at
least two vertices. A path system dominates a graph if the vertices it
visits meet every edge. The descent asks for three properties.

1. At least two of the three terminal pairings have a realization by two
   vertex-disjoint paths that together dominate the fragment.
2. Given any two terminals and any third terminal, a dominating path joins
   the first two and visits the third.
3. The terminal pairs for which there is no dominating path between them
   visiting all four terminals form a matching.

**Theorem.** Let $H$ have minimum order among admissible fragments failing
one or more of the three properties. At most one cut of three edges in $H$
has two terminals on each side. If such a cut exists, its small side is
a three-vertex path. The other side has five distinct vertices of degree
two, and they are pairwise nonadjacent.

Consequently at least two of the three ways to close $H$ by adding an
adjacent pair of vertices, each joined to its assigned pair of terminals,
give a cyclically 5-edge-connected cubic graph. Indeed, the
[closure argument](https://github.com/1337isnot1337/solved-conjectures/blob/ba2ebdce8e1a9acf62b956c83dd519a1f2157621/research/matthews-sumner-conjecture/FOUR-EDGE-CUT.md#closing-the-remaining-fragment)
shows that a failed closure requires a three-edge cut separating those two
terminal pairs.

## A path ending at one of two ports

We use the [three-edge-cut result](https://github.com/1337isnot1337/solved-conjectures/blob/34df29a2978b8a1cdc596d7399110b60200f99ff/research/matthews-sumner-conjecture/PENTAGON.md)
and the earlier descent. They show that $H$ has girth at least five, no
adjacent terminals and no pentagon through two terminals. Every proper set
with at least three vertices has boundary at least five. Also $H$ has at
least ten vertices. The earlier argument excludes order eight, and
nonadjacency requires at least three nonterminals to support the eight
terminal incidences. The order is even.

Suppose a proper set of boundary five induces a graph $Q$ of at least
five vertices and $Q$ has at most $\lvert V(H)\rvert-3$ vertices.
Then $Q$ has five distinct degree-two vertices, called ports, and all other
degrees three. Removing a vertex of degree at most one would leave a set
of at least four vertices of boundary at most four.

For distinct ports $r,s,t,z$ there is a dominating path in $Q$ from $r$
to one of $s,t$ through $z$. Add a new vertex $u$ adjacent to $s,t$.
By the vertex addition in the three-edge-cut result this yields a smaller
admissible fragment after contracting the triangle on $s,t,u$ if needed.
Use property 2 to join $r$ to the new terminal through $z$. In the triangle
case expand the endpoint by traversing the whole triangle and ending at
$u$. Cutting off $u$ now gives the asserted path in $Q$.

## Uniqueness of the separation

Assume there is a three-edge cut with two terminals on each side. The
three-edge-cut result says that properties 1 and 3 hold. Fix a failed
request from $a$ to $c$ through $d$, and call the fourth terminal $b$.
For every such cut the small side is a three-vertex path containing $b$
and one endpoint of the request. Two distinct common neighbours of the
same two terminals would give a four-cycle. Thus if there are two cuts,
the small sides must be $a,g,b$ and $b,j,c$. The centres differ, since a
common centre would also give the forbidden small side with $a,c$.
Girth and terminal nonadjacency show that $a,g,b,j,c$ is an induced path.

Delete these five vertices. The remaining graph $Q$ has boundary five,
with ports $d$ and the outside neighbours $i,k,l,h$ of $a,g,j,c$,
respectively. Use the preceding observation to join $l$ to one of $k,h$
through $d$ by a dominating path in $Q$.

* For $k$, attach $a,g,k$ and $l,j,c$. The only deleted vertex left out
  is $b$, whose two neighbours are visited.
* For $h$, attach $a,g,b,j,l$ and $h,c$. All five deleted vertices are
  visited.

In both cases all four edges to $Q$ are dominated. This contradicts the
failed request.

## The five ports on the large side

Write the unique small side as $a,g,b$ and its neighbours in the larger
side $B$ as $i,k,j$, respectively. The five ports of $B$ are $c,d,i,j,k$.
The links $i,k$ and $j,k$ cannot have adjacent ends by girth. An edge
between $i,j$ would give a pentagon through $a,b$. The terminals $c,d$
are nonadjacent. Neither of them can be adjacent to $i$ or $j$, since
that would give another three-vertex side consisting of two terminals
and their common neighbour.

It remains to exclude $ck$ and $dk$. In either case remove the adjacent
pair from $B$, leaving a graph $Q$ of boundary five and order at least
five. Write $p$ for the other neighbour in $B$ of the removed terminal,
and $q$ for the other neighbour in $B$ of $k$.

**Case $ck$.** The ports of $Q$ are $d,i,j,p,q$. Take a dominating
path from $j$ to one of $i,q$ through $d$.

* If it ends at $i$, use $a,i$ at one end and $j,b,g,k,c$ at the other.
* If it ends at $q$, use $a,g,b,j$ and $q,k,c$.

In either case every vertex outside $Q$ is visited.

**Case $dk$.** The ports of $Q$ are $c,i,j,p,q$. The vertices $p,q$
are nonadjacent by girth. Add $u$ adjacent to $p,q$. The result is a
smaller admissible fragment by the same vertex addition. Property 2
supplies a dominating path from $c$ to $j$ through $u$. Replace its segment
$p,u,q$ by $p,d,k,q$, in the corresponding orientation. Finish along
$j,b,g,a$. Again every vertex outside $Q$ is visited.

Each case supplies the forbidden path. This proves the theorem.

## What remains

The proof allows a single three-edge separation with five independent
ports on its large side. It also allows fragments with no such separation.
The path conditions suffice for the conjecture, and a failure of the
conditions alone would not be a counterexample to it. This is a written
argument without formal verification or independent review.
