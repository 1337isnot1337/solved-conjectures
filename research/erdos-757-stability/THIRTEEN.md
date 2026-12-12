# A seven-thirteenths Sidon subset

**Priority correction, 12 December.** [Rahim Iqbal](https://github.com/teorth/optimizationproblems/pull/706) reported this bound on December 11 for a broader class. This note is historical. See [the source correction](SOURCES.md) and the [stronger 13/24 bound](TWENTY-FOUR.md).

**Partial result for [Erdős 757](https://www.erdosproblems.com/757).** Suppose a finite set of $N$ real numbers determines at least five positive distances on every four points. It contains a Sidon subset of size at least $7N/13$. The best constant is at most $5/9$ by the [self-similar construction](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed). Its exact value remains open here.

## A transversal theorem

A triple system is linear if two distinct edges share at most one point. Call it sparse if every nonempty family of $k$ edges uses at least $k+2$ points. In edge lists a string such as $012$ denotes the triple of the indicated points. Let $F$ have seven distinct points and edges $012,034,056,135,246$.

**Theorem.** In a finite sparse linear triple system containing no copy of $F$, write $n,m,c$ for the numbers of nonisolated points, edges and nontrivial connected components. Write $\tau$ for the minimum size of a transversal, a set of points meeting every edge. Then

```math
13\tau\le 3n+3m+c.
```

**Application.** Use all three-term progressions as edges. Equal pair sums on four distinct points would give two pairs of equal distances among the six, sharing no entries, so a Sidon subset is exactly a subset containing no edge. Pairs with a repeated summand count in the Sidon condition. The midpoint of an edge is unique to that edge, since otherwise two different pairs of endpoints have equal sums. Neither extreme of the union of any family of edges can be a midpoint in the family. This proves sparsity. Linearity and exclusion of $F$ follow from [Ma and Tang, v2, Lemmas 2.5 and 5.2](https://arxiv.org/pdf/2602.23282v2). As $m\le n-2c$ and $n\le N$, the largest Sidon subset has size

```math
N-\tau\ge N-\frac{6n-5c}{13}\ge\frac{7N+5c}{13}.
```

The argument builds on [Ouahchi's proof of the eight-fifteenths bound](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex). We use his method of counting after deletions, testing minimum transversals with added edges and replacing small attachments. The key change is to classify the equality case with a leaf. This controls cubic deletions that keep the system connected.

## Deletion rules

Use the integer slack
```math
s=3n+3m+c-13\tau.
```

Suppose $H$ is a counterexample with the fewest edges. It is connected by additivity, and $s(H)\le-1$. Every system in the class with fewer edges has nonnegative slack. All deletions preserve the class. We work with finite systems and use incidence connectivity. In each addition below we check the hypotheses and use fewer edges than in $H$.

Deleting points removes all edges through them. Discard isolates throughout. If a deletion in a connected system $J$ removes $b$ specified points and $j$ edges, leaves $i$ additional points isolated and $k$ nontrivial components, and reduces $\tau$ by at most $r$, then the sum $S$ of remaining slacks satisfies

```math
S\le s(J)+13r-3b-3j+k-1-3i. \tag{1}
```

One can take $r=b$, by adjoining the deleted points. Say a point is available if it belongs to a minimum transversal and two points are compatible if they belong to a common minimum transversal. A point is cubic if it has degree three, and a leaf if it has degree one. Adjacent points share an edge.

* Every remaining component with slack below five has all its points available. In fact deleting an unavailable point of degree $d$ does not reduce $\tau$. The deletion leaves at most $2d$ components, so (1) requires slack at least $4+d$. Call a component with slack at least five heavy.
* In $H$, and in any connected smaller system of slack zero, each edge is critical, meaning its deletion reduces $\tau$. Otherwise deleting the edge gives $S\le s(J)-3+3-1<0$. Consequently, after any nonempty point deletion there, each remaining component that is not heavy meets at least two different removed edges. If it met just one, it would be a component after removing that edge alone. A minimum transversal through a contact point would then allow that edge to be restored at no cost.

Thus for a deletion of one point of degree $d$ from such a $J$, with $h$ heavy components, we have

```math
5h\le S\le s(J)+9-3d+k-3i,
\qquad 2k-h+i\le 2d.
\tag{2}
```

Here the second inequality counts the neighbors on the removed edges. If $d=3$ then $9h+7i\le6$, so $h=i=0$. In $H$ the same calculation gives $9h+7i\le16-4d$, excluding degrees above four. Degree four in $H$ requires $k=4$ and $h=i=0$. Degree three in $H$ has $k\le3$. In either case $k=d$ is impossible. Each component then meets exactly two distinct removed edges, and each removed edge meets two different components by equality in the contact count. The resulting bipartite incidence graph is a union of cycles. Along a perfect matching choose a minimum transversal in each component through the assigned contact. These choices cover $H$, impossible since using $r=0$ in (1) would give $S<0$.

Hence $H$ has maximum degree three. Deleting a cubic point leaves one or two components, all points available, with total slack at most $k-1$.

## Two compatibility tests

In a connected smaller system $J$ of slack zero, **two nonleaves are compatible, as are any nonadjacent leaf and nonleaf**. Otherwise deleting them drops $\tau$ by at most one. Indeed a drop of two would allow a minimum transversal containing both. At least three edges disappear. For $j$ such edges there are at most $2j$ exterior contacts, so

```math
5h\le S\le6-3j+k-3i,\qquad 2k-h+i\le2j.
```

These inequalities give $9h+7i\le12-4j$, forcing $j=k=3$ and $h=i=0$. The same perfect matching argument covers the original system with the remaining minimum transversals. This contradicts (1) with $r=0$.

We also use Ouahchi's two-edge test. Let $B$ be connected with at least three fewer edges than $H$. If $p$ is incompatible with both $q$ and $r$, where all three are distinct and $q,r$ are nonadjacent, then $s(B)\ge1$. Add $qrw$ and $wpz$ with $w,z$ fresh. They can be removed in reverse order at leaves, which proves sparsity and exclusion of $F$, and linearity holds by the nonadjacency. A transversal of the old minimum size would have to consist entirely of old points and use $p$ together with $q$ or $r$. Thus $\tau$ rises by one and slack falls by one, proving the test.

## The equality case with a leaf

**Lemma.** Let $J$ be $H$ or a connected smaller system of maximum degree at most three and slack zero. If $J$ contains a leaf, then $s(J)=0$ and $(n,m)$ is either $(3,1)$ or $(10,7)$.

First, no leaf has a cubic neighbor, since deleting that neighbor would leave an isolate in (2). Two leaves cannot have the same degree-two neighbor. Its deletion would give $i\ge2$ and $k\le2$, so (1) would give $S\le4+1-6<0$. Thus, unless $J$ is a single edge, a leaf $z$ lies on a triple $zuv$ with $u,v$ both of degree two. Write their other edges as $uab$ and $vde$. The set $U$ of the labels $a,b,d,e$ has size at least three by linearity.

Delete $z,u,v$ to get $R$. Exactly three edges disappear and adjoining $u,v$ suffices, so

```math
0\le S\le s(J)+7+k-3i,\qquad k+i\le4.
```

The bound drops by thirteen if $\tau$ decreases by less than two. Thus it decreases by exactly two. Every nonisolated point of $U$ is unavailable in its component of $R$, since otherwise just one of $u,v$ would finish a cover. All components contain such a point and all isolates are in $U$. Thus $k\ne0$ by $|U|\ge3$, and $5k\le 7+k-3i$, forcing $k=1$ and $i\le1$.

In a connected smaller system of slack at most five an unavailable point is necessarily a leaf. Deleting it must leave two components of slack zero and no isolates by (1). Every other point is then available in the original system, since its choice in one component can be combined with a choice in the other hitting the deleted edge. Thus $i=1$ is impossible, as it would leave slack at most five and at least two unavailable points.

We have proved that $R$ is connected, $s(R)\le s(J)+8\le8$, and all of $U$ are unavailable and have degree one or two in $R$.

### An unavailable point of degree two

Suppose $x$ in $U$ has degree two in $R$. Delete it and denote the remaining counts again by $i,k$. As $\tau$ does not decrease,

```math
0\le S\le k-2-3i,\qquad k+i\le4.
```

Thus $i=0$, $2\le k\le4$, and all remaining points are available. The two removed edges at $x$ give four distinct contacts.

No component can receive just one contact. Indeed such a component $B$ must contain some $y$ of $U$ other than $x$. Otherwise it meets only one removed edge even in the deletion of $z,u,v,x$ from $J$, violating criticality. Choose a minimum transversal in $B$ through $y$. Outside $B$ the two edges at $x$ have one and two contacts. For $k\ge3$ these meet at least two components, so the two edges can be hit from distinct components. For $k=2$ the other component has slack zero. The pair of contacts on the same removed edge are nonadjacent there by linearity. The two-edge test permits the single contact to be chosen together with one of the pair. Either way we have a minimum transversal of $R$ containing $y$, since deleting $x$ did not decrease the minimum size. This contradicts unavailability.

Hence $k=2$, both components have slack zero, $s(R)=8$ and $s(J)=0$. If each removed edge has its own component, take any $y$ of $U$ other than $x$. In its component one can hit the corresponding edge together with $y$, by availability if $y$ is a contact and otherwise by the two-edge test. The other component can hit the other edge. Again this is impossible.

Both removed edges therefore cross. In either component write $p,q$ for its contacts. Any $y$ of $U$ in this component differs from both and is incompatible with each, since the other component can hit either one of the removed edges. So $p,q$ must be adjacent by the two-edge test.

We claim $y$ must be the third point of the edge on $p,q$. This holds in a single-edge component. Otherwise at least one contact, say $p$, is a nonleaf. Incompatibility with $p$ forces $y$ to be a leaf adjacent to $p$ by the first compatibility test. If $q$ is a leaf then $p$ would have two leaf neighbors, impossible as its degree here is two. Thus $q$ too is a nonleaf and $y$ must be adjacent to both, proving the claim.

There is room for at most one such $y$ per component, so there is one in each. If either component is nontrivial beyond its single contact edge, both its contacts are nonleaves and compatible. Choosing them together allows an arbitrary choice through the unavailable point in the other component, again a contradiction. Hence both are single edges. Putting back $x$ gives seven points and four edges in $R$, as required.

### Three unavailable leaves

It remains that all points of $U$ are leaves in $R$. They lie on distinct edges. Indeed deleting an unavailable leaf gives $S\le8-6+k-1-3i$ with $k+i\le2$, so $i=0$. Every remaining component has slack at most three. A second unavailable leaf on the same edge would have been isolated.

Add a triple on three of these leaves. The new system $R^+$ is linear and subcubic. Since the three points are unavailable, $\tau$ rises by one and $s(R^+)=s(R)-10\le-2$.

If $R^+$ contains $F$, the added edge consists of degree-two points, so it is one of the two edges avoiding the center of $F$. The three old edges on the leaves go through a common cubic point $x$, and their other endpoints form an edge. Deleting $x$ in $R$ leaves just the three chosen leaves isolated and one component on the remaining points. Indeed all other contacts are on that one edge. The remaining slack is at most $8+1-9=0$, so equality holds throughout and $\tau$ falls by one. If the component is more than a single edge then at least two points on the contact edge are nonleaves. They are compatible. Choosing both and adding the leaf on the third edge at $x$ gives a minimum transversal of $R$ using an unavailable leaf. Thus this case also gives $s(J)=0$ and seven points and four edges in $R$.

Finally suppose $R^+$ avoids $F$. It has fewer edges than $H$, so it must violate sparsity. In an inclusion-minimal violating edge family on $r$ points there are exactly $r-1$ edges and every point has degree at least two. Indeed removing one edge must leave at least two more points than remaining edges, and one edge alone cannot violate sparsity. The family contains the added edge. Its three endpoints have degree two, accounting for the entire deficit of three from cubic degree. Every other point is cubic. No further edge can meet the family, so by connectivity it is all of $R^+$.

There is a cubic point since linearity excludes two edges on three points. Delete one. What remains is sparse by minimality of the violating family. There are no isolates and the number of points exceeds the number of edges by three, so there can only be one component by sparsity. Its slack is at most $-2+1<0$, impossible. This proves the lemma.

## Finishing the proof

The lemma first rules out all leaves of $H$. Next, if a cubic point $x$ has a degree-two neighbor, deleting $x$ cannot leave a connected system. Such a system would have slack zero by (2), and a leaf. But its point count would exceed its edge count by $n-m+2\ge4$, impossible by the lemma.

Suppose therefore that deleting a cubic $x$ splits $H$ into two components. Their total slack is at most one. Each meets at least two of the three removed edges, called spokes. We show that one component is a single edge meeting all three spokes.

Call the six neighbors of $x$ the terminals. If one component $B$ contains just two terminals they are on distinct spokes. Replace $B$ by the edge on these two terminals and a fresh point. If it contains three terminals on three distinct spokes, we can instead replace it by an edge on the three terminals, provided the opposite three terminals do not already form an edge.

Here are the checks. The replacements are linear, since the retained terminals lie on different spokes and have no other remaining edges. The first adds a leaf edge. In the second, a new $F$ would have to use the new edge as an edge avoiding its center, forcing the opposite terminals to form an edge. For sparsity it suffices to check sets containing all three new edge points. With $b$ points in the opposite component, at most $1+\max(0,b-2)$ edges occur without $x$, and including $x$ adds at most $\min(3,b)$. These bounds leave at least two more points than edges, both for $b=0,1$ and for $b\ge2$.

For the new connected system $H'$ we have

```math
\tau(H')\ge \tau(H)-\tau(B)+1.
```

Indeed a transversal uses at least one point of the replacement edge. A chosen terminal extends to a minimum transversal of $B$ by availability, keeping any other choices. If only the fresh point was chosen exchange it for a minimum transversal of $B$. In all cases the extra cost is at most $\tau(B)-1$. Since a single edge has slack zero, the replacement therefore gives $s(H')\le s(H)-s(B)<0$. By minimality any replaceable component was already a single edge.

A two-terminal component would consequently have given a leaf in $H$. Thus each component has three terminals. If all spokes cross, at least one replacement is possible since two opposite terminal edges would form $F$ with the spokes. Otherwise each component has a private pair from one spoke and a single terminal from the crossing spoke. In each component the single terminal must be incompatible with both members of the private pair. Indeed the other component could hit the remaining spoke, saving $x$. This would contradict (1) with $r=0$, just as in the matching argument. The private pair are nonadjacent in that component. The two-edge test would therefore give total slack at least two, impossible. This proves the claimed structure.

In particular every cubic point with a degree-two neighbor has an edge of three degree-two neighbors, one on each spoke. Such a cubic point $x$ cannot be adjacent to another cubic point $y$. Their common edge would have a third point of degree two, so the same rule applies to $y$. Both edges of three degree-two neighbors would have to be the other edge through that third point. Each of its three points would then have its remaining edge through both $x$ and $y$, violating linearity.

Some point has degree two since $m\le n-2$. By connectivity no two cubic points can now be adjacent. With $a$ cubic points and $b$ degree-two points we have $b\ge3a$, by counting the six degree-two neighbors per cubic point and at most two cubic neighbors per degree-two point. Hence $6n-7m=4b/3-a\ge0$. Finally [Ouahchi, Theorem 1](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex) gives $15\tau\le3n+4m+2$, whence

```math
15s(H)\ge 6n-7m-11\ge -11.
```

This contradicts $s(H)\le-1$ and proves the theorem.
