# Allowing exceptions in the degree-three theorem

**Written proof towards [Erdős 757](https://www.erdosproblems.com/757), 12 December 2026.** We prove a lower bound of $29/53$ for the Sidon proportion. The gap to the [upper bound](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) is $4/477$. The sharp constant remains open. This argument relies on the finite checks in the [degree-three proof](FORTY-TWO.md) and earlier work. No independent review or Lean verification.

Keep the class Q and notation of the [transfer argument](TRANSFER.md). Thus our triple systems are linear, every nonempty set of edges spans at least two points more than edges, and the two exclusions are

```math
 F=\{012,034,056,135,246\},\qquad
 Q_8=\{035,046,145,167,236,257\}.
```

Here $Q_8$ consists of two centres, each covering the same six other points with three disjoint pairs. Write $n,m,\tau$ for the point count, edge count and least size of a transversal. A system with an edge is critical if removing any edge lowers $\tau$.

**Theorem.** Every connected critical member of Q with an edge satisfies

```math
 W=53\tau-13n-11m\le7.
```

Hence every finite $(4,5)$-set of $N$ reals has a Sidon subset of size at least

```math
 \frac{29N+15c}{53},
```

where $c$ counts the components with edges of its progression system. Indeed the [Sidon reduction](THIRTY-THREE.md#sidon-subsets) and the [eight-point exclusion used in the transfer](TRANSFER.md) put the progression system in Q. Remove redundant edges until critical without changing $\tau$. Each old component with edges retains at least one such component. Now $m\le n-2$ gives $53\tau\le24n-15$ on each. Keep all points outside the transversal, including isolates. The gain in the uniform coefficient over the [simultaneous argument](CENTRES.md) is $11/9222$.

## The price of an exceptional triple

The proof will replace ten-point systems by single triples. These triples may create copies of $F$. We first extend the [degree-three theorem](FORTY-TWO.md) to charge for these exceptions.

**Lemma.** In a connected critical linear triple system of maximum degree at most three, designate $b$ exceptional edges so that every copy of $F$ contains at least one. Put

```math
 V=42\tau-10n-9m,\qquad Z=V-4b.
```

If the system has an edge and a point of degree less than three, $Z\le7$. If all points have degree three and $b\ge1$, then $Z\le8$. There is no sparsity or eight-point condition here.

We give the changes to the proof in [FORTY-TWO](FORTY-TWO.md), using its operations, contact tests and finite cases. The key extra assertion is that every small piece occurring in its description with an incompatible pair is entirely ordinary. Here ordinary for an edge means that it is outside the designated set. Keep the marks on retained edges and take added edges ordinary unless specified.

### Bookkeeping and contact tests

First work with the noncubic assertion. Let $M$ be the least edge count of a counterexample. Use $s=7-Z$ in place of the old slack. In a deletion of $q$ points with transversal drop $t$, remove further redundant edges to criticality. If $E$ counts all removed edges, including $j$ exceptional ones, and there are $i$ isolates, the nontrivial pieces satisfy

```math
 \sum Z_i=Z+10q+9E+4j+10i-42t. \tag{1}
```

As before a nontrivial piece of a proper subsystem cannot be cubic throughout. The [strict matching rule](THIRTY-THREE.md#a-matching-rule) is unchanged. We use capacity two when every pair can be prescribed in a minimum transversal and one when only individual availability is guaranteed. In fact every point of a nontrivial connected critical piece is available. Delete an incident edge and add the point to a minimum transversal of the remainder.

Run the induction through slack one in [Bookkeeping](FORTY-TWO.md#bookkeeping), and then the induction through slack four in [the description of pieces](FORTY-TWO.md#describing-every-small-piece-with-an-incompatible-pair), in the same order and with the same size limits. In the first induction, systems of slack at most one must be leafless with every pair compatible. Thus on the smaller pieces positive weight is at most five per slot. In the second induction the pieces of slack at most four with an incompatible pair of noncubic points must have the stated description by single edges, tens and operations X, Y and Z, with **no exceptional edge anywhere**.

The one- and two-point estimates in that proof gain $4j$ on the lower bound for slack. The two-edge test adds ordinary edges, since one can peel them successively at a leaf, and reduces slack by four as before. If the enlargement is noncritical, removing $r$ redundant edges gains at least $9r$ in total weight, so the old proof of criticality of that enlargement through input slack eight still holds. In particular the common-partner and three-incompatibility tests apply in their original ranges. In their deletion arguments the required weights can only increase. The tests beyond slack five use the description of **smaller** systems with a leaf after the two-edge test, and hence use the ordinary prescription guarantees there.

In the argument for a leaf next to a cubic point, or for two incompatible degree-two points on an edge, through slack four the required sum at $E=3$ is $12-s+4j$, at least eight on at most two slots. The upper bound of ten rules out any value of twelve or more. Thus there are no deleted exceptional edges, and there are two one-slot pieces of slacks adding to $s+2$. As in [Tests at slack through four](FORTY-TWO.md#tests-at-slack-through-four), the crossing alternatives give X or Z, and allow the repeated contact in Z. The two inputs are ordinary by induction. The exclusions in the same tests for nonadjacent incompatible points and points with several incompatible partners use only the deletion lower bounds and the two-edge test, with the same conclusion about the incompatible pairs. A single triple of slack at most four is ordinary, since designating that triple would give slack eight.

### The leaf case

Here are details for the part of the induction where the cut is made in two stages. Use [the leaf calculation](FORTY-TWO.md#a-leaf-with-two-neighbours-of-degree-two) in a system $J$ of slack $s\le4$, with leaf edge $zuv$, and both $u,v$ of degree two. Write $U$ for the points on the two other edges of $u,v$ apart from $u,v$, and put $`L=J-\{z,u,v\}`$. The cost of putting back the three points is still two. A smaller cost only increases the contradiction in the original calculation. So all of $U$ are unavailable in $L$, and its slack is $s+27-4j_0$, where $j_0$ counts exceptional edges removed so far.

Delete a nonisolated $x\in U$ and reduce to criticality as in that calculation. In the second stage let $E$ count the links in $L$ and $i$ the remaining isolates. If the total number of exceptional edges removed in the two stages is $j$, the unavailable-point version of matching gives

```math
 \sum Z_i=9E-10-s+10i+4j\le5E. \tag{2}
```

A nonisolated member exists by the same slack comparison with a set of isolates. Here $U$ has at least three members by linearity. The cases of [the original reduction](FORTY-TWO.md#completion-of-the-description) now work as follows.

* If $i\ge1$, then $s=4,E=i=1,j=0$. If $E=3$, then also $j=0$. Thus the isolate argument giving Y and the three-piece exclusion use exactly the original weights. In the isolate case the one-slot piece of slack two is ordinary by induction. In the three-piece check the pieces have slack at most four and the same descriptions by induction.
* If $x$ has degree two and $E=2$, the weight is $8-s+4j$. If $j\ge1$, the weight is at least eight, forcing two one-slot pieces with slacks adding to at most six. Both slacks are then at most four. The [two-piece argument through slack one](FORTY-TWO.md#deleting-a-degree-two-member) excludes this. With a private pair it uses the two-edge test. With two crossing pairs it forces two single triples, of combined slack at least eight. Thus $j=0$. With two pieces, the private-pair case yielding Y uses one augmented system with a leaf and one piece with an incompatible pair, both of slack at most four. Both are ordinary by induction. With two crossing pairs the single triples have slack at most six, so both are ordinary. With just one piece it has slack $s-1$. During the first induction it must be leafless by that induction. Later, if it has a leaf, the induction through slack four makes it ordinary of slack two, and the same prescription test rules it out.
* When all of $U$ are leaves and no deletion leaves an isolate, add an ordinary triple on three of them. Its slack is $s-6-4j_0$. If permitted, reduction to criticality as in [the all-leaf case](FORTY-TWO.md#when-every-member-is-a-leaf) gives slack at least $-1$, impossible. Hence there must be a copy of $F$ consisting of ordinary edges and using the new triple. This gives the same three spokes with common centre and opposite triple $g$. Deleting the centre and the three leaves in $L$ gives the system called $B$ in that argument, of slack at most $s+2-4j_0$. The required weights on reduction to criticality have only increased. In particular, if $g$ survives, the bound $7+5r$ still applies for $r$ redundant edges. If it does not, the cases $r=1,2,3$ are excluded by the same prescriptions on the pieces meeting $g$. The argument forces $B$ to be a single triple of slack at most six. It is ordinary. So are the three spokes. This gives the ten-point parameters with ordinary weight five. Even one exceptional edge would make its slack at least six, which is impossible.
* If every degree-two deletion leaves a single leafless critical piece, apply the [four-colour argument](FORTY-TWO.md#when-all-degree-two-deletions-leave-one-leafless-piece). Each attempted ordinary addition on three members of $U$ must again create an ordinary copy of $F$. This gives all the same witnesses, regardless of any other exceptional edges. The redundancy test in the six resulting patterns is independent of edge designations.

These are the same implications in the two inductions, using the all-leaf and four-colour arguments already in the first. They establish the claimed absence of exceptional edges on every input to the description. The single edges and tens, the joining edges and the two-edge tests that recover inputs to Y are all ordinary. Consequently the finite induction on prescriptions is unchanged. In particular a one-slot piece of slack at most four has the original description and no exceptional edges. The contact proof finding a noncubic incompatible pair when a cubic point is involved still applies, as deleting that cubic point and its leaf neighbour can only cost more in (1).

### A cubic deletion

Assume the noncubic counterexample has an exceptional edge, since otherwise the [original theorem](FORTY-TWO.md) applies. It has minimum degree two by the preceding induction. If the degrees are all two it is already $F$-free. So choose a cubic point adjacent to a degree-two point and delete it. We have

```math
 \sum Z_i\ge 9E-24+10i+4j,\qquad \sum Z_i\le5(E-1).
```

Thus $i=0$ and $E=3$ or $4$. The argument of [Deleting a cubic point](FORTY-TWO.md#deleting-a-cubic-point-in-the-counterexample) still forces one critical piece with $E=3$. We detail the checks affected by designations.

A piece with only two incidences would have incompatible contacts. It cannot be a single triple since the original system had no leaf. Replace it by an ordinary single triple on its contacts and a fresh leaf. This cannot introduce an ordinary $F$ and preserves the exterior criticality argument. Its weight is three and the old piece had weight at most five, so the resulting slack is at most one. A critical replacement would contradict the leaf exclusion for a smaller noncubic system, and removing a redundant new edge and the leaf would give slack at most $-18$ on at most two components as before.

For $E=4$ the required weight is at least twelve on three slots, so $j=0$. With two pieces the one-slot piece has slack two. With three pieces each has slack at most five. The same assignment argument either covers the links or requires two single triples whose slacks, together with the third slack, total at least ten instead of at most nine. For $E=3$ with two pieces the weight is at least three and the slack sum at most eleven. With one crossing pair each slack would have to be at least six. With three crossing pairs both pieces have to be single triples. They are both ordinary, since the larger slack is at most seven. The links would also all be ordinary since their deletion with $j\ge1$ requires weight at least seven, more than the combined six. This would give an ordinary $F$.

Thus the single remaining critical piece has weight at least $3+4j$ and has a leaf. Weight seven is impossible with a leaf, so $j=0$. By the description it has no exceptional edges. This contradicts the assumed exceptional edge and proves the noncubic assertion. As in [the all-orders conclusion](FORTY-TWO.md#all-orders-in-the-small-slack-description), the auxiliary conclusions now apply without size limits.

Finally suppose the original system is cubic with $b\ge1$ and $Z\ge9$. Delete a point of an exceptional edge. Every proper piece is noncubic. Now the lower bound is $9E-19+10i$ and the upper bound is $5(E-1)$, so $E=3,i=0$. The required weight at least eight excludes a single piece. With two pieces the same two-incidence replacement is impossible, since it makes the system noncubic with a leaf and weight at least seven, or gives the same contradiction on removing a redundant new edge. With three incidences apiece the preceding crossing argument excludes both distributions. This proves the lemma.

## A minimal counterexample to the 53-coefficient bound

Write

```math
 D=n-m,\quad p=3n+2m-11\tau,\quad h=8n+7m+4-33\tau.
```

We have $D\ge2$ and $p,h\ge0$ by [the sparse proof](THIRTY-THREE.md#the-claim). In particular

```math
 W=V-p,\qquad h=3p-D+4. \tag{3}
```

Take a counterexample $H$ with a minimum number $M$ of edges, and among these a minimum number of points of degree at least four, called high. There is a high point by the degree-three bound and (3). In the rest of the proof we only designate exceptional edges at the very end.

In a deletion with the notation of (1) we have

```math
 \sum W_i=W+13q+11E+13i-53t. \tag{4}
```

Every smaller nontrivial connected critical piece has weight at most seven. As before, points are compatible if they occur together in a minimum transversal. We give a piece two slots if all pairs are compatible and one otherwise.

### Weights on one slot

Every one-slot piece of at most $M-7$ edges has weight at most five. Prove this by induction on its edge count. The same argument will give contact tests for the later deletions.

Suppose the piece has weight at least five. Delete two incompatible points. The transversal number drops by at most one, since otherwise adding the two points would exhibit compatibility. The smaller pieces require at least $5+11E-27+13i$ by (4), and have total weight at most $5(E-1)$ by strict matching and induction. Hence $E\le2$. An incompatible pair must therefore involve a leaf. If its weight were at least six, [replacing the leaf edge by a ten](TRANSFER.md#replacing-a-leaf) would increase the weight by

```math
 3\cdot 53-7\cdot 13-6\cdot11=2,
```

giving a smaller counterexample. This proves the one-slot bound. The argument excluding $E\ge3$ for an incompatible pair at weight at least five also applies to a piece of up to $M-4$ edges, since any pieces arising with $E\ge3$ have at most $M-7$ edges.

Here are the remaining contact tests for pieces with at most $M-4$ edges and weight $w\ge2$.

1. An incompatible pair with $E\ge3$ must have $E=3,i=0$ and leave two pieces. Indeed $w+11E-27+13i\le5(E-1)$ and the demand at three is at least eight.
2. Outside a single triple no two leaves share an edge or a neighbour. Deleting the neighbour would have $E\ge2,i\ge2$ and require at least $2+11E-40+26$. This exceeds even $7(E-1)$. At weight at least five an incompatible pair must therefore be a leaf and its degree-two neighbour, provided the next test applies. A leaf is incompatible with each neighbour since including both would be redundant. For two nonadjacent incompatible leaves apply the test at one leaf to the other and to a neighbour of the first, forcing a common neighbour.
3. For $w\ge3$, or for $w=2$ with at most $M-9$ edges, no point $y$ can be incompatible with two distinct nonadjacent points $a,b$. Add $vab,vyz$ with $v,z$ fresh, as in the [two-edge test](TRANSFER.md#contact-tests). This preserves Q, and increases the transversal number by one and the weight by five. Both added edges are essential. If there were $r\ge1$ redundant edges in a reduction, their removal would leave total weight at most $7r$. The piece with the new edges has weight at most seven, and the other pieces touch only the $r$ removed links in the original critical piece. So the weight before reduction would be at most $-4r$. Thus the enlargement is critical. It has weight at least eight, or has weight seven and is a one-slot piece with at most $M-7$ edges since it has a leaf. The former contradicts minimality and the latter contradicts the one-slot bound.

In the range of test 3 the [common-partner and three-incompatibility arguments](TRANSFER.md#contact-tests) apply. For clarity, a pair incompatible with two distinct common partners would force adjacency within both pairs. Choosing a nonleaf from each outside a single triple and applying test 1 forces adjacent degree-two points. Neither partner can be a leaf, since deleting the chosen nonleaves removes an edge at each partner and would isolate a leaf. All cross pairs must therefore be adjacent. Four pairwise adjacent degree-two points are impossible here since one can delete the partner of a fixed point and an opposite point on the other edge of the fixed point. This is an incompatible pair whose deletion isolates the fixed point. For three pairwise incompatible points, test 3 forces adjacency in pairs. Outside a single triple test 1 requires three degree-two points on a single edge, since otherwise deleting two would isolate the third. Delete two of the three. The third point has one remaining edge. Prescribe it in its piece while hitting one other removed edge from the opposite piece, then add the deleted point on the last uncovered edge. This gives a forbidden compatible pair. Thus three pairwise incompatible points force a single triple.

### The four links

Delete a high point $x$. All points are available, so $t=1$. The demand is at least $11E-32+13i$. If $E\ge5$, this is at least 23, so at least four pieces are necessary. Each has at most $M-8$ edges. The bound $5(E-1)$ is then insufficient. Therefore $E=4$ with no isolates, since even three pieces have weight at most 21. Every high point has degree four, and $H-x$ is critical with two or three nontrivial components of total weight

```math
 W(H)+4\ge12. \tag{5}
```

The four links through $x$ give four disjoint pairs of contacts. A private pair lies within one piece and a crossing pair meets two pieces. Each piece meets at least two links. Minimum transversals of the pieces cannot jointly hit all four.

With three pieces all have one slot. Unless two are single triples, each has at most $M-7$ edges, hence weight at most five and at least two. A weight-two piece requires two others of weight five. Such a weight-five piece has at least seven edges, by substitution in the weight formula with $1\le\tau\le m$ and $m+2\le n\le2m+1$. Thus all pieces are in the range of test 3. If two are single triples the other has weight at least six and the tests still apply.

Apply [the three-piece analysis](TRANSFER.md#three-pieces). For contact counts $2,2,4$, the private-pair or common-partner test lets the last piece hit two links leaving one for each other piece. For counts $2,3,3$, a private pair again permits this. With all pairs crossing both three-contact pieces must be single triples. Then the two incompatible contacts opposite them are a leaf and its degree-two neighbour. The replacement by a ten in that analysis preserves $n,m,\tau$ and reduces the number of high points, contrary to minimality.

With two pieces neither is a single triple by (5), and neither can have two edges since those would not be critical. Both have at most $M-7$ edges. By (5) and strict matching there must be one two-slot piece $A_x$ of weight seven and one one-slot piece $B_x$ of weight five, with $W(H)=8$. A private pair in $B_x$ could be met together with another prescription, leaving two links for $A_x$. With three or more crossing links, any two contacts in $B_x$ on different links would have to be incompatible. A third such contact would force a single triple. So there are only two contacts there, incompatible and on different links. We obtain

```math
 xP,\quad xQ,\quad xap,\quad xbq
```

with $P,Q$ pairs in $A_x$, $a,b$ also in $A_x$, and $p,q$ in $B_x$. The notation for contacts $p,q$ is local to this display and the following argument. No minimum transversal of $A_x$ meeting $P,Q$ can contain either $a$ or $b$, or the other crossing link could be met at minimum cost in $B_x$.

The piece $B_x$ has ten points, seven edges and transversal number four. Indeed these are the only weight-five parameters up to seven edges. A larger piece could be replaced by the first ten in [the leaf replacement](TRANSFER.md#replacing-a-leaf) on roles $0,1$, contradicting minimality. This is the same [two-contact replacement](CENTRES.md#deleting-a-high-point) as before. Either contact can be included at minimum cost, and both at one extra. All exterior edges stay critical. For any deleted interior edge use $x$, a minimum transversal of $A_x$ and three points for the modified ten. The two-contact join preserves Q.

No weight-seven piece is possible up to seven edges by the same substitution. So $A_x$ also has at least ten points. Thus the [disjointness argument](TRANSFER.md#removing-several-high-points) applies. A high point within $B_x$ would leave at most nine points off the component of $x$ on deletion. Neither $a$ nor $b$ can be high, since its deletion would leave just one link to $B_x$, redundant by availability. So for any other high $y$ the ten $B_x$ stays connected to $x$ in $H-y$ and is disjoint from $B_y$.

## Keeping linearity under all the replacements

Fix $x$ and abbreviate $A=A_x$. Put $L=A+xP+xQ$, so that $x,a,b$ are unavailable in $L$. Indeed $\tau(L)=\tau(A)$ by pair compatibility in $A$, and the two crossing links have precisely the obstruction just proved. We have $W(L)=7-13-22=-28$.

Delete $a$ from $L$ and reduce to criticality. The only contacts in $L$ with the rest of $H$ are $x,a,b$, so we may use [matching with unavailable points](THIRTY-THREE.md#a-matching-rule). There are only $M-9$ edges in $L$. Every resulting piece therefore has weight at most five per slot. With $E$ links in $L$ we obtain

```math
 -15+11E+13i=\sum W_i\le5E.
```

The point $a$ has degree at least two in $A$ by pair compatibility. Hence $E=2,i=0$. It has degree two, $L-a$ is critical and the weight sum is seven.

If there were two pieces, both would have one slot and weight at least two. The two links through $a$ give two disjoint pairs. A private pair in one piece can be hit together with any prescribed point in that piece by test 3. If both pairs are private on the same side, a minimum transversal of $L$ already hits both there, so the other side cannot contain $x$ or $b$. But that side would then be disconnected in $H$. If one pair is private and one crosses, hit the private pair together with a point of the crossing pair in that piece, or let the opposite piece meet the crossing pair. This allows a prescription in either piece. The same is true of private pairs on opposite sides.

If both pairs cross, any one of $x,b$ must be incompatible with both contacts on its side, or it could be prescribed while hitting a link there and the other link opposite. Thus neither can itself be a contact, and by the common-partner test there is one on each side. Neither side can hit both links, since that would free the other prescription. This gives three mutually incompatible points on each side, forcing two single triples. Their total weight would be six.

Therefore $L-a$ is a single piece of weight seven with all pairs compatible, hence leafless. In particular $a,b$ are nonadjacent, since applying the same degree calculation at $b$ gives degree two there too.

Moreover $a$ cannot be an outside contact of the ten at another high point $y$. Otherwise in $L-a$ one of the links to that ten would survive alone. It could be hit internally for free by availability, contrary to criticality. Here the whole other ten is retained in $L$ and neither link through $y$ involves $x$, since the outside contacts are not high. To justify retention, the ten at $y$ cannot contain $a$ itself either. If a link through $x$ met that ten, it would be an exterior link through $y$ as well, forcing one high point to be an outside contact of the other. The same arguments apply to $b$.

Now for **every** high $x$, replace $B_x$ and its two crossing links with the one exceptional triple $xab$. We just proved that the exceptional triples are pairwise disjoint. Each is linear with the retained edges, since $a,b$ were nonadjacent and the remaining edges through $x$ avoid both. These replacements preserve connectivity and criticality and subtract four transversal points each by the [compression calculation](CENTRES.md#a-simultaneous-covering-argument). Explicitly the old cost on the ten is four if at least one of $x,a,b$ is selected and five otherwise. In the latter case adding $x$ suffices in the new system. This calculation remains valid after removing a retained edge. Removing $xab$ corresponds to removing one crossing link, since the other can be hit at minimum cost. These comparisons apply successively even when a retained edge contains several high points.

## One or two exceptional edges

Let $K$ be the resulting system and $k\ge1$ its number of exceptional triples. It is subcubic since all high points had degree four and lost one incidence. The ordinary edges are a subsystem of $H$. Each replacement removes ten points and a net eight edges, giving

```math
 D(K)=D(H)-2k,\qquad V(K)=V(H)+4k,\qquad Z(K)=V(H).
```

By (3), $Z(K)=8+p(H)\ge8$. The exceptional-edge lemma forces $K$ to be cubic, $Z(K)=8$ and $p(H)=0$. Hence $2k=D(H)\le4$ by (3). One exceptional edge is impossible, since the ordinary edges alone would then have only one more point than edges.

Thus $k=2$. Substitution in $V(H)=8$, $p(H)=0$, $D(H)=4$ gives $n(H)=28,m(H)=24,\tau(H)=12$. So $K$ has eight points. Its two exceptional triples are disjoint. Each ordinary triple contains at most one point of each exceptional triple, hence meets at least one of the two remaining points. There are six ordinary triples and those two points have degree three each. Therefore each triple contains exactly one of the two points. By linearity each of these centres covers the same six other points with three disjoint pairs. This is $Q_8$ on ordinary edges, contradicting $H\in\mathrm{Q}$.

This proves the theorem. No enumeration of larger attachments is needed for the final step.
