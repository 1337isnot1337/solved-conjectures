# A transversal bound at maximum degree three

**Written proof, 12 December 2026, towards [Erdős 757](https://www.erdosproblems.com/757).** We continue the [I11 proof](PROOF.md), including its matching argument and Ouahchi's two-edge test. The new weights permit arbitrarily large pieces of fixed small slack, as the [chain examples](https://github.com/1337isnot1337/solved-conjectures/blob/8575482fe0bf838342a7b38c042000f7a18b053a/research/erdos-757-stability/CHAIN.md) illustrate. We describe their construction, prove that a finite list of transversal tests propagates under the construction, and use a second deletion to bound how many pieces can occur. The argument includes finite checks. No independent review or Lean verification.

Consider finite linear triple systems of maximum degree at most three without a copy of

```math
 F=\{012,034,056,135,246\}.
```

Write $n,m$ for the point and edge counts and $\tau$ for the minimum number of points meeting all edges. We call such a set of points a minimum transversal. Say that a system is critical if deleting any single edge lowers $\tau$.

**Theorem.** On a connected critical system as above with an edge and at least one point of degree less than three,

```math
 s=10n+9m+7-42\tau\ge0.
```

As a consequence, in a finite $(4,5)$-set of $N$ real numbers where each point lies in at most three progressions of length three, there is a Sidon subset of size at least $23N/42$. Indeed the [progression reduction](PROOF.md#sidon-subsets) gives our hypotheses and every family of edges uses at least two points more than its size. Remove redundant edges until all edges are critical. Each remaining nontrivial component has $m\le n-2$ and hence a point of degree less than three. The theorem gives $42\tau\le19n-11$ on each. Keep the remaining points outside the transversal, including all isolates. The [transfer argument](TRANSFER.md) gives a smaller improvement in unrestricted degree. See the [later claim of the sharp bound](README.md).

## Bookkeeping

Assume the theorem fails, with $M$ the smallest edge count of a counterexample $H$. A component with an edge in a proper subsystem of a connected subcubic system cannot be cubic throughout, as it must meet a removed edge. The same argument applies whenever we first modify a system and then remove edges. For every augmentation below we also specify why it remains subcubic with a noncubic point.

Call points on a common edge adjacent. A leaf has degree one. A point is available if some minimum transversal contains it. Two points are compatible if some minimum transversal contains both. A contact is a point of a retained piece on a removed edge.

After a deletion, keep all remaining points, including isolates. Remove $r$ more edges without changing $\tau$ until every edge is critical. With $i$ isolates and connected nontrivial pieces $C_j$, put

```math
 W=\sum_j (7-s(C_j)).
```

The slack after the initial deletion, before the $r$ extra removals, equals $7+9r+10i-W$.

Use the [strict matching rule and its unavailable-point version](PROOF.md#a-matching-rule). Specifically, a piece has capacity zero if some point is unavailable, one if every point is available, and two if every pair is compatible. A nonempty collection of positive-capacity pieces must meet strictly more links than its total capacity in a connected critical system. Here the links are all edges outside the pieces meeting them. If all contacts of a remainder $L$ with the removed edges are unavailable there, delete one such point and reduce to criticality. The capacity total is then at most the number of links **inside** $L$, also for every subcollection.

An unavailable point in a connected critical system with $d$ edges at that point costs at least $24+2d$ in slack. Indeed deleting it costs no transversal point. With $E=d+r$ links, by induction on the edge count every positive weight has at least one slot, so

```math
 s\ge 10+9E+7-7(E-1)=24+2E.
```

We prove by induction on the edge count up to $M$ that every connected critical system of slack at most one has no leaf and has every pair compatible. For smaller critical pieces this allows weight at most five per slot, since pieces of weight six or seven have two slots. For positive weight the maximum is seven per piece. In particular for one, two and three slots the respective upper bounds on total weight are 5, 10 and 15. If any of these pieces has capacity two, two slots give at most 7 and three slots at most 12.

Delete one point or two incompatible points, with $d$ incident edges altogether. The drop in $\tau$ is at most one in either case. With $E=d+r$, the strict rule gives $W\le5(E-1)$. The resulting estimates are

```math
 s\ge 4E-20+10i \quad\text{or}\quad s\ge 4E-10+10i
 \tag{1}
```

respectively. These estimates also apply to smaller pieces during the induction. We will use upper bounds on $s$ to force a large $W$. Where this places all pieces within the availability range, the capacity rule also bounds the number of pieces. A drop in $\tau$ smaller by one would raise the necessary $W$ by 42.

Two basic consequences will be useful.

* In slack at most eight, two leaves on one edge imply the system is a single edge. Otherwise deleting their neighbour gives two isolates and $E\le2$. Only one of the two edges could meet the remaining pieces, so no positive weight is possible. Equality in (1) would require weight five.
* In slack at most one, a cubic point cannot have a leaf neighbour. Incompatible points must include a leaf. In particular the pair assertion will follow once we exclude leaves.

### Contact tests

Let $B$ be a smaller connected critical piece, with room for the next two edges. Suppose a noncubic point $y$ is incompatible with both $a,b$, which are nonadjacent and noncubic. All three are distinct. Add $vab,vyz$ on two fresh points $v,z$. This preserves linearity, subcubicity and exclusion of $F$ by peeling the edges at $z$ and then $v$. The increase in $\tau$ is exactly one, and the new edges are critical by availability of the individual contacts. The new slack is $s(B)-4$.

Whenever $s(B)\le8$, this augmentation is critical. Otherwise in a reduction with $r\ge1$ the piece containing the added edges contributes at most seven, and other pieces in $B$ have only the $r$ possible links. Even allowing seven per slot gives slack at least $7+9r-7-7(r-1)\ge9$, impossible. Thus through slack five the two-edge test rules out the stated incompatibilities, since the augmentation would have slack at most one and a leaf. During the induction through slack one we use this only with the augmentation strictly smaller than the system being proved.

In a piece of slack at most five, with room for the test, we need two conclusions about noncubic contacts.

1. Two points cannot have two different common incompatible partners.
2. Three pairwise incompatible points force a single edge.

For the first conclusion, the test makes both pairs of points adjacent internally. Outside a single edge choose one nonleaf in each pair. They are incompatible, so by (1) they are adjacent of degree two and deleting them cannot leave an isolate. Thus their two partners are nonleaves too. All cross pairs are adjacent by (1), which would require four pairwise adjacent degree-two points. In fact, the two edges through a fixed one of the four must each contain another of them. Deleting one such neighbour on each edge isolates the fixed point. This is impossible.

For the second conclusion, all three are adjacent in pairs by the test. Outside a single edge, deleting two nonleaves as before forces three degree-two points on a common edge. This last configuration with all pairs incompatible is impossible even at slack through seven, as follows.

Delete two of them, so $d=3$. Then $W\ge9E-15-s+10i$ with $s\le7$. There is no isolate and $E=3$ or $4$. All pieces have every point available, since one unavailable point would cost negative weight of magnitude at least nineteen, while positive weights sum to at most fifteen. For $E=3$ there are one or two pieces, since $W\ge5$. Prescribe the third point while hitting one of the two other removed edges by a contact. With two pieces take a contact in the other piece. With one, its slack is at most two, so the nonadjacent pair on either removed edge permits this by the test. For $E=4$ the required weight is at least fourteen. There are three pieces, each with one slot. The two pieces away from the third point must together meet all three links other than the common edge, each meeting at least two. We can assign the redundant edge to one and an additional removed edge to the other. In either case add the deleted point on the last uncovered edge. This gives a minimum transversal violating incompatibility.

## A leaf with two neighbours of degree two

Work in a connected critical $J$ of slack $s\le4$ with a leaf $z$ on $zuv$, where $u,v$ have degree two. We first give the calculations needed in the induction through slack one, stating them for later use as well. Write the other edges as $uab,vcd$, let $U$ be the set of the four contacts (possibly with one repetition) and remove $z,u,v$ to give $L$.

The drop in $\tau$ is at most two, by adding $u,v$. A smaller drop gives $s(L)\le s-15$, whereas the strict rule with at most $r+2$ possible links gives $s(L)\ge2+4r$. So $s(L)=s+27$, and all members of $U$ are unavailable in $L$. Using any one of them in a minimum transversal would save one of $u,v$. There is a nonisolated member, since otherwise $L$ has only isolates and $s(L)\ge37$.

Delete such an $x$ from $L$, of degree $d$, and reduce to criticality. The drop in $\tau$ is zero. By the unavailable-point matching rule,

```math
 W=9E-10-s+10i\le5E,\qquad 4E+10i\le10+s,\qquad E=d+r.
 \tag{2}
```

Through slack one we have $i=0$, $E\le2$. At higher slack an isolate requires $s=4,E=1$. We deal with this exception and $E=3$ later. Whenever there is no isolate for any such deletion, all members of $U$ are nonisolated, and no two leaves among them share an edge.

### Deleting a degree-two member

With $d=E=2$ the system $K=L-x$ is critical and has $s(K)=s-1$. Since $W=8-s\ge4$, all points are available in the pieces and there are one or two pieces. With two, both have capacity one and their slacks add to $s+6$. Both meet the edges of $x$. An untouched component could prescribe its own member of $U$ freely while covering those edges from the other, and without a member of $U$ connectivity would fail.

For now let $s\le1$. In the two-piece case both slacks are between two and five. Each of the two edges of $x$ has a pair of contacts.

* If one pair is private to a piece and the other crosses, we can hit the private pair together with any given point there by the two-edge test, using the opposite crossing contact. We can also hit the private pair and the crossing contact in that same piece, allowing any prescription opposite. With private pairs on opposite sides apply the test on each.
* If both pairs cross, every member of $U$ other than $x$ must be distinct from and incompatible with both contacts on its own side. Otherwise prescribe it while hitting a link, letting the opposite side hit the other. Hence there can be only one such member per side. As there are at least two, neither side can hit both links. By the contact tests both pieces must be single triples, requiring slack sum eight.

For this last step, neither piece can hit both links since that would free the other to prescribe its member of $U$. Thus there is one piece, and it has slack at most zero. If it exists it is leafless by induction.

### When every member is a leaf

Here take $s\le4$ and suppose no deletion in (2) can leave an isolate. Then $L$ is connected. Each component would contain a member of $U$, and on deleting a member in one component we could remove the edge at a member in another without lowering $\tau$. Indeed a leaf unavailable in a minimum transversal has a redundant edge. This would leave an isolate.

Add a triple $f$ on three members of $U$. This is linear, subcubic and has noncubic points. Its transversal number rises by one, giving slack $s-6\le-2$. If it avoided $F$ it could not be critical. In a reduction with $r\ge1$ its piece contributes at most seven as $f$ is critical. The other pieces have at most $r+2$ links back in $J$, so the new slack would be at least $7+9r-7-5(r+1)\ge-1$. This argument applies to any such addition on three nonadjacent members when it stays subcubic and has a noncubic point.

Consequently $F$ is created. No added point can be the centre, since all three have degree two after the addition. Thus the three leaves have a common neighbour $h$ and the other ends $b_1,b_2,b_3$ of their edges form a triple $g$. Delete $h$ and the three resulting isolates from $L$ to get $B$ of slack at most $s+2\le6$. Reducing $B$ to criticality gives

```math
 1+9r+10i\le W\le5(r+3).
```

Here the links in $J$ consist of the $r$ removed edges, the three spokes through $h$, and at most one further link for a fourth member of $U$. Thus $r\le3$ and all pieces have every point available. The drop on deleting $h$ must be one as otherwise the left side rises by 42. No two points of $g$ can be compatible in $B$. Using them in a minimum transversal and adding the third leaf would contradict its unavailability in $L$.

In fact $r=0$.

* If $g$ survives, the pieces away from $g$ touch at most $r+1$ links. Thus $W\le7+5r$, forcing $r\le1$ and no isolates. With $r=1$ we need a second piece hitting the redundant edge, and the piece of $g$ has weight at least five. In the latter we can prescribe two points of $g$ by the edge test above, a contradiction.
* If $g$ was removed, at most three pieces contain points of $g$. The others touch at most $r$ links. For $r=3$ the required weight is at least 28 with at most six slots. A piece with two slots would give total at most 27. Thus six pieces are needed, but at most five can occur. For $r=2$ there are no isolates. A single piece on all of $g$ gives total weight at most twelve, below nineteen. With two pieces on $g$ we need another piece to hit the other removed edge, since two pieces give at most fourteen. Prescribe a point of $g$ in each of the first two. With three pieces on $g$, first hit the other edge and then prescribe points of $g$ in two different pieces still free. Finally with $r=1$ only pieces meeting $g$ can occur. An isolate would require weight twenty with four slots, impossible on at most three pieces. There must be at least two pieces since $W\ge10$. Again prescribe points of $g$ on opposite sides.

Since $L$ was connected and $g$ joins the three ends, $B$ is connected. The edge test through slack six forces $B$ to be a single triple. So $J$ has $n=10,m=7,\tau=4$, requiring $s=2$.

### When all degree-two deletions leave one leafless piece

Suppose at least one member of $U$ has degree two in $L$ and every such deletion leaves a single critical leafless piece, without isolates. Then $L$ has minimum degree two. Each neighbour in $L$ of such a member is cubic. Consequently $U$ has four distinct members of degree two on eight distinct edges. Adding any of the four triples on $U$ keeps at least one noncubic point. It must create $F$ by the preceding augmentation argument, which uses only the two original links to $U$ and the unavailability of the points.

There is a direct local contradiction. Use the [four-colour enumeration](PROOF.md#adding-the-four-possible-triples) without the option of a marked triple. Regard the two pairs outside each member of $U$ as edges of its colour. Every colour triple must have a four-cycle witness or a common centre with the old triple of opposite endpoints. These are exactly the two ways to create $F$. No old opposite triple in the second case can involve a member of $U$, since the three added points already occur in the new edge and any fourth member has degree two with no adjacency to them. In particular all pairs of colour supports meet. The [check](check_forty_two.py) leaves six patterns of four matchings, all on ten points including the four colours, with just the eight original edges. Only two points outside $U$ have any room to touch further edges.

For each pattern delete a member $x$ of $U$. On the six remaining edges the check finds an edge $e$ redundant for every prescription of which of those two boundary points have already been used. More precisely, for each subset of the two points, discard every edge it hits. The transversal number of what remains is unchanged upon removing $e$, for the same $e$ across all subsets. Therefore $e$ is redundant in $L-x$ for every possible exterior. Fix any transversal after removal, keep its choices off the ten points and on the boundary, and replace its interior choices by an optimum for the residual six-edge problem. This contradicts criticality.

This finishes the induction through slack one. Indeed the only case left to it was a degree-two deletion with one piece, which has to be leafless for every such deletion. In particular $H$ has minimum degree two and the weight bounds now hold whenever the pieces are smaller than $H$.

## Describing every small piece with an incompatible pair

We now work by induction on edge count for connected critical pieces $J$ with at most $M-2$ edges and $s(J)\le4$. We mark any incompatible pair of noncubic points in $J$. We will also see that in this range every leaf belongs to such a pair.

The initial pieces are the single triple $S$ at slack four and the two tens at slack two from the [earlier proof](PROOF.md#the-small-positive-slacks-with-a-leaf),

```text
012 134 235 367 468 479 589
012 134 235 367 468 569 789
```

In a ten the marked pair is the leaf $0$ with one of $1,2$. The following operations take disjoint inputs $A,B$. Use noncubic contacts and enforce subcubicity and linearity at every step.

**Operations X and Z.** In $A$ use points $y,a,b$ with $y$ incompatible with both $a,b$. In $B$ use incompatible $c,d$. Introduce points $z,x$ and add three edges.

| Operation | Edges | Marked pair |
| --- | --- | --- |
| X | $zxy$, $xac$, $xbd$ | $z,y$ |
| Z | $zxy$, $zac$, $xbd$ | $z,x$ |

In X require $a,b$ distinct. In Z **allow $a=b$**, in which case this repeated point is a leaf of $A$. Mark the pairs $y,a$ and $c,d$ in the inputs. When $a,b$ are distinct they will be the other points of the leaf edge at $y$, or its two companions in $S$.

**Operation Y.** Identify a leaf of $A$ with a noncubic point of $B$ to obtain $L$. Take two different pairs of nonadjacent unavailable points of $L$. Introduce three points $z,u,v$ and add $zuv$ and the edges joining $u,v$ to the respective pairs. Mark $z$ with one of $u,v$. Each pair will cross the two inputs. The point of identification and one chosen contact in its own input give the marking in that input.

Each operation increases the sum of input transversal numbers by one. In X and Z the three links cannot be hit by separate minimum transversals of $A,B$, since prescribing $y$ would force both $c,d$. Adding $x$ suffices, prescribing $a$ in Z. For Y a minimum transversal of $L$ must use the shared point and restrict to minimum transversals on both sides. This is attainable by individual availability, so $\tau(L)=\tau(A)+\tau(B)-1$. A single extra point cannot complete the three links, since their contacts in $L$ are unavailable. Two suffice. In all operations the increases in $n,m$ over the sums are two and three. Thus

```math
 s(J)=s(A)+s(B)-2.
 \tag{3}
```

### Tests at slack through four

We first justify the local description of contacts, independent of the operations.

Deleting a cubic point next to a leaf, with the leaf as an isolate, or deleting an incompatible pair of degree-two points on a common edge gives $E=3$ by (1). There are no other isolates. In both cases $W=12-s\ge8$, so there are two pieces with one slot each. They have slacks at least two with sum $s+2$, so each has slack at most four. The three links have a singleton contact $y$ on one side $A$, and two pairs of contacts. Both pairs cross. Otherwise a private pair alongside just one crossing pair must lie in $B$ since each piece meets at least two links. That private pair and the crossing contact in $B$ can be hit together by the test, letting $A$ take $y$. The case of no crossing would give one side at most one link. In the crossing case $y$ has to be incompatible with both contacts on its side, and those opposite have to be incompatible with each other, by the same prescription argument. Thus the latter are distinct.

The following facts about incompatible points explain why the inputs just described have the indicated form.

* A nonadjacent leaf and degree-two point cannot be incompatible. Deleting them would again give three links, two pieces with slack sum at most six, and now three pairs of contacts. With a private pair use the two-edge test to hit it and a crossing link while covering the third from the opposite piece. Each side meets at least two links. With all pairs crossing each side must have three distinct pairwise incompatible contacts. Both pieces would be single triples, exceeding the slack sum.
* If one noncubic point is incompatible with two distinct noncubic points, the two are adjacent by the two-edge test. They cannot all be nonleaves. In that case (1) forces three pairwise adjacent degree-two points, necessarily on a common edge by the no-isolate conclusion. Delete the common incompatible partner and one of the others. As above this leaves two pieces. Prescribe the third point while hitting the other edge of the second deleted point. For a private pair of contacts in the same piece as the prescription use the test, and otherwise take a contact in the other piece. Adding the first deleted point contradicts incompatibility.
* Applying this observation after deleting a cubic neighbour of a leaf shows that the singleton $y$ is itself a leaf in $A$. Indeed it cannot be a nonleaf incompatible with one leaf and one nonleaf. Both partners would have to be adjacent to it and to each other, and deleting the two nonleaves would isolate the leaf. Two leaves adjacent to a common nonleaf are also impossible by (1) and the single-edge exception. Thus every leaf of $J$ has a noncubic neighbour. The leaf is incompatible with this neighbour because it would be redundant if both were used.
* Two leaves cannot be incompatible outside $S$. If they were, one leaf and a noncubic neighbour of the other would have to be adjacent by the test. This would give a common nonleaf neighbour or two leaves on one edge, both impossible. Together these facts show that on noncubic contacts the incompatibility relation is a disjoint union of isolated vertices, disjoint edges and three-point paths with a leaf in the middle, except in $S$. If the leaf is incompatible with two noncubic points they are its two neighbours.

For clarity the assertion about a nonleaf incompatible with two others uses only the first two bullets and (1). If one other is a leaf, its only edge must include both nonleaves. If both are leaves, the test makes them adjacent. The all-nonleaf argument uses the test only on smaller pieces.

An incompatible pair involving a cubic point through slack four has to involve an adjacent leaf by (1). Thus a one-slot piece through slack four has an incompatible pair of noncubic points, using the noncubic neighbour of such a leaf if necessary.

Thus the cubic-neighbour deletion gives X. The incompatible pair deletion gives Z, retaining the repeated-contact possibility since the two deleted points need not be the same centre. In either operation the selected inputs use their marked pair and possibly the other neighbour of a marked leaf. This is enough for the induction in these cases.

### Further properties propagated by the description

Each initial ten contributes one to a count $k$ and each single edge contributes one to a count $\ell$. By (3) the slack of any described system is $2+2\ell$. In particular only slacks two and four occur here. At most $\ell$ leaves are outside the marked pair. This follows by induction, since every point of both input markings takes at least one more incidence or is identified with another point, and all new leaves are in the output marking.

In a ten call the seven points $3$ through $9$ its interior. All interiors of the initial tens are disjoint and **no later operation uses a point of an interior**. To see this simultaneously with the induction, distinguish the marked pair and, when its leaf has two noncubic neighbours, both of those neighbours. In a ten these are $0,1,2$. In X, Z and Y the output marking and its indicated neighbours come only from new points and the marked contacts of the inputs. If the selected marking in a subpiece differs from a previous one, use the induction assertion for the selected marking. This gives a description retaining all the required contacts. The extra neighbour used in Y, if present, is also on the marked leaf edge by the contact tests.

At slack two the only possibilities for the marked points and any additional indicated neighbour are these, with the order used in [the prescription checker](check_prescriptions.py).

| Type | Ordered points | Incompatibility among noncubic points |
| --- | --- | --- |
| P | leaf and two degree-two neighbours | first with each other |
| R | leaf and one degree-two neighbour | first with second |
| Z | two degree-two points | first with second |

Here a ten and operation Y give type P, operation X gives R and operation Z gives Z. All remaining noncubic points are ordinary degree-two points. We prove along with the description two additional properties in slack two.

1. With a leaf present, impose two disjoint pairs on the noncubic points, requiring a minimum transversal to hit each pair. Among the other noncubic points, also counting the leaf even if in a pair, **at most one** cannot be prescribed while meeting these requirements.
2. If $z$ is a leaf, $v$ is a degree-two neighbour and $vab$ is its other edge, some minimum transversal contains $z,a,b$ together.

The second assertion is checked directly on the tens. In X, $v=y$ and $a,b$ in this assertion are the two distinct neighbours of the input leaf. Prescribe both there, use a minimum transversal of $B$ and add $z$. In Y the input on the first side has a leaf incompatible with two distinct neighbours. Indeed both pairs cross and any repeated contact must be a leaf. In slack two, a leaf of $A$ has no leaf neighbour. Thus the two contacts in $A$ are distinct and compatible. Prescribe both there and the required contact in $B$, then add $z$.

We detail the finite induction for the first assertion and the table after establishing how Y occurs. Only properties already proved for smaller systems are used in the next steps.

### Two crossing pairs at higher slack

We will need the two contact tests beyond slack five on smaller pieces. Whenever a two-edge test is used below its augmentation is strictly smaller than the current $J$, or has at most $M-2$ edges at the final application.

**Uniqueness through slack eight.** Suppose two distinct noncubic contacts $a,b$ have two distinct common incompatible partners $y,y'$ among noncubic points of a piece. If $a,b$ are nonadjacent, augment with $vab,vyz$. This is a smaller critical system of slack at most four with a leaf $z$. Any minimum transversal containing $z$ omits $v$ and restricts to an old minimum transversal meeting $a,b$ in at least one point. Such a transversal cannot contain $y'$. But $z$ must be compatible with the nonadjacent noncubic $y'$ by the contact facts through slack four. The same argument interchanging the pairs handles nonadjacent $y,y'$.

Now both pairs are adjacent internally. Outside a single triple choose a nonleaf $p$ in the first and a nonleaf $q$ in the second. If $p,q$ are nonadjacent, deleting them gives $E=4$, no isolates and $W\ge13$. This requires three pieces with one slot each and slacks at most four, since their slacks sum to at most eight. Prescribe the partner of $q$, which hits one of its two removed edges, while hitting the other by a contact. This is possible using a different piece or the nonadjacent pair test on the same piece. Adding $p$ yields a forbidden pair. If $p,q$ are adjacent, deleting them cannot leave an isolate by (1), so both partners are nonleaves. This argument therefore gives adjacency for every cross pair, and we have the same impossibility of four pairwise adjacent degree-two points as before.

**Three pairwise incompatible noncubic points through slack seven.** If any pair $a,b$ is nonadjacent, add $vab,vyz$ as before with the third point $y$. The result has slack at most three and a leaf. By induction it has slack two. The second extra property at slack two gives a minimum transversal containing $z,a,b$, so the old piece could prescribe $a,b$ together. If all pairs are adjacent, outside a single edge they must be degree two on a common edge by the same no-isolate argument. This was already excluded through slack seven.

### Completion of the description

For a marked pair involving a leaf, only the case of two degree-two neighbours of the leaf remains. Use $L,U$ and (2) as above.

**An isolate in (2).** Then $s=4,E=d=1,i=1$ and $W=5$. The single remaining piece has slack two with one slot. If the isolate already existed in $L$, there is a member of $U$ in the piece and the edge of $x$ takes a nonadjacent pair from it. We can prescribe the member while hitting that pair by the two-edge test. If the isolate arises on removing $x$, then $L$ is a single edge attached to this slack-two piece at one point. Some member of $U$ has to be in that piece other than the attachment, since the attachment is available in $L$. It must be incompatible with the attachment, giving Y with $A=S$.

Henceforth assume there is no such isolate. If all members are leaves the earlier argument gives a ten. Otherwise use a degree-two $x$.

**Three links in (2).** Here $E=3,d=2,r=1$ and $W=17-s\ge13$. There must be three one-slot pieces, each with an incompatible pair. The sum of slacks is $4+s\le8$, so two pieces are of slack two and the third has slack at most four. By induction the first two have the types in the table, while the third is a single triple or has the incompatibility graph described above. The links in $L$ have two, two and three contacts. Since the unavailable-point rule applies to every subgroup, a perfect matching assigns each link to a different incident piece.

The [three-piece test](check_forty_two.py) excludes this case. Here are its rules.

* List the pieces of the contacts on each link, allowing repetitions. Within a piece treat a multiple contact on a single link as freely compatible with any one prescription. This follows from the two-edge test on a nonadjacent pair, and ignoring degree consumed by that contact enlarges the options. For a single contact use an ordinary label or one of the three labels of an incompatibility path. Allow the middle label twice, each other label once, and no repeat on the two links through $x$. This also represents types R and Z by allowing more freedom to their middle label. On the third piece allow three separate paths, since there are at most three singly recorded contacts. For a single triple instead allow three mutually incompatible labels each twice, and forbid multiple contacts on the same link.
* Every candidate for $U$ within a piece must be incompatible with its assigned contact in the perfect matching. In particular it lies on one of the recorded paths, or in the single triple. Try all assignments of the three links to two or three pieces. Whenever two are assigned to one piece, require compatible choices there. For each feasible assignment discard candidates in unused pieces and all candidates compatible with their singly assigned contact. These prescriptions would hit all links of $L$ for free, contradicting unavailability. Count only candidates with room for a further incidence.
* At least two candidates must remain. If exactly two, one has to be an unused leaf label, because one member is repeated and $x$ already has degree two. They cannot all be in the single triple, since each of the two pairs defining $U$ can use at most one point of that triple and $x$ cannot repeat. Finally a piece with no surviving candidate has no possible link to $u,v$. By criticality it must touch at least two internal links and if exactly two it cannot cover both internally.

No assignment remains, among 721,754 records allowing the three paths in the third piece and 36,960 with a single triple there.

**Two links with two pieces.** The two slacks now add to $s+6\le10$. If one pair is private to $A$ and the other crosses to $B$ at $b$, the latter piece must contain a member of $U$ by criticality. The crossing contact in $A$ is incompatible with both points of its private pair or that member could be prescribed in $B$. Augment $A$ by the two edges of $x$ with $b$ temporarily a fresh leaf. This is the two-edge test, so the augmentation is critical of slack $s(A)-4\le4$. It has fewer edges than $J$, and $s(B)\le4$ since $s(A)\ge6$. Also $b$ is incompatible in $B$ with the member of $U$ there. This gives Y. If each side has a private pair, each must have a member of $U$, incompatible with both contacts of its own pair. That would put both slacks at least at six.

In Y a member of $U$ cannot be the point of identification, by its availability. Every member of $U$ must be incompatible with the shared point in its own input, since we can combine minimum transversals containing that point. Both pairs therefore cross by the two-edge test in each input. This proves the marking rule for Y.

If both pairs of $x$ cross, uniqueness applies in each piece, since each has slack at most eight. Thus each has exactly one member of $U$ other than $x$ and its two contacts are incompatible. The smaller slack is at most five, so its piece is a single triple. The other has slack at most six, so it too is a single triple. Again $J$ is a ten.

For completeness the two ten-point outcomes have just the displayed forms. With two single triples, $x$ joins two disjoint pairs crossing between them, and the two unused points and $x$ constitute $U$. One of the unused points repeats. With the common centre $h$ the three leaves are $U$ and one repeats. Each choice is unique up to interchanging symmetric points and interchanging $u,v$. With edges 012,134,235, in the first case the two single triples are 367 and 589 and $x=4$ uses 468 and 479. With the same first three edges in the second case, the common centre $h=6$ uses 367,468,569 and the opposite edge is 789.

**Two links with one piece.** The piece $K=L-x$ has slack $s-1\le3$. If it has a leaf, it has slack two by induction. Imposing the two pairs at $x$ on minimum transversals of $K$ must leave at least two unprescribable members of $U$ other than $x$. If such a member lies on one of the pairs it is a leaf in $K$ by subcubicity of $J$. This contradicts the first extra property at slack two. Thus the one piece must always be leafless. The four-colour argument applies and completes the description subject to the finite prescription proof below.

## A finite induction at slack two

At slack two every input of an operation has slack two. Use the marked types P, R, Z. The extra property about hitting two disjoint pairs and the incompatibility table are verified by the following induction. It suffices to record **six arbitrary distinct ordinary points** or fewer in addition to the distinguished points of the type. They cover the four positions of the imposed pairs and two alleged exceptions. Distinctness refers to the ordinary points we mark, and the test also allows the leaf to be an exception while on one of the pairs.

A record consists of subsets of the distinguished and marked points which we can prescribe in a minimum transversal. We may retain only maximal guaranteed subsets since all their subsets are possible. We use only lower bounds on the prescriptions. Any record which after permuting ordinary points guarantees everything in an already retained record can be discarded. All operations and the tests below respect this comparison, with the order of distinguished points fixed.

* Start with both tens, taking each subset of up to six ordinary points and projecting the actual minimum transversals to the recorded points.
* For X or Z with $a,b$ distinct, $A$ is type P with leaf $y$ and neighbours $a,b$. In Z with $a=b$, $A$ can be P or R with the repeated leaf and $y$ a neighbour. Take $c,d$ in either order in the incompatible pair in $B$, allowing either choice of partner where there are two. For Y, $A$ is P. The contacts in $B$ are either both neighbours of an identified leaf, or a leaf used twice with a neighbour identified. In the first case $B$ is P. In the second it may also be R. These are all possibilities by the incompatibility table in the inputs and the degree requirements.
* For each operation choose the ordinary points to retain from the children, together with any subset of their distinguished points that become ordinary. This includes the shared point when two leaves are identified. In X the new distinguished points in order are $z,y$, in Z they are $z,x$ and in Y they are $z,u,v$. Permuting the two neighbours of type P only exchanges the two links, since both orders are allowed on the other side. The same exchange applies to the two partners of Z.
* Combine any one guarantee from each input. Allow one additional point for hitting the three links. In Y allow two if both guarantees include the identified point. In that case combining the two minimum transversals saves a point. Try all such choices within the links that suffice, then project to the new recorded positions. A guarantee certifies the presence of the indicated points, even if an actual cover includes more. Thus taking the union and these extra points really gives a transversal of at most the required size. By (3) it is minimum.
* Check that every pair except the designated incompatibilities can be prescribed. The incompatibilities themselves follow from the leaf or from the chosen marked pair in Z. For every two disjoint pairs on the recorded points of type P or R, take the union of guarantees meeting both pairs. Require it to miss at most one eligible point, allowing points on the pairs only if they are the leaf.

The [program](check_prescriptions.py) closes this finite set of records under every operation. Discarding stronger records is valid because one can make all the same link choices if more points can be prescribed. Every ordinary point stays ordinary when it is not used in a marking, and all marks used by the parent are already among the distinguished child points. Hence the records apply to expressions of every size. The numbers retained for zero through six ordinary points in the run are

| Type | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| P | 1 | 1 | 3 | 5 | 7 | 2 | 55 |
| R | 1 | 1 | 1 | 1 | 3 | 6 | 29 |
| Z | 1 | 1 | 1 | 2 | 5 | 14 | 56 |

This establishes the inductive properties. There is no upper bound on the size of a slack-two piece in this step.

## Deleting a cubic point in the counterexample

The counterexample $H$ has minimum degree two. It has a cubic point, since for degree two throughout $m=2n/3$ and [Ouahchi's proved bound](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex) $15\tau\le3n+4m+2$ gives $15s\ge2n+21$.

Delete any cubic point $x$. By (1) we have $E\le4$ and $i=0$. We need

```math
 W=9E-25-s(H)\ge9E-24.
```

All pieces have every point available. Thus each needs at least two incidences with the links. A piece with exactly two has distinct incompatible contacts on different links. Otherwise it could cover every incident link internally at minimum cost, contrary to criticality.

Replace any such piece by a single edge using its two contacts and a new leaf. The piece cannot already be a single edge as there were no leaves. The change preserves subcubicity, linearity and exclusion of $F$. The replacement is connected. Each piece, old or new, prescribes either one of the contacts at minimum cost and both for one extra point. The change of transversal number is therefore the same after any outside edge is deleted, so every outside edge is still critical. By the weighted identity, the new slack is at most $s(H)+4-2\le1$. If critical it would be smaller with a leaf, impossible. Otherwise remove the new edge and its leaf without a drop of $\tau$. The remaining edges are critical, in at most two nontrivial components. Indeed each touches a former contact since the replacement system is connected. The resulting slack is at most $1-19=-18$ but at least $-7$ by the component bound. Thus every piece has at least three incidences.

For $E=4$ we need weight at least twelve on at most three slots.

* With two pieces one has two slots and the other has one and slack two. The one-slot piece can hit two links, since with a double contact it can hit that pair and any other link, and otherwise it has at least three incidences on distinct links. A repeated contact hits two links and three distinct contacts cannot all be incompatible at slack two. If the other piece misses any link, it misses just one, which is a multiple contact on the one-slot piece, so include it among the two hits. Assign the remaining links to the two-slot piece.
* With three pieces each has three incidences, since there are nine in all. Their slacks sum to at most nine so each has slack at most five. No piece can meet only two links because the two-edge test then lets it cover both for free. Take a minimal nonempty collection of pieces touching just one more link than its size. One exists since all three touch four links. It has at least two members. If one member could hit two links for free, the others could cover the rest by matching. Indeed each proper nonempty subcollection originally touched at least two more links than its size. This would cover all links of the collection by minimum transversals in it, contrary to criticality. Thus every member has three pairwise incompatible contacts, so at least two pieces are single edges. This would cost at least ten units of slack including the third piece.

Both cases contradict criticality. Hence $E=3$, and the system left by the deletion is critical. If there are two pieces each receives exactly three incidences, and their slacks sum to at most eleven. A private pair on each side with one crossing link requires slack at least six on each side by the test. If all three links cross, neither side can hit two of them. Both have three distinct pairwise incompatible contacts. The smaller slack is at most five so that side is a single edge, leaving slack at most seven on the other. This other piece has $M-4$ edges, giving room for the contact test through slack seven. It too must be a single edge. But these two edges and the three spokes form $F$.

Thus **every cubic deletion is connected and critical**, with slack $s(H)+5\le4$. In particular it has at most two leaves by the description above, since it cannot be a single edge with six distinct contacts. Therefore each cubic point in $H$ has at most two degree-two neighbours.

### Two interior tests

There is a degree-two point by hypothesis and hence, by connectivity, a cubic point $x$ adjacent to one. Now $J=H-x$ has a leaf, so use its description with $k$ tens and $\ell\le1$ single edges. Each ten has its own seven interior points untouched by the operations. At least two points of **each** interior must be on the three restoring edges through $x$.

* In the first ten, point $4$ is cubic and has degree-two neighbours $6,7,8,9$ in $J$.
* In the second, point $6$ is cubic and has degree-two neighbours $4,5,7,8,9$ in $J$.

The bound of two neighbours in $H$ proves the assertion, and in the second case actually requires three contacts. At least one of the six contacts must be a leaf of $J$, outside all interiors. Hence $2k+1\le6$.

On the other hand the [general critical inequality](GENERAL.md#reduction-to-regular-systems) gives $8n+7m+4-33\tau\ge0$ on $H$. Its left side is four larger in $J$. In $J$ it equals $k+2\ell$, since the tens have value one, a single edge has value two and the operations add the two input values. Thus $k+2\ell\ge4$. The only possibility is $k=2,\ell=1$. This gives $J$ on 27 points and 21 edges, with $\tau=11$.

### Final attachment check

The [finite check](check_forty_two.py) generates these 27-point systems. The intermediate input joins two tens, or one ten and the single edge. Use all three operations for that join, then X and Y at the root since the mark there is a leaf pair. Both orders are tried. All admissible contacts of the child systems are tried using their actual minimum transversals, including the repeated leaf in Z and every possible leaf for Y. Exact duplicate edge lists may be removed. We need only inputs of transversal number eleven with one or two leaves.

For each first pair $p$ containing a distinguished leaf and each disjoint second pair $q$, require noncubic contacts, with no pair already adjacent. The order of the last two pairs is retained. On the set of minimum transversals mark all those hitting both pairs. To defeat all of these, a third pair can use only points absent from their union. Try every such pair disjoint from the first two, with the same adjacency restriction and requiring that the three pairs include all leaves. There are 4,984 inputs. Of these, 1,752 have two leaves and 2,816 have one leaf and no missed choice. Each of the other 416 has one leaf and four missed ordered choices. All 1,664 missed choices fail the structural checks. No restoration surviving the linearity, degree and $F$ test defeats all the minimum transversals. This contradicts $\tau(H)=\tau(J)+1$ and proves the theorem.

## All orders in the small-slack description

The preceding [classification of marked pieces](#describing-every-small-piece-with-an-incompatible-pair) holds without the auxiliary size restriction. Indeed, now that the theorem is proved, fix any desired size and take $M$ at least two greater. The induction through slack one, the contact tests and the induction describing the pieces used only the bound on strictly smaller critical pieces and the indicated room for augmentations. They use no negative-slack example. In particular, if $n-m=2$ and $s\le3$, all pairs are compatible. Otherwise the marking and (3) force a construction from tens alone. Each has $n-m=3$, and the value on joining two inputs is the sum of their values minus one.

## Reproduction

Use Python 3.12 or later with assertions enabled. The finite parts here use [check_prescriptions.py](check_prescriptions.py) and [check_forty_two.py](check_forty_two.py), importing the earlier checks in this directory. The final step also invokes the 33-coefficient inequality, whose [verification instructions](GENERAL.md#reproduction) apply separately.
