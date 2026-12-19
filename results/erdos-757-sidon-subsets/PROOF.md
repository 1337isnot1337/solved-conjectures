# The sparse I11 inequality and a six-elevenths Sidon bound

**Partial answer to [Erdős 757](https://www.erdosproblems.com/757), 12 December 2026.** We give a proof of [Turcotte's I11 conjecture, Section 7](https://github.com/hturcotte1/Erdos-757/blob/19e4584ad10efc9dcff1c781035a97eaeb098fc4/results/FINAL_REPORT.md) for arithmetic progressions by proving it on a larger class of triple systems. This yields a lower bound of $6/11$ for the Sidon density. It improves [Iqbal's reported lower bound of 7/13](https://github.com/teorth/optimizationproblems/pull/706) by $1/143$. For this intermediate estimate the [5/9 construction](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) leaves a gap of $1/99$. The [transfer argument](TRANSFER.md) improves this lower bound to $131/240$ using a further geometric exclusion. The proof includes finite checks. There has been no independent review or Lean verification.

The progression reduction is due to [Ma and Tang, v2](https://arxiv.org/pdf/2602.23282v2). We use [Ouahchi's inequality and two-edge test](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex). The approach builds on [our earlier leaf analysis](https://github.com/1337isnot1337/solved-conjectures/blob/727a6461e0b5289bf9192e2995a86fe99cc83a77/research/erdos-757-stability/LEAF.md). The key changes are to charge a different slack on critical components and to control its loss on deletion by a matching argument.

## The claim

We work with finite linear triple systems. This means that any two different edges have at most one point in common. Require every nonempty family of edges to use at least two points more than its size, and exclude the configuration

```math
 F=\{012,034,056,135,246\}
```

on seven distinct points. Write $n,m$ for the numbers of points and edges, and $\tau$ for the least size of a transversal, a set meeting every edge. Put

```math
 D=n-m,\qquad p=3n+2m-11\tau,\qquad
 s=8n+7m+4-33\tau=3p-D+4.
```

We count isolated points unless explicitly discarded. Say that a system is critical if deleting **any one edge** lowers $\tau$. The main claim to prove is

```math
 s\ge0\quad\text{on connected critical systems with an edge}. \tag{C}
```

This implies the [sparse I11 inequality](https://github.com/1337isnot1337/solved-conjectures/blob/727a6461e0b5289bf9192e2995a86fe99cc83a77/research/erdos-757-stability/I11.md), namely $p\ge0$. Indeed $D\ge2$ on the systems in (C), so $3p\ge-2$ and $p$ is integral. In an arbitrary system delete edges without changing $\tau$ until every remaining edge is critical. Apply the inequality on each component and add back the deleted edges. The separate contribution from isolates is nonnegative. We make no assertion of (C) on a connected system with redundant edges.

## Keeping track of the deleted edges

Suppose a counterexample $H$ to (C) has the fewest edges, say $M$. Say a point is available if some minimum transversal contains it. Two points are compatible if some minimum transversal contains both. Call points adjacent if on a common edge. A leaf has degree one.

After any deletion we can remove further edges until all remaining ones are critical, without changing the remaining transversal number. If there are $r$ such further edges, $i$ isolates and nontrivial critical components $C_j$, set $w_j=4-s(C_j)$. On the system $K$ **before** the further deletions,

```math
 s(K)=4+7r+8i-\sum_j w_j . \tag{1}
```

Thus we need upper bounds for the sum of the $w_j$. Every critical component used in our estimates will have fewer than $M$ edges.

### A matching rule

Let $J$ be connected and critical. Consider any collection of disjoint smaller critical pieces in $J$, each containing all its own internal edges that are to be kept. All other edges meeting the pieces are called links, even if all their points are in the pieces. There must be a link, and each piece must meet at least one. Suppose each piece $C_j$ can include any prescribed set of at most $c_j$ of its points in a minimum transversal. We use $c_j=0,1,2$, according to the guarantees we have.

For any nonempty group of pieces with positive capacities, the number of links they touch is **strictly larger** than the sum of their capacities. Otherwise take an inclusion-minimal group violating this. All its links can be assigned to adjacent pieces within capacity. To check Hall's condition for a nonempty subfamily of the links, remove from the group the pieces adjacent to that subfamily. The rest touch only the other links and their total capacity is at most the number of those links by minimality. Subtract. For every assigned link prescribe one point on it in its assigned piece. This lets us cover all the links by minimum transversals inside the group. But then deleting any one of these links would not lower $\tau(J)$. In a transversal after the deletion we could replace the choices inside the group with those just prescribed.

Here is a version for unavailable points. Suppose a system $L$ is obtained from $J$ by some deletions and all its contacts with the deleted edges belong to a set $U$ of unavailable points in $L$. Delete $x\in U$ from $L$, then remove $r$ more edges without changing the transversal number to get critical pieces. Count just the $E=\deg_L(x)+r$ links **in $L$**. The sum of positive capacities is at most $E$. Indeed suppose a minimal group has strictly more capacity than its internal links. If none of the pieces in it contains a member of $U$, use the preceding rule in $J$. Otherwise reserve one slot for such a point, and assign all internal links as before. Hall's condition still holds by minimality and the one spare slot. Start with a minimum transversal of $L$. It avoids $x$, so it restricts to minimum transversals on all the pieces and uses no isolates of the remainder. Replace its choices in the group as above. This gives a minimum transversal of $L$ containing a point of $U$, impossible.

### The capacities for small slack

We prove by induction on the edge count, up to and including $H$, that in a connected critical system $J$ with $s(J)\le0$ there is no leaf and every pair of points is compatible. For $J$ with fewer than $M$ edges this claim concerns only $s(J)=0$. We also use elementary consequences for small positive slack. In an application to a smaller piece these consequences require only the induction up to that piece's **proper** subsystems.

First, an unavailable point of degree $d$ in a critical system costs at least $16+3d$ in slack. To prove this by induction on edge count, delete it and use (1) with $E=d+r$ total links. The drop of $\tau$ is zero. Pieces with positive $w_j$ have all points available by induction. Using capacity one gives

```math
 4+7r-4(E-1)\le s(J)-8-7d.
```

This proves the bound. An isolated one-point system is treated separately as an isolate. Now give capacity two to each piece with $s=0$ and capacity one when $1\le s\le3$. By induction for the zero case we have $w_j\le3c_j$, ignoring nonpositive $w_j$. Thus

```math
 \sum_j w_j\le3(E-1)
 \quad\text{or}\quad
 \sum_j w_j\le3E
 \ \text{in the unavailable-point version}. \tag{2}
```

More precisely one can count only the links that could meet these pieces. We use the first bound with at least one possible link.

If we delete one point, or two incompatible points, $\tau$ drops by at most one. In the second case a larger drop would allow a minimum transversal containing both deleted points. If the number of edges incident with the deletion is $d$, put $E=d+r$. From (1) and (2) we obtain respectively

```math
 s(J)\ge4E-18+8i,\qquad s(J)\ge4E-10+8i . \tag{3}
```

In particular at slack at most one the only incompatible pairs are two leaves or a leaf and its neighbour. Two leaves cannot share an edge in a nonsingle system of slack at most three, by deleting the third point. No cubic point has a leaf neighbour at slack at most one. At slack at most zero it remains to exclude leaves.

### Two useful tests on smaller pieces

If in a connected critical piece $B$ of slack at most two a point $y$ is incompatible with two distinct nonadjacent points $a,b$, add $abv,vyw$ with $v,w$ new. This is Ouahchi's two-edge test. Peeling off the edges at leaves proves preservation of sparsity and exclusion of $F$. The transversal number rises by one and both added edges are critical because the individual points are available. The new slack is $s(B)-3$. We use this only when the new system has fewer than $M$ edges. If the new system is critical this is impossible. Otherwise delete $r\ge1$ redundant edges to criticality. One component contains the two new edges. The remaining pieces touch at most $r$ links in $B$ and contribute at most $3(r-1)$ to the sum of weights. The new slack is at least $4+7r-4-3(r-1)\ge7$, again impossible. Using just $4(r-1)$ in place of $3(r-1)$ also suffices, without any zero-slack induction on an enlarged piece.

We need the following consequences for connected critical pieces $B$ with $s(B)\le2$ and room for this test. At slack at most one they follow at once from (3) and the test. We include the slack-two details.

* A point incompatible with both of two other points must be unique with that property. The two other points are compatible unless $B$ is a single triple.
* In particular, three pairwise incompatible points force a single triple.

Indeed, an incompatible leaf and a nonadjacent nonleaf would have to remove three edges by (3). The nonleaf has degree two. Equality forces $E=3$, no isolates and two components of slack one. To see the last assertion, equality in (2) requires two units of capacity, each giving weight three. Each component meets at least two removed edges. The three removed edges each have two contacts. A private pair in one component and a crossing contact can be hit together there by the two-edge test since the pair is nonadjacent. With one or two crossing edges this and availability on the other side allow us to hit all three removed edges, impossible since the transversal number has dropped by one. With three crossing edges, the contacts on either side must be distinct and pairwise incompatible. This is impossible at slack one. At least two would have to be leaves, which the two-edge test forces to share an edge. A single triple has slack two.

Now let $y$ be incompatible with both $a,b$. The test makes $a,b$ adjacent. Outside the single triple, at least one of them is a nonleaf. A leaf incompatible with a nonleaf must be adjacent to it, and a nonleaf cannot have two leaf neighbours by (3). Two incompatible nonleaves must be adjacent of degree two, again by (3). Thus $y$ must be the third point of the edge on $a,b$. In the all-nonleaf case, if the three adjacencies lay on different edges, deleting $y$ and one of $a,b$ would isolate the other, violating (3). This proves uniqueness. To see that $a,b$ are compatible, suppose all three pairs on the edge are incompatible. Deleting two nonleaves cannot leave the third point isolated, so all three have degree two. The deletion again leaves two components of slack one. One contains the third point. Choose it there and a contact in the other component of one of the other two removed edges. Adding the nonleaf on the remaining edge gives a minimum transversal with a forbidden pair.

## Removing the leaf

Some steps will also be used for $s=s(J)\le3$. Suppose $J$ has a leaf $z$ on $zuv$. Apart from the single triple suppose for now that $u,v$ both have degree two. This is forced by (3) at slack at most one. Write $uab,vcd$ for their other edges. There are at least three distinct members of $`U=\{a,b,c,d\}`$. Delete $z,u,v$ to get $L$.

Adding $u,v$ suffices to restore a cover. The drop must be two. Otherwise $s(L)\le s-12$, whereas (1) and (2) applied with at most $r+2$ possible links give $s(L)\ge1+4r$. Hence

```math
 s(L)=s+21,\qquad D(L)=D(J).
```

All members of $U$ are unavailable in $L$, since using even one in a minimum transversal would save one of $u,v$. They cannot all be isolated since that would give $s(L)\ge28$. For a nonisolated $x\in U$, delete $x$ and then $r$ redundant edges of the remainder. Write $d=\deg_L(x)$ and $E=d+r$. By (1) and the unavailable-point version of (2),

```math
 7E-9-s+8i=\sum_j w_j\le3E,\qquad
 4E+8i\le9+s. \tag{4}
```

At $s=3$ the possible equality $d=1,i=1$ will be dealt with separately. For $s\le2$ there are no isolates after this deletion and $E\le2$. In particular all points of $U$ were nonisolated.

### Completing the induction at slack at most zero

First suppose some $x\in U$ has degree two in $L$. Then $r=0$, and there are at most two remaining components. With just one its slack would be $s-1\lt0$. With two their slacks sum to $s+3$, and both are positive since the capacity total is at most two. Thus the two tests above apply.

The two edges of $x$ have two disjoint pairs of contacts. Any minimum choices on the components hitting both pairs cannot use a member of $U$ other than $x$. If one pair lies wholly in one component and the other crosses, we can hit the private pair and prescribe any member of $U$ there by the two-edge test, taking the crossing contact on the other side. We can also hit the private pair and its crossing contact together, prescribing any member of $U$ on the opposite side. With two private pairs in different components the same test works on each. A component seeing neither pair is impossible since its contacts in $U$ could be prescribed freely, and otherwise it would not be connected to the rest.

So both pairs cross. On either side any member of $U$ other than $x$ must be distinct from and incompatible with each of the two contacts, since the other side can hit either pair. There can be at most one such member per side, so each side has one. If the two contacts are compatible on one side, we may prescribe the member in the opposite component. Thus both pieces would have to be single triples, contrary to the sum of slacks being at most three.

It remains that every member of $U$ is a leaf of $L$. Their edges are distinct by the no-isolate conclusion in (4). Also $L$ is connected. Each component would contain a member of $U$. On deleting $x$ from one, the edge of such a leaf in another component could be discarded without lowering the transversal number, since that leaf is unavailable. This would leave the latter point isolated, contrary to (4).

Add an edge $f$ on three of these leaves to give $P$. It respects linearity and increases the transversal number by one, so $s(P)=s-5$. If $P$ belongs to the class it cannot be critical. In a reduction to criticality the component containing $f$ contributes at most four to the weight sum as $f$ is indispensable. The other components have at most $r+2$ possible links in $J$. Consequently $s(P)\ge4+7r-4-3(r+1)\ge1$ for $r\ge1$, impossible.

**If $F$ is created**, the three old edges through the leaves must share a centre $h$ and their other ends $b_1,b_2,b_3$ must form an edge. Indeed the points of $f$ have degree two. Delete $h$ in $L$, of degree $d\ge3$, and reduce to criticality with $E=d+r$. At least three points are isolated. Only one possible link back to $u,v$ of the original leaf edge remains incident with the nontrivial pieces, in addition to the $E$ links. Thus

```math
 7E-18-s\le\sum_j w_j\le3E ,
```

using $s(L-h)\le s+46-7d$. Hence $E\le4$. For $E=4$ the weight sum must be at least ten. If the edge on $b_1,b_2,b_3$ survives, its component accounts for at most four and the others for at most three. They can touch only the fourth internal link and possibly one link back to the original leaf edge. If that edge is discarded then $d=3,r=1$. At least three components are required, and every one contains some $b_j$ since otherwise it has at most one link and all components are light. For the latter point, at most four pieces can have positive weight by the link count, giving total at most sixteen before the negative weights. In particular no component with an unavailable point can occur. A component with only its one $b_j$ and no extra contact can meet both its links at that point, contrary to criticality of $J$.

Thus $E=d=3$. The weight sum is at least three. Again every piece has all points available, so there is only the component on the $b_j$, by the same link count. It has slack at most one, with exactly three isolates discarded and a drop of one in the transversal number. Some two of the $b_j$ are compatible by the tests above. Prescribe these and add the third leaf to hit the last edge through the centre. This gives a minimum transversal of $L$ using an unavailable leaf.

**If sparsity fails** and $F$ was not created, a minimal violating set $S$ of points contains $f$ and spans exactly $|S|-1$ edges. It has minimum induced degree two, and it is unique. Two distinct minimal sets would have sparse intersection containing $f$, so their union would span at least as many edges as points, impossible after adding just one edge. Deleting any one point of $S$ therefore restores sparsity.

There is a point $v$ of induced degree $t\ge3$, necessarily off $f$. Indeed the total deficit from degree three is three, already accounted for by $f$, and linearity rules out a violation on three points. If any such point has degree $d\ge4$ in $P$, choose it. Otherwise all points off $f$ in $S$ are cubic both inside and overall. Then $S$ is the whole connected system and $D(P)=1$. Deleting a cubic point leaves $D=3$. After $r$ further deletions there are at most $(3+r)/2$ components with edges, since each needs at least two units of deficit. Formula (1) gives slack at least $5r-2$ before the further deletions, and at least zero if $r=0$. This contradicts $s(P-v)\le s-1$.

Now $d\ge4$. Put $E=d+r$ after reducing $P-v$ to criticality. At most one component contains the new edge. For the others the link count in $J$ gives

```math
 7E-16-s+8i \le\sum_j w_j\le4+3(E+1).
```

Here the lower bound uses $s(P-v)\le s+20-7d$. In particular $E\le5$. Let $j\le r$ count the further deleted edges entirely in $S$. The deficit on $S$ after removing $v$ and these edges is $t+j$. Each component meeting $S$ uses at least one unit, and one uses at least two since an internal edge survives. Indeed $|S|\ge7$ by linearity on the three edges at $v$, so $|S|-1-t-j\ge1$. This bounds their number by $t+j-1$.

Components avoiding $S$ have at most $E-t-j+1$ links in $J$, counting at most one from the outer pairs. Thus the total weight is at most $4(t+j-1)+3(E-t-j)\le4E-4$. For $E=5$ this is below nineteen. For $E=4$, $r=0$ so every point of $S$ other than $v$ lies on a surviving internal edge, by minimum degree two and linearity. At most $\lfloor t/2\rfloor$ components meet $S$. Their weight plus the exterior contribution is at most $4\lfloor t/2\rfloor+3(4-t)\lt12$, impossible.

This finishes the induction at slack zero. In particular $H$ has no leaf and all the preceding estimates hold on every proper critical piece.

## Stronger contact tests

We now use the tests on critical pieces with at most $M-3$ edges unless otherwise specified.

1. The two-edge test works through slack three. At equality the augmented system, if critical, would have slack zero and a leaf. More generally, at slack four or five, a failure forces the augmented system to be critical of slack one or two respectively. The calculation with $r\ge1$ still excludes any other outcome.
2. At slack through three a leaf is compatible with every nonadjacent nonleaf. Indeed deletion of an incompatible pair of this type would remove three edges, leaving no isolates, $r=0$ and two pieces of positive slack with total at most three. To see this, (1) requires total weight at least five and at most six by (2). All points are available in the pieces as an unavailable point would already cost at least nineteen. The capacity sum is at most two, so neither piece has all pairs compatible. The previous argument on the three pairs applies. In the all-crossing case both components would have to be single triples by the tests through slack two, exceeding the slack sum.
3. Thus the uniqueness and compatibility conclusions of those tests hold through slack three. Again a point $y$ incompatible with both $a,b$ lies on their edge by (3) and the leaf conclusion. If all three are nonleaves, all have degree two and deleting $y,a$ gives the same two-component calculation as in step 2. Prescribe $b$ and hit the other edge of $a$. If both contacts of that edge are on the side of $b$, use the two-edge test there. Otherwise take a contact on the other side. Now add $y$, contradicting incompatibility. In particular, outside a single triple this situation always requires a leaf.
4. Even at slack four, an edge with all three pairs incompatible forces a single triple. Otherwise two nonleaves on it must have degree two and deleting them cannot isolate the third point by (3). Hence all three have degree two. Deletion leaves $E=3$, with no isolates. There are at most two components, all points available, as total weight is at least four. One component would have slack at most zero and a leaf. With two, prescribe the third point and a contact in the other component of one of the remaining spokes. Add the deleted point of the other spoke to get a forbidden pair.

Here and below whenever deletion of two incompatible points has $E=3$ and small slack, the drop in $\tau$ must be one. A smaller drop would increase the necessary weight sum by 33. The same observation applies to single-point deletions when all points are available.

## What a counterexample would look like

The system $H$ has minimum degree two. By (3) its maximum degree is at most four. Delete a point $x$ of degree three or four. Reduce to criticality as before, writing $E=d+r$. Then $E\le4$, there are no isolates, and

```math
 \sum_j w_j=7E-21-s(H)\ge7E-20.
```

Every remaining component has all points available, since an unavailable point contributes weight at most $-15$ and the positive weights sum to at most nine. Hence their number is at most $E-1$. For $E=4$ there are three, with positive slacks of total at most four. Indeed even one with slack zero would use two capacity units, leaving at most one other and weight at most seven in all. For $E=3$ we have either one of slack at most three, or two of total slack at most seven.

Count the incidences of each component with the $E$ links. Each must have at least two. If just two, they are on distinct links, with different and incompatible contacts. Otherwise the component could hit all its links internally for free, contradicting criticality. Its slack is therefore at least one. It has more than one edge, since a single edge would leave a leaf in $H$.

Replace such a component by a single triple on its two contacts and a fresh leaf. This preserves linearity and exclusion of $F$. Sparsity holds by peeling the new triple at the leaf. It costs a minimum transversal locally to prescribe one contact or none, and exactly one extra to prescribe both. This cost rule after subtracting the local minimum is the same before and after replacement. Optimizing over all choices outside the component proves that the change in $\tau$ is exactly one minus the old local minimum. This holds also with any one outside edge deleted, so every outside edge remains critical. The new system has slack at most $s(H)+2-1\le0$. If critical it is smaller with a leaf, impossible. Otherwise delete the replacement edge and its fresh point. This leaves at most two nontrivial components, all critical, with slack on the whole remainder at most $-15$, contrary to (1).

Thus every component has at least three incidences. For $E=4$ the three components need nine in all. This forces $d=3,r=1$, with exactly three incidences each. In each component the three are on different links. A pair on the same link would be nonadjacent, and the two-edge test lets us hit it and the other link in that component alone.

Take a minimal nonempty group of these components meeting just one more link than its size. Such a group exists since all three meet four links. It has at least two members. If one could hit two of its three links internally, match the remaining links bijectively to the other members. Indeed every nonempty proper subgroup originally meets at least two more links than its size, so Hall applies after dropping the two covered links. This contradicts criticality. Thus in every member the three contacts are distinct and pairwise incompatible. This would require at least two single triples, exceeding the total slack budget of four once the third component is counted.

Therefore $H$ is subcubic and every cubic deletion leaves a critical system. If there are two components then each has three incidences. If one has a private pair, so does the other, with the third link crossing. Each would need slack at least four by the two-edge test, since hitting the private pair and the crossing contact allows the other component to hit the remaining link. This exceeds seven. If all three cross, again neither component can hit two links, so each has three pairwise incompatible contacts. At least one has slack at most three, hence is a single triple.

It remains to exclude **a connected cubic deletion leaving a leaf**, meaning that the system $J=H-x$ is connected and contains a leaf. We have

```math
 1\le s(J)\le3,\qquad D(J)=D(H)+2\ge4,\qquad m(J)=M-3.
```

If this case is excluded, each cubic point with a degree-two neighbour has a triple of degree-two neighbours, one from each spoke. It cannot be adjacent to another cubic point. The third point of their shared edge would have degree two and both cubic points would need the other edge through that point as their terminal triple. The remaining edge of each of the other two points of that triple would then contain both cubic points, violating linearity. By connectivity and existence of a degree-two point no cubic pair is adjacent anywhere. For $a$ cubic points and $b$ degree-two points we have $b\ge3a$ by counting neighbours, and $b=3D\ge6$. By [Ouahchi's bound](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex), $15\tau\le3n+4m+2$ for connected systems here. Thus

```math
 15s(H)\ge21n-27m-6=3b-6a-6\ge b-6\ge0,
```

a contradiction.

## The small positive slacks with a leaf

Throughout this part $J$ is connected, critical, subcubic, has a leaf and has at most $M-3$ edges. We proceed in the order $s=s(J)=1,2,3$. The possible families needed for the last step are as follows, up to relabelling. We can overcount, keeping systems that satisfy only some of the necessary conditions.

* For $s=1$ use the two **tens**

```text
012 134 235 367 468 479 589
012 134 235 367 468 569 789
```

These are the only possibilities on ten points with seven edges and $\tau=4$ here. Indeed the leaf has neighbours of degree two. Fix its edge $012$ and the two remaining edges at its neighbours, either $134,256$ or $134,235$. Choose four triples from the remaining seven points and check the hypotheses. The [ten-point enumeration](check_local.py) finds 372 and 318 admissible labellings respectively before testing $\tau$, then checks relabellings to the displayed forms. Each has just one leaf. The only incompatible pairs of noncubic points are this leaf with either neighbour, as verified by the minimum transversal lists.

* For $s=2$ use a single triple or one of the two constructions below with two tens. The latter systems have 22 points. Call their lists $X,Y$ respectively.
* For $s=3$ use the same two constructions with one ten and one slack-two piece, in either order. Include an extra slack-two list $Z$ specified below, used only in the second position. The sizes are 15 and 34.

Here are the two constructions with ordered inputs $A,B$. Start with disjoint copies. All attachment points are noncubic before attachment.

**First construction.** Take distinct $y,a,b$ of $A$, where $y$ is incompatible with both $a,b$, and an incompatible pair $c,d$ of $B$. Add new points $x,z$ and triples

```math
 zxy,\quad xac,\quad xbd.
```

**Second construction.** Identify a leaf of $A$ with a noncubic point of $B$ having some incompatible noncubic partner there. In the resulting system $L$, choose two different pairs of nonadjacent, unavailable points, with all points noncubic. Add $zuv$ on new points and one triple joining $u$ to the first pair and one joining $v$ to the second. Enforce the degree limit. To compute availability in $L$, a minimum transversal has to use the shared point and restrict to a minimum transversal in each input. Both inputs have this point available. This gives size $\tau(A)+\tau(B)-1$, the only way to attain it.

For **list $Z$** take the first construction on two tens, using $z$ also in place of $x$ on the second triple only. The three edges are $zxy,zac,xbd$. **Allow $a=b$ in this variant.** In that case their common contact is a leaf of the first ten, distinct from $y$. The contacts $c,d$ remain distinct by incompatibility. This list is needed to account for incompatible pairs in pieces with no leaf.

### Why these lists suffice

We will use the conclusions for smaller positive slack only after completing all their cases.

**Cubic neighbour of a leaf.** Delete the cubic point $x$ next to a leaf $z$. By (3) $s\ge2$, $E=3$ and we have one isolate. The weight sum is $8-s\ge5$. Thus we have two pieces of positive slack with sum $s$ and neither has all pairs compatible. In fact the capacity sum is at most two. Each piece has to touch two links, where the contacts of the three links are a single point $y$ and two pairs. Both pairs must cross. Otherwise one belongs to one side, the other crosses and $y$ is on the opposite side. By the two-edge test we can hit the private pair and the crossing link together, taking $y$ on the other side. This is impossible as the drop was one.

In the crossing case write $a,b$ for the two contacts on the side of $y$, and $c,d$ for those opposite. We must have $y$ incompatible with both $a,b$, and $c,d$ incompatible, or again the three links are covered at no cost. Thus the first construction applies. The side of $y$ has a leaf by the stronger contact tests. On the opposite side, slack one with an incompatible pair also requires a leaf. Both such leaf cases use smaller slack.

In slack two the opposite piece might have two incompatible nonleaves. By (3) they are adjacent of degree two. Delete both. There are three links with exactly the same contact description as above, the single contact being the third point of their shared edge. There is no isolate, and the same weight sum of six forces two pieces of slack one. Hence both are tens. The crossing argument now gives list $Z$. Here the two crossing edges start at different deleted points, so linearity allows them to have a common contact on the first side. It can occur twice only if its old degree is one. In the ordinary first construction both crossing edges go through $x$, excluding this repetition. We also use this observation below when a piece of slack two with an incompatible pair occurs in the second construction.

**Both neighbours of degree two.** Use the removal of $z,u,v$ and notation $U,L$ from (4). Each member of $U$ has degree at most two in $L$, and a repeated member has degree at most one. For a nonisolated $x\in U$ there are just three possibilities to consider.

1. There is an isolate after removing $x$ and reducing to criticality. Then $s=3$, $E=d=1$, $i=1$ and the weight sum is three by (4). The unique critical piece has slack one and cannot have all pairs compatible since it has capacity at most one. It is therefore a ten. If the isolate already existed in $L$, the edge through $x$ meets a nonadjacent pair of this ten. There is a member of $U$ in the ten, and we can prescribe it while hitting the pair, impossible. Thus the isolate is on the edge at $x$. This gives the second construction with $A$ a single triple and $B$ a ten. For clarity, the point of the ten where we attach has an incompatible partner. The isolate and $x$ alone cannot account for $U$, and any other member must be incompatible with the point of attachment, since otherwise we could meet the added edge through that point.
2. There are no isolates, and all members of $U$ are leaves in $L$. We treat this below.
3. There is a member $x$ of degree two in $L$. We use such an $x$ in (4). There are no isolates and $E=2$ or $3$.

These exhaust the alternatives. In particular an isolate initially in $U$ persists on deleting a nonisolated member, and if two member leaves share an edge we can delete one of them.

### The case of leaves in $L$

As in the nonpositive case, the leaves of $U$ lie on distinct edges and $L$ is connected. Indeed if an edge at an unavailable leaf in another component could be dropped on deleting $x$, we could choose the reduction in (4) to start that way, giving the first alternative above. Add a triple $f$ on three leaves of $U$. If this gives a system in the class, the previous criticality argument applies unchanged since $s-5\lt0$.

If this creates $F$, delete the common cubic centre and the three resulting isolates. The other ends $b_1,b_2,b_3$ of the three spokes form a triple $g$ in the remaining system $B$. We have $s(B)\le s+1\le4$. Reduce $B$ to criticality. The $r$ removed links, three spokes and at most one more link back to $u,v$ give

```math
 7r+8i\le\sum_j w_j\le3(r+3).
```

Thus $r\le2$, with no unavailable points in the pieces. The drop on deleting the centre must be one as a smaller drop raises the left side by 33. Therefore no two of the $b_j$ can be compatible in $B$. We could prescribe them and add the third unavailable leaf to get a minimum transversal of $L$.

If $r=2$, weight at least fourteen with at most five capacity units requires five pieces. At most three contain a $b_j$, and at most one more can meet the extra link back to $u,v$. If $g$ was removed, any other piece has only one possible link. If $g$ survived, the pieces without $b_j$ have total weight at most six, also impossible. If $r=1$, then $i=0$. If $g$ was removed, the $b_j$ would have to be on the same side, since choosing two in different pieces already covers $g$. Other pieces have at most one possible link, and weight four is insufficient. If $g$ survived, its piece contributes at most four, and all others at most three together. Equality would give slack zero on the piece of $g$ and a second piece touching the removed link. Prescribe two of the $b_j$ in the first and hit the link in the second. This contradiction gives $r=0$. Now $B$ is connected, since $L$ was connected and $g$ joins the three ends. By the edge test at slack at most four, $B$ is a single triple. Thus $J$ has ten points, seven edges and transversal number four.

If there is no $F$, sparsity must fail. The minimal violating set in $L+f$ uses all three units of deficit at the points of $f$, so it is the whole connected system. In particular $D(J)=2$. Since $s=3p-D+4$, this requires $s=2$. We give the repair for this case below.

### Removing a degree-two member of $U$

First consider $E=3$. Then $s=3$, $r=1$ and the weight sum is nine. The capacity total is at most three so there are three pieces of slack one, none with all pairs compatible. Thus all three are tens. The links in $L$ have contact sizes $2,2,3$, coming from the two edges of $x$ and one redundant edge. The unavailable-point matching rule applies to every subgroup. Hence there is a perfect matching between links and pieces.

Here is a small finite obstruction, implemented in `three_tens` in [the checker](check_thirty_three.py). In a ten label the leaf and its two neighbours $0,1,2$. The only incompatible noncubic pairs are $01,02$. Every member of $U$ other than $x$ must have one of these labels. Indeed assign each link to a different piece by the matching. If the member were compatible with any choice of contact on that assigned link, we could prescribe it while hitting all links by minimum transversals, impossible.

* Enumerate for each link the multiset of its pieces, two pairs and a triple. Keep all choices permitting a perfect matching. For a singleton incidence in a piece record the special label $0,1,2$ or an ordinary contact. A double or triple incidence is treated as ordinary. It can be met together with any prescribed noncubic point, by the two-edge test since contacts on the same link are nonadjacent. Allowing it to consume no degree from the special labels only enlarges the possibilities. For single incidences allow at most two occurrences of $0$, one each of $1,2$, and no label $0$ in a piece on both links at $x$.
* The list of candidates for $U$ in each piece starts with the special points having room for one more incidence. Try all assignments of the three links to two or three incident pieces. A doubly assigned piece can meet both unless the two labels form a forbidden pair. For each feasible assignment empty the candidate list of any unused piece, and in each singly assigned piece retain only candidates incompatible with its assigned incidence. These removals follow by prescribing a candidate while hitting all links.
* At least two candidates must remain in total. With exactly two, one has to be a leaf of $L$, for a repeated member. A piece with an empty candidate list has no link to $u,v$. Thus it cannot hit all its internal links alone, by criticality of $J$. In particular it needs at least two, and if just two, their labels must be incompatible.

None of the 74,838 label assignments survives these necessary conditions.

We can therefore suppose $E=2$ whenever we remove a degree-two member of $U$. Then $K=L-x$ is critical with weight sum $5-s$. Every point in it is available. The capacity bound in (4) allows at most two components.

**Two components.** Each has positive slack and their slacks sum to $3+s\le6$. Both have incompatible pairs since neither can have capacity two. Both must meet the links of $x$. A component not meeting them could include any of its members of $U$ while keeping a minimum transversal in the rest of $L$, and without such a member connectivity of $J$ fails.

If one component $B$ receives only one contact $b$, it must contain a member $y$ of $U$ by criticality. The other side $A$ has a private pair and a crossing contact. That crossing contact is incompatible with both points of the private pair, or we could prescribe $y$ in $B$. By the two-edge test $s(A)\ge4$. Consequently $s\ge2$ and $s(B)\le s-1$. Add the two edges of $x$ to $A$, treating $b$ as a fresh leaf. This is exactly the test augmentation and gives a critical system with slack $s(A)-3$ between one and $s-1$. It is subcubic and has fewer edges than $J$. Also $y$ is incompatible with $b$, since $A$ can meet its private pair. Hence $B$ comes from the lower slack lists, including $Z$ if necessary. This is precisely the second construction.

If each component gets a private pair, each must contain a member of $U$ by criticality. In each, that member must be incompatible with both points of its pair since the other side can meet its own pair. Both slacks would be at least four, impossible.

There remain two crossing pairs. In each component every member of $U$ there is incompatible with both contacts, since the other side can hit either pair. We claim that even at slack four or five, among noncubic points there is at most one such member, and the two contacts are compatible unless the component is a single triple.

For nonadjacent contacts, the two-edge test gives a critical augmentation with a leaf, of slack one or two, strictly below the current $s$. Thus it is a ten or in $X,Y$ since it has more than one edge. Undo this augmentation by deleting a leaf and a degree-two neighbour on its edge. The `forks` check tests every such deletion where the transversal number drops by one, and every nonadjacent pair of noncubic points in the remainder. In 59 cases there is a noncubic point incompatible with both. In each of them it is unique and the pair is compatible.

For adjacent contacts, if two different members had the property, they too would have to be adjacent by interchanging the roles of the pairs and applying the nonadjacent case. Outside a single triple, each adjacent pair has at least one nonleaf. Indeed (3) with $i\ge2$ at a neighbour of degree at least two gives slack at least six. Choose a nonleaf from each pair. They are incompatible, so (3) forces them to be adjacent of degree two. Deleting them cannot create any isolate. Thus their partners are also nonleaves. All four have degree two and every cross pair is adjacent. This is impossible since deleting the chosen two isolates either remaining point unless it lies on the common edge of the chosen pair.

If the two contacts were themselves incompatible, there would be three pairwise incompatible noncubic points. They must be pairwise adjacent by the nonadjacent case. Outside a single triple two nonleaves among them have degree two. Deleting them cannot leave an isolate, so all three are nonleaves of degree two on a common edge. Here $E=3$, and the weight sum is at least three. Thus there are one or two components with all points available. With two, prescribe the third point and one contact in the other component as in the edge test. With one its slack is at most one. Prescribe the third point while hitting one of the other two edges by the two-edge test. In either case adding the deleted point on the last edge gives an incompatible pair. This proves the claim.

There are at least two members of $U$ other than $x$, so each component has one. If either can hit both links, the other can prescribe its member. Thus both are single triples. This gives $s=1$, ten points, seven edges and transversal number four.

**One component.** Its slack is $s-1$. If it has a leaf it is a ten, a single triple or in $X,Y$ by induction. To restore $L$ add $x$ on two triples. The four contacts are distinct and noncubic, in nonadjacent pairs. A minimum transversal of $K$ meeting both pairs must exist and these transversals are exactly the minimum transversals of $L$, since $x$ is unavailable. The `two_spokes` test in the checker intersects the two sets of minimum transversals hitting the pairs. Among 68,927 nonempty intersections, at most one point other than $x$ remains noncubic and unavailable. This contradicts $|U|\ge3$.

Consequently for every degree-two $x\in U$, $L-x$ is connected, critical and leafless. In particular $L$ has minimum degree two, each neighbour of $x$ in $L$ is cubic, no two members of $U$ are adjacent, and $U$ has four distinct members.

### Four unavailable points of degree two

Call a point set of size at least two **tight** if it spans its size minus two edges. Two tight sets meeting in at least two points have tight union by counting. Each point of a tight set of size at least three lies on an internal edge.

First we show that **no proper tight set in $L$ contains $U$**. We need a separation calculation in $K=L-x$. Suppose its edges split into two nonempty systems $A,B$ on their own supports sharing $q=1$ or $2$ points. We may assume both are connected. For $q=1$ this is automatic, and after ruling out $q=1$ it follows also for $q=2$, as otherwise some component on one side meets the rest at just one point. Put $\delta=\tau(A)+\tau(B)-\tau(K)\ge0$. We have

```math
 s(A)+s(B)=s(K)+8q+4-33\delta .
```

Each side has nonnegative slack. For example if $A$ is not critical, discard $r\ge1$ redundant edges to criticality. Pieces containing shared points contribute at most $4q$ to the weight sum. All others see at most the $r$ links in $K$, hence contribute at most $3(r-1)$ by (2). Thus $s(A)\ge7+4r-4q$. Since $s(K)\le2$, we have $\delta=0$. Each shared point must be unavailable on at least one side, as otherwise the two minimum transversals could save one point.

For an unavailable shared point on side $A$, delete it and reduce to criticality. Put $E=d_A+r$ with $d_A$ its degree in $A$. Now at most $q-1$ pieces contain remaining shared points. Hence

```math
 s(A)\ge8+7E+4-4(q-1)-3(E-1)=19+4E-4q .
```

For $q=1$ this exceeds fourteen. For $q=2$ the two shared points must be unavailable on the same side $A$, since twice fifteen exceeds twenty-two. We can now use the unavailable-point matching rule and get $s(A)\ge12+4E$. Thus $s(A)\ge20$ if either has degree two in $A$.

In fact $s(A)\ge19$ in all cases. Deleting **both** shared points has to lower $\tau(A)$, since otherwise (1) and (2) give $s(A)\ge23+4E$ with $E$ now counting all removed edges and no shared points left. This also proves the shared points are incompatible in $B$. A minimum transversal of $B$ containing both would combine with a transversal of the reduced $A$ to beat additivity. If both are leaves of $A$, they must be nonadjacent since otherwise adding either one back alone would give availability. Join them by a triple with a fresh leaf. The resulting system is in the class and has slack $s(A)-18$. If critical it has positive slack because of the leaf. Otherwise the added edge survives deletion of $r\ge1$ redundant edges, and pieces other than its component have at most $r$ possible links in $K$. Hence the slack after addition is at least $4+7r-4-3(r-1)\gt0$.

Now suppose $S$ were a proper tight set in $L$ containing $U$. Of the six units of degree deficit from three inside $S$, at least four are accounted for by $U$. There are at most two incidences with exterior edges, meaning edges not entirely within $S$. At least two exterior edges exist as $L$ is connected with minimum degree two. After deleting any $x\in U$ both sides still have edges, since $x$ has at least one incident edge inside, and all four members of $U$ lie on distinct internal edges. The two sides must share at least two points in $K$ by the calculation above. Thus there are exactly two exterior incidences, at distinct points $h,j$ outside $U$, unchanged by all four deletions. Each has degree two inside and one outside before deletion. All edges of $L$ through members of $U$ are internal.

The inside after each deletion has deficit $D=3$, since $x$ loses both its edges inside and no other point becomes isolated inside. Its slack is therefore one modulo three. The exterior side is fixed. If it is the side $B$ of smaller slack, the inside has slack at least nineteen and at most twenty-two. It cannot have slack twenty-two since the exterior side would have slack zero with leaves $h,j$, impossible by the noncritical estimate and the zero-slack case. Thus the inside has slack nineteen. Both $h,j$ must be leaves inside after each deletion, since a degree of two costs at least twenty. Neither can be adjacent to all four members of $U$ on just two inside edges.

If the exterior side is $A$, the inside has slack at most three, hence one. It is critical by the noncritical estimate. So $h,j$ are incompatible inside, and at least one is a leaf there. Each of the four members of $U$ must therefore be adjacent in $S$ to at least one of $h,j$. There are just four incidences available at $h,j$, and each can meet at most one member of $U$. Thus each member uses just one incidence, and no edge contains both $h,j$. Deleting any $x$ leaves a nonadjacent leaf and nonleaf, which are compatible. This proves the assertion about tight sets.

### Adding the four possible triples

For each of the four triples $f$ of $U$ the system $P=L+f$ is linear and subcubic, with $s(P)=s-5\lt0$. The same criticality argument as for leaves in $L$ shows that this either creates $F$ or fails sparsity. In the latter case there is a tight set in $L$ containing $f$. When $D(J)\ge3$ at most one triple can avoid $F$, by taking the union of two tight sets and using the preceding assertion.

Here is the promised repair when $D(J)=2$, which as noted requires $s=2$. Suppose there is no $F$ and take the unique minimal violating set of $P$ as in the zero-slack proof. If the set contains a degree-two point of $P$, some neighbour of it in the set is cubic there, since there are only three deficit units and its two edges have four distinct other points. Delete that cubic neighbour $v$. Sparsity is restored and $P-v$ has $D=3$ and slack at most one. If $r\ge1$ redundant edges are then deleted, there are at most $(3+r)/2$ nontrivial components. By (1) the slack before the further deletions is at least $5r-2$, impossible. Thus $P-v$ is critical. There are no isolates since $P$ has minimum degree two in the four-member case. In the earlier case of adding a triple on leaves, the minimal violating set is the entire system, so this also holds. Hence $P-v$ is connected, and has a leaf. By the already completed slack-one case it is a ten. The [three-spoke test on tens](check_leaf.py) tries all restorations by nonadjacent pairs with distinct noncubic contacts. None of the 104 and 98 respective linear subcubic extensions avoiding $F$ has both minimum degree two and transversal number five, as would be required by $s(P)=-3$.

This finishes the earlier case of adding a triple on leaves. In the four-member case $L$ has six degree-two points. The minimal violating set must avoid both such points outside $U$ and the fourth member of $U$, as these have degree two in $P$. Thus it is proper and tight in $L$. Two such sets for different triples would have a proper tight union containing all four, impossible. Consequently in every case at least three of the four additions create $F$. Any exception belongs to a proper tight set containing precisely three of the four points.

Use the [four-colour enumeration](check_leaf.py), as follows. In the eight triples on the four members of $U$ replace each member by a colour on the pair of other points. The pairs form a simple graph of maximum degree three, with two disjoint pairs of each colour. In a new $F$ there are two alternatives.

* If the added edge contains the centre, the two pairs of its centre colour are opposite edges of a four-cycle with the two other colours on the remaining edges.
* Otherwise three differently coloured pairs meet at the centre and their other ends form an old triple. This triple contains no coloured pair or vertex incident with three pairs.

Since at least three additions create $F$, the supports of any two colours meet. Enumerate the multiset of nonempty incident colour sets at points, of sizes at most three, with each colour used four times. Choose one of the three perfect matchings per colour, discarding repeated pairs. For each colour triple with no four-cycle witness choose an old triple as above, or mark the colour triple as needing the tight set test. At most one mark is allowed. Check linearity, the degree bound and exclusion of $F$ in the displayed old triples together with the eight original ones.

Thirty patterns already have eight edges on ten points including all four members of $U$. They give a tight set, impossible even if it is the whole of $L$ since $8\cdot10+7\cdot8+4-(s+21)$ is not divisible by 33 for $1\le s\le3$. In the remaining 96 patterns there is one mark. Try all intersections of the required tight set with the displayed points, containing precisely the three marked colours and an entire incident edge of each. All edges on the marked colours are displayed, so this is necessary. In each case at least four incidences from inside points to exterior triples are already visible. Together with three deficit units at the marked colours this exceeds six. This excludes the last case and completes the classification in order of slack.

## The final attachments

We return to $J=H-x$ for a cubic point $x$ of $H$, with $J$ connected and containing a leaf. Since $D(J)\ge4$, neither a ten nor a single triple can occur. The list now has only 22, 15 and 34 point cases. To restore $H$ the six contacts on the three edges through $x$ must be distinct noncubic points of $J$ in nonadjacent pairs, and include all its leaves. No minimum transversal of $J$ can meet the three pairs, since $\tau(H)=\tau(J)+1$.

The [attachment verifier](check_thirty_three.py) generates both constructions as specified. It fixes the order of $a,b$ in the first by allowing both orders of $c,d$. For $Z$ the roles of $z,x$ can be exchanged. There are 16 generation records with distinct contacts and 32 with a repeated contact, all leafless. In the second the leaf chosen is unique or lies in a single triple. It takes unordered pairs of candidate pairs since $u,v$ are interchangeable. It checks the degree limit, linearity and exclusion of $F$. No quotient by all isomorphisms or test of sparsity on the generated cases is needed.

| Points in $J$ | Generated cases | Choices of three pairs | Choices missed by all minimum transversals |
| --- | --- | --- | --- |
| 15 | 72 | 96,428 | 88 |
| 22 | 32 | 386,827 | 0 |
| 34 | 800 | 103,397,226 | 0 |

The choice count uses a distinguished leaf to specify the first pair. In each of the 88 missed cases the restored system fails the structural checks. For the minimum transversal calculation, branch on the point used on any one remaining triple, remove its incident edges and add one to the least remaining cost. The empty system has cost zero. A set of three specified contacts extends to a minimum transversal exactly when deleting those points lowers the cost by three. The program first checks a sample of actual minimum transversals for witnesses, then tests all eight ways of prescribing a point from each pair whenever this first step gives no witness. Thus success is independent of sampling. This exhausts the cases and proves (C), hence $11\tau\le3n+2m$.

## Sidon subsets

Suppose $A$ is a finite set of $N$ real numbers with at least five positive distances on any four points. Take the triples in arithmetic progression. By [Ma and Tang, Lemmas 2.5 and 5.2](https://arxiv.org/pdf/2602.23282v2), they form a linear system avoiding $F$. No point can be the middle of two progressions, since two different reflected pairs about it give four points with at most four distances. The least and greatest points used by any nonempty family cannot be middles in the family, giving sparsity. Also a collision of sums of pairs on four distinct points would give two different pairs reflected about the same point. Consequently a set avoiding the progression triples is Sidon, including the condition on repeated summands.

With $n$ nonisolated points, $m$ edges and $c$ nontrivial components we get $m\le n-2c$. Removing a minimum transversal leaves a Sidon subset of size at least

```math
 N-\frac{3n+2m}{11}\ge\frac{6N+4c}{11}.
```

For reproduction use Python 3.12 or later with assertions enabled. Run [the ten-point enumeration](check_local.py), [the spoke and four-colour checks](check_leaf.py) and [the slack and attachment checks](check_thirty_three.py). They use only the standard library and verify the finite cases of this argument.
