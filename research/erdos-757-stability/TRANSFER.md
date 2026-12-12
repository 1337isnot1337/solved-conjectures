# A bound in unrestricted degree for the Sidon subset problem

**Research proof for [Erdős 757](https://www.erdosproblems.com/757), 12 December 2026.** This continues the [six-elevenths argument](THIRTY-THREE.md) and uses the [degree-three theorem](FORTY-TWO.md). We use an additional exclusion due to Open Problems Lab, and transfer the degree-three estimate by describing how a point of degree four can split a near-extremal system. This proof includes finite checks. No independent review or Lean verification. The exact constant remains open.

Use the [same class](THIRTY-THREE.md#the-claim) of finite linear triple systems in which each nonempty family of edges spans at least two points more than its size. Exclude $F$ and $Q_8$, where

```math
 F=\{012,034,056,135,246\},\qquad Q_8=\{035,046,145,167,236,257\}.
```

In other words $Q_8$ consists of three disjoint pairs through each of two centres, on the same other six points. By linearity the two perfect matchings on those points form one six-cycle. This is [class Q of Open Problems Lab](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/explorer/erdos757/aprime/README.md). We continue to write $n,m,\tau$ for the number of points, number of edges and minimum size of a transversal.

**Theorem.** Every connected critical system in Q with an edge satisfies

```math
 W=240\tau-62n-47m\le15.
```

Equality requires $n=17,m=13,\tau=7$. Critical means that deleting any one edge reduces $\tau$.

**Application.** In any finite set of $N$ reals with at least five distinct positive distances on every four points there is a Sidon subset of size at least

```math
 \frac{131N+79c}{240},
```

where $c$ counts components with edges of the progression system. Indeed this system lies in Q by the [progression reduction](THIRTY-THREE.md#sidon-subsets) and [Open Problems Lab's eight-point exclusion](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/explorer/erdos757/census/Q8.md). We checked the [upstream certificate](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/explorer/erdos757/census/q8_certificate.json). Of the 729 choices of middles, 634 repeat a middle. The listed integer combinations of the six progression equations force a coincidence in 35 cases and a sum collision on four distinct points in the remaining 60. Both are impossible.

Delete redundant edges to criticality without changing $\tau$. We still have at least $c$ nontrivial components, since a last edge cannot be redundant. Each such component has $m\le n-2$, so the theorem gives $240\tau\le109n-79$. Keep all points outside the transversal, including isolates. This proves the claim. The gain in the uniform coefficient over $6/11$ is $1/2640$.

## Ingredients and induction

Write

```math
 D=n-m,\qquad h=8n+7m+4-33\tau,\qquad V=42\tau-10n-9m.
```

The useful identities are

```math
 W=V-4D+24-6h,\qquad
 n+D=14h+21-11(7-V).
```

We have $h\ge0$ on connected critical systems by the [previous theorem](THIRTY-THREE.md#the-claim). Also $D\ge2$ and $D+h\equiv 1$ modulo three. If $h=0$ then $D=4$, since $h=3(3n+2m-11\tau)-D+4$ and the parenthesized quantity is nonnegative. A connected critical subcubic system with an edge satisfies $V\le7$ by the [degree-three theorem](FORTY-TWO.md). It has a noncubic point since $D\ge2$. This proves the present theorem in that case. In fact $h\ge1$ gives $W\le13$ since $4D+6h\ge18$ by the congruence, while $h=0$ gives $W\le15$ with equality only when $n=17$ by the identities.

Assume the theorem fails. Choose a counterexample $H$ with a minimum number $M$ of edges, and then a minimum number of points of degree at least four. It has $W(H)\ge15$ and has a point of degree at least four. A system of the equality parameters has weight exactly 15 and is allowed. Thus those parameters alone would contradict our choice of $H$.

We use the [strict matching rule](THIRTY-THREE.md#a-matching-rule) in a connected critical system. A point that occurs in some minimum transversal is available, and two that can occur together are compatible. A smaller connected critical piece has capacity one if all its points are available, increased to two if all pairs are compatible. Otherwise the capacity is zero. Every nonempty group of positive-capacity pieces must meet more links than its total capacity. The pieces are vertex-disjoint. All edges outside their retained edge sets that meet them are links. In particular a single piece cannot cover all its incident links by a minimum transversal inside that piece.

After any point deletions remove $r$ further edges without changing the remaining $\tau$ to obtain critical pieces. Count $i$ isolates separately. If we deleted $q$ points incident with $d$ edges in all, put $E=d+r$. For a drop $t$ in $\tau$ on point deletion the piece weights sum to

```math
 W+62q+47E+62i-240t. \tag{1}
```

Any piece of nonnegative weight smaller than $H$ has all points available. Indeed, by induction on edge count, deleting an unavailable point gives $t=0$ and sum at least $62+47E$ if the original weight is nonnegative. But positive weights sum to at most $15(E-1)$ by the matching rule and minimality of $H$. The argument applies to $H$ too.

### Replacing a leaf

In any connected critical piece $A$ with a leaf $z$ on $zuv$, replace this edge and $z$ by a copy of

```text
012 134 235 367 468 479 589
```

identifying $0,1$ with $u,v$ in either order and using eight new points for the rest. The change in $(n,m,\tau)$ is $(7,6,3)$, so **the weight rises by four**. The ten-point system is critical in Q, and at minimum cost each of its two contacts can be prescribed individually but they cannot both be prescribed. Both can be included for one extra point. This is exactly the old contact cost rule with three added to every cost. The rule also applies after deletion of an exterior edge. After deletion of an interior edge use a minimum transversal of the old system with $zuv$ deleted, and three points covering the remaining interior, to see the required drop. Thus criticality is preserved.

Linearity holds since the exterior has no edge on both contacts. Sparsity follows by adding the two inequalities for nonempty parts and losing at most two points in their intersection. Neither forbidden configuration can straddle the two parts, since any nontrivial partition of its edges shares at least three points between the parts. These small facts are checked in the [program](check_transfer.py).

It follows that a smaller critical piece with a leaf and weight at least 11, with **strictly fewer than $M-6$ edges**, has parameters $n=10,m=7,\tau=4$ and weight 11. Indeed the replacement gives weight at least 15 and minimality applies.

### Contact tests

The following facts apply to a connected critical piece with at most $M-3$ edges.

* At weight at least three, a point cannot be incompatible with two distinct nonadjacent points. Otherwise for such $y$ and $a,b$ add $vab,vyz$ on new points $v,z$. This two-edge test preserves Q by peeling at $z$ and then $v$. The transversal number increases by one, giving weight larger by 22. The new edges are essential by availability. If the enlargement were critical this would contradict minimality. Otherwise reduce it by $r\ge1$ redundant edges to criticality. The piece containing the two new edges contributes at most 15. All other positive pieces meet only the $r$ possible links in the old system and contribute at most $15(r-1)$. The new weight before reduction is at most $15r-47r<0$, impossible.
* At weight at least three, two leaves cannot share an edge outside a single triple. Deleting their neighbour gives $E\ge2,i\ge2$ in (1), requiring at least $3+62+47E+124-240>15(E-1)$.
* With the same weight bound, deleting two incompatible points gives $t\le1$. Thus the required weight is at least $3+47E-116+62i$. At $E\ge4$ this exceeds $15(E-1)$, and at $E=3$ we must have no isolates and two positive pieces, since the demand is at least 28.

Consequently through this range three pairwise incompatible points force a single triple. By the first test they are adjacent in pairs. Outside a single triple at least two must be nonleaves. Deleting those two gives $E=3$, so both have degree two. There can be no isolate. Thus the third is also a nonleaf, and applying the calculation to every pair gives three degree-two points on one edge. If they were on three different edges, deleting two would isolate the third. Now delete two, prescribe the third in its remaining piece and a contact of one other removed edge in the opposite piece, and add the deleted point of the last removed edge. This is a transversal of at most minimum size containing an incompatible pair.

Also two distinct points cannot have two distinct common incompatible partners. The two pairs must each be adjacent by the first test. Outside a single triple, choose one nonleaf on each side. They are incompatible and hence adjacent of degree two by the calculation, and neither of their partners can be a leaf, since those would become isolates. Thus we would have four pairwise adjacent degree-two points. Taking one neighbour on each of the two edges at a fixed point, their deletion would isolate that point. All cross pairs are incompatible, so the no-isolate conclusion applies to cross deletions. To see that a cross deletion suffices, take the partner of the fixed point from its own pair and one point from the opposite pair on the other edge. This is impossible.

At weight at least 11 the conclusions strengthen. No incompatible pair can have $E\ge3$, since even at $E=3$ we need weight at least $11+141-116=36>30$. Thus any incompatibility involves a leaf. The only possible incompatible pairs are a leaf with a degree-two neighbour. Indeed, two leaves with a common neighbour on separate edges are impossible by the same two-isolate estimate. For two incompatible leaves on separate edges apply the first test at one leaf to the other and one of the first leaf's neighbours. They would be adjacent, since the first leaf is incompatible with any neighbour. This would give the forbidden common neighbour. The single triple has weight 7. In particular the two neighbours of any leaf at weight at least 11 have degree two.

Together with the replacement, this gives an upper bound of 11 per one-slot piece with fewer than $M-6$ edges. A two-slot piece contributes at most 15. Hence for pieces in that size range the total positive weight on $j$ slots is at most $11j$.

## Delete a point of large degree

Let $x$ have degree $d\ge4$ in $H$. For (1) we have $t=1$ by availability. Thus

```math
 \sum W_i=W(H)+47E-178+62i .
```

At $E=5$ we would need at least 72, greater than $15(E-1)$. Larger $E$ are impossible too. So $d=E=4$, there are no isolates, and $H-x$ is critical with the piece weights summing to $W(H)+10\ge25$.

Every piece has all its points available. Otherwise deleting an unavailable point from that piece and using (1) internally gives its weight at most $15(E'-1)-62-47E'\le-109$, where $E'\ge1$ is the internal number of links. The positive weights outside total at most 45. Thus there are two or three pieces on at most three slots. We call the four pairs on the removed edges the links for this deletion. The eight contacts are distinct and each pair is nonadjacent in its piece if internal. Each piece meets at least two links. We cannot hit all four links by minimum transversals of the pieces, since restoring $x$ costs one.

### Three pieces

Each has one slot. If each has fewer than $M-6$ edges, each has weight at least $25-2\cdot11=3$. The only other case is that two are single triples, since there are $M-4$ edges in all. Here the third has weight at least 11 and the triples have weight 7.

We give the possible distributions of the eight contacts. A piece with just two contacts has them on different links and they are incompatible. Otherwise this piece alone could cover all its incident links. A piece with a private pair can hit that pair with any one further prescription in the piece by the contact tests.

* For counts $2,2,4$, if the first two pieces are joined by two links we violate strict matching. With one link between them the last piece has a private pair and two crossing contacts. Hit the private pair with one crossing contact in that piece, leaving two different links that the other two pieces can take separately. With no link between the first two the last has two links to each, so some two contacts from different sides are compatible by the common-partner test. Use those and again the other two pieces take one each.
* For $2,3,3$ call the pieces $A,B,C$. With a private pair in each of $B,C$, hit both and one crossing link in $B$, leaving one for $A$. With a private pair only in $B$, this piece takes it and its other link to $C$. The other two links join $A,C$ and they take one each. With no private pair there is one link from $A$ to each of $B,C$ and two between $B,C$. If $B$ could hit any two incident links, $A,C$ could divide the remaining two between them. The same holds with $B,C$ exchanged. Thus $B,C$ are both single triples.

In the last possibility $A$ has weight at least 11. Its two contacts are a leaf $p$ and its neighbour $q$ by the tests. Write their edge as $pqr$. Replace this edge of $A$ by the ten-point system above, using $r$ in role 0 and $q$ in role 1. This gives the same parameters as $H$, since adding $B,C,x$ and the four links increases $(n,m,\tau)$ by $(7,6,3)$. But this replacement has strictly fewer points of degree at least four. The degrees at $q,r$ are three and two as in $H$, and the high point $x$ has disappeared. Minimality rules this out.

### Two pieces

Neither can be a single edge since $15+7<25$ and neither can have just two edges, because a connected two-edge system is not critical. Thus each has fewer than $M-6$ edges. One piece $A$ has two slots and the other $B$ has one. Indeed two one-slot pieces would have weight at most 22, and two two-slot pieces would need four slots. We have

```math
 W(A)\ge14,\qquad 10\le W(B)\le11 .
```

If $B$ has a private pair, it is the only link missed by $A$ since $A$ meets at least three links. Hit it with another contact in $B$ and assign the other two links to $A$. Otherwise $B$ cannot have three or more contacts, since they would be pairwise incompatible, forcing a single triple. So $B$ has two contacts, necessarily incompatible. Its two links cross to $A$ at points $a,b$. The other two links are private pairs $P,Q$ in $A$. No minimum transversal of $A$ meeting both $P,Q$ can contain $a$ or $b$ since $B$ could hit the last link.

The [seventeen-point test](#the-seventeen-point-test) below rules out $W(A)=15$. Otherwise $A$ would have the equality parameters, and adding a point on the two private pairs would already create $F$ or $Q_8$. That addition is a subsystem of $H$. Thus $W(A)=14$, $W(B)=11$ and $W(H)=15$. By the leaf replacement and the contact tests, $B$ has ten points and seven edges, and its contacts are its leaf and a degree-two neighbour.

## Removing several high points

Call a degree-four point high. Every high point $x$ has the decomposition just proved, with a ten-point piece $B_x$. Its two contacts with the links have degrees two and three in $H$. Every edge meeting $B_x$ and going outside it is one of its two links through $x$.

No high point lies in $B_x$. Indeed such a point $y$ would be internal, with no link to the outside. In $H-y$ the large piece at $x$ and $x$ stay connected, using the two private pairs at $x$. The rest outside that connected component has at most nine points. This contradicts the decomposition just proved for $y$, in which both pieces have at least ten points. For the latter count the large piece has weight 14, so $V=4D-10+6h$ there. At $h=0$ this gives $D=4,V=6$ and the identities would give $n=6$, impossible for a system with $m=2$ critical and connected. At $h\ge1$ the identities give $n\ge10$ directly.

Also a high $y$ cannot be the outside endpoint of one of the two crossing links at $x$. In $H-y$ only one of them would survive, since the two outside endpoints are distinct. The ten-point piece could cover this one link internally at minimum cost, making it redundant, contrary to criticality of $H-y$. Thus in $H-y$ the whole of $B_x$ remains connected to $x$, so $B_x$ is disjoint from $B_y$. In particular all these pieces are pairwise disjoint.

If there are $l$ high points, count the total deficit of degrees from three. Each $B_x$ contributes $30-21-2=7$ to that deficit, and $x$ itself contributes $-1$. All other contributions are nonnegative. Thus

```math
 3D\ge6l.
```

Choose an inclusion-maximal set of pairwise nonadjacent high points, say $k$ of them. Remove those $k$ points and their ten-point pieces, giving $R$. At each selected point the four incident edges and the seven edges of its ten-point piece are distinct from all those counted at the others. Thus $D(R)=D(H)$. It costs at most five points per selection to restore a transversal, using the selected point and four in its piece. Consequently

```math
 V(H)\le V(R)+k.
```

By maximality $R$ is subcubic. Reduce it to criticality without decreasing $\tau$. Each resulting nontrivial component satisfies the degree-three bound $V\le7$ and $D\ge2$, so $V\le7D/2$. The same holds for isolates. Restoring each redundant edge decreases $V$ by nine and $7D/2$ by only $7/2$. Thus

```math
 V(H)\le 7D/2+k\le4D .
```

But $15=W(H)=V(H)-4D+24-6h$ implies $h\le1$. If $h=0$ then $D=4$ and $V(H)=7$, giving the allowed equality parameters. Thus $h=1$ and $V(H)=4D-3$.

This leaves at most three units of loss in the inequalities

```math
 V(H)\le V(R)+k\le 7D/2+k\le4D.
```

Each redundant edge in the reduction of $R$ costs $9-7/2$ units and an isolate costs $10+7/2$. A piece with $D_i\ge3$ costs at least $21/2-7$. All these numbers exceed three. Thus $R$ is critical with no isolates, each piece has $D_i=2$ and $V_i\ge4$, and restoring a transversal must cost all $5k$ points, since saving one would gain 42 units.

In each piece of $R$ every pair is compatible. Indeed the [small-slack description](FORTY-TWO.md#all-orders-in-the-small-slack-description) applies since its slack $7-V_i$ is at most three. An incompatible pair would force slack two and a construction from tens alone. A ten has $D=3$, and each join gives $D(A)+D(B)-1$, so this cannot give $D_i=2$.

Take one selected $x$. Its two private pairs $P,Q$ and the pair $a,b$ of outside contacts on the crossing links all lie in $R$. These six points cannot lie in the same piece. Otherwise that piece together with $x$ and the two edges on $P,Q$ would have just one more point than edges, violating sparsity. Thus we can choose a point from each of the three pairs, with at most two chosen in each piece. In detail, choose points in two different pieces from different pairs, which is possible unless the union of the three pairs is in just one piece, then take either point of the remaining pair. Prescribe the three points in a minimum transversal of $R$. Using four points in $B_x$ including the contact on the remaining crossing link saves $x$. Each other selected point with its ten still costs at most five. This is the required contradiction and proves the theorem subject to the finite test.

## The seventeen-point test

Here $n=17,m=13,\tau=7$ and the system is critical in Q, so $h=0$. The [small slack and deletion estimates](THIRTY-THREE.md#the-capacities-for-small-slack) imply minimum degree at least two and maximum degree at most four. As the total degree is 39 the list of degrees strictly above two is one of

```math
 (4,4,3),\qquad (4,3,3,3),\qquad (3,3,3,3,3).
```

We need the following assertion. Take two disjoint nonadjacent pairs $P,Q$, meaning no edge contains either pair. Among points outside the pairs, if at least two are missed by **every** minimum transversal meeting both pairs, a fresh point $x$ with edges $xP,xQ$ creates $F$ or $Q_8$.

The [program](check_transfer.py) generates the systems and tests the assertion. Here is a detailed description of the reduction.

1. Use thirteen lines for the thirteen triples. First place the points of degree above two. Choose the subsets of two or three such points on lines, using no pair twice, then add the necessary singleton and empty subsets. Sort the lines, and omit repetitions under permutations of points of the same prescribed degree.
2. Each remaining point has degree two, so it joins two lines in a simple graph. Adjacent lines cannot already share a point. The required graph degrees are three minus the numbers of points placed on the lines. Finish one line at a time. In choosing its neighbours, lines with identical initially placed sets and identical neighbours so far are interchangeable. Use an initial segment of each such class. This keeps representatives of all possibilities.
3. Prune a partial graph if a subset of $j$ initially placed points leaves $r$ uncovered lines, among which there is already a matching of size at least $r+j-6$. These choices yield a cover by at most six points using one more point for each still uncovered line. To do this with bit sets, record the possible sets of matched lines, starting with the empty mask. On adding a graph edge, also allow its two bits to be adjoined to any recorded mask disjoint from them. All edges newly considered for the same line use that line, so at most one can occur in a matching. Compare with the precomputed union of forbidden masks from the pruning test.
4. Test $F$ and $Q_8$ at each completion. No extra sparsity filter is necessary. The remaining lists all have transversal number seven by branching on a chosen point of one uncovered line. For each point store the minimum transversals containing it. Take unions within the two pairs and their intersection between the pairs. The result is nonempty. Count points outside both pairs absent from all its transversals and run the forbidden-configuration test on the extension whenever this count is at least two.

The counts are generation records, without full isomorphism reduction.

| Degrees above two | Completed graphs after pruning | Avoid both exclusions | Pair choices needing the last test |
| --- | --- | --- | --- |
| 4, 4, 3 | 156 | 24 | 288 |
| 4, 3, 3, 3 | 232 | 24 | 288 |
| 3, 3, 3, 3, 3 | 526 | 28 | 288 |

Every one of these 864 extensions contains a forbidden configuration. This is precisely the assertion needed for the two private pairs.

For reproduction run [check_transfer.py](check_transfer.py) with Python 3.12 or later and assertions enabled, in addition to the [degree-three checks](FORTY-TWO.md#reproduction) and their stated dependencies.
