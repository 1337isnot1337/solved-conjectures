# Saving several centres in a transversal

**12 December 2026.** This continues the [transfer argument](TRANSFER.md) and uses the [subcubic theorem](FORTY-TWO.md). We improve the estimate when several points have high degree by choosing the ones to omit from a cover simultaneously. This is a written argument, using the earlier finite checks. No independent review or Lean verification. The optimal density in [Erdős 757](https://www.erdosproblems.com/757) remains open.

Use class Q of [Open Problems Lab](https://github.com/kyleglsn22-spec/open-problems-lab/blob/fe9f14889fbc6274c1eddd67692e3d750474b152/explorer/erdos757/aprime/README.md) as in the transfer argument. The systems are linear triples, with each nonempty family of edges spanning at least two more points than edges. Both $F$ and $Q_8$ are excluded. Write $n,m,\tau$ for the numbers of points and edges and the minimum transversal size. A critical system has its transversal number reduced by deleting any single edge.

**Theorem.** Every connected critical system in Q with an edge satisfies

```math
 W=174\tau-45n-34m\le11.
```

Consequently a finite real set of $N$ points in which every four determine at least five distinct positive distances contains a Sidon subset of size at least

```math
 \frac{95N+57c}{174},
```

where $c$ counts components of the arithmetic progression system containing edges. Indeed the [same reduction](TRANSFER.md) applies. After removing redundant edges each critical component with an edge has $m\le n-2$, so $174\tau\le79n-57$. Keep the remaining points outside the transversal, including all isolates. This improves the uniform coefficient by $1/6960$ over $131/240$. The gap to $5/9$ is $5/522$.

## From the weight to the structure at a high point

Keep the notation

```math
 D=n-m,\qquad h=8n+7m+4-33\tau,\qquad V=42\tau-10n-9m.
```

Thus $W=V-3D+16-4h$. For the systems in the theorem, $D\ge2$, $h\ge0$ and $D+h\ge4$ by [the earlier identities](TRANSFER.md#ingredients-and-induction). If $h=0$, then $D=4$ and the preceding transfer estimate gives $V-16+24\le15$, so $W\le11$. In maximum degree three we have $V\le7$, also giving $W\le11$. In particular a counterexample has $h\ge1$ and

```math
 U=V-3D\ge4h-4\ge0. \tag{1}
```

Choose a counterexample $H$ with as few edges as possible, say $M$, and then with as few points of degree at least four as possible. Call these points high. As in the transfer proof, a point available in some minimum transversal is called available, and two points we can include together are compatible. A critical piece with all points available has capacity one, increased to two if all pairs are compatible. Otherwise the capacity is zero. Every nonempty group of positive-capacity pieces in a connected critical system must touch more links than its total capacity by the [strict matching rule](THIRTY-THREE.md#a-matching-rule). The pieces are disjoint, and all edges meeting them other than their own retained edges are links.

We detail the changes to the [weight argument](TRANSFER.md#ingredients-and-induction). Delete $q$ points, losing $d$ edges and reducing $\tau$ by $t$. Remove another $r$ redundant edges to criticality, and put $E=d+r$. If $i$ isolates remain, the weights of the nontrivial critical pieces sum to

```math
 W+45q+34E+45i-174t. \tag{2}
```

Every positive-weight piece smaller than $H$ has all points available. Indeed by induction on edge count, deleting an unavailable point gives $t=0$ and the resulting weights sum to at most $11(E-1)$ by strict matching and minimality of $H$. Thus a piece with an unavailable point has weight at most $11(E-1)-45-34E\le-79$. This includes a deletion from $H$ as well.

### Contact tests for the new weight

We use the following consequences for pieces with at most $M-3$ edges and weight at least three.

1. No point $y$ is incompatible with two distinct nonadjacent points $a,b$. Otherwise the two-edge test with new points $v,z$ and edges $vab,vyz$ increases $\tau$ by one and $W$ by sixteen. The [augmentation argument](TRANSFER.md#contact-tests) applies unchanged. Both new edges are critical, and if $r\ge1$ edges are redundant, the piece of the new edges contributes at most eleven. Other positive pieces contribute at most $11(r-1)$ by strict matching in the old system. The weight before reduction would be at most $11r-34r$, impossible.
2. Outside one triple, two leaves cannot share an edge or a neighbour. Deleting such a neighbour gives $E\ge2$ and $i\ge2$, demanding weight at least $3+45+34E+90-174\gt11(E-1)$.
3. Deleting two incompatible points gives $t\le1$, so the required weight is at least $3+34E-84+45i$. This excludes $E\ge4$. At $E=3$ the demand is at least 21, so no isolates occur and there are two positive pieces. An additional nonpositive piece with all points available would exceed the capacity budget, and one with an unavailable point would contradict the weight demand.

Thus three pairwise incompatible points force a single triple, and two distinct points cannot have two distinct common incompatible partners. The [contact arguments](TRANSFER.md#contact-tests) use just these three consequences. To recall the key step, incompatible nonleaves have to be adjacent of degree two, and deleting them leaves no isolate. For three pairwise incompatible points outside a single triple this forces three degree-two points on one edge. Delete two. Prescribe the third in its own remaining piece, hit one other removed edge in the opposite piece, and add the deleted point of the last uncovered edge. This gives a forbidden compatible pair. For the common-partner test the four points would all have degree two and be pairwise adjacent. Deleting two from opposite sides, one on each edge through a remaining point, would isolate it.

If the weight is at least eight, $E=3$ for an incompatible pair would require weight at least $8+102-84=26\gt22$. Thus every incompatibility is a leaf and a degree-two neighbour. Indeed a leaf is incompatible with each neighbour, and two incompatible leaves on separate edges would have a common neighbour by the first test. A single triple has weight five.

The [leaf replacement](TRANSFER.md#replacing-a-leaf) by a ten changes $(n,m,\tau)$ by $(7,6,3)$ and increases $W$ by three. Thus a piece with fewer than $M-6$ edges and capacity one has weight at most eight. Otherwise it has a leaf by the preceding test and yields a smaller counterexample by replacement.

### Deleting a high point

Let $x$ be high. Its deletion gives $t=1$ in (2) and requires at least $12+34E-129+45i$. At $E=5$ this is at least 53, greater than $11(E-1)$. Consequently $E=4$, so $x$ has degree four and $H-x$ is critical, with no isolates and weights summing to $W(H)+7\ge19$. All pieces have every point available, since the positive sum is at most 33 and an unavailable point costs at least 79. There are two or three pieces on at most three slots. The links through $x$ give four disjoint pairs.

Three pieces would have one slot each. Unless two are single triples, each has fewer than $M-6$ edges and weight at least $19-2\cdot8=3$. If two are single triples, the third has weight at least nine. Apply the [three-piece argument](TRANSFER.md#three-pieces) to these weights. It uses only the contact tests above and the impossibility of hitting all four pairs internally. In detail the contact counts are $2,2,4$ or $2,3,3$. In the former case a private pair can be met together with any one other prescription, or the common-partner test supplies two compatible contacts. This leaves two distinct links for the other pieces. In the latter case the same private-pair test works whenever there is a private pair. With all pairs crossing, each of the two three-contact pieces must be a single triple. The other piece then has a leaf and a degree-two neighbour as contacts. Replacing their leaf edge by a ten as in that argument keeps all parameters of $H$ and reduces its number of high points. This contradicts the choice of $H$.

With two pieces neither can be a single triple since $11+5\lt19$. Each has fewer than $M-6$ edges, since two intersecting edges alone are not critical. Two pieces of capacity one could supply at most sixteen, so there is one piece $A_x$ of capacity two and one $B_x$ of capacity one. Necessarily

```math
 W(A_x)=11,\qquad W(B_x)=8,\qquad W(H)=12.
```

The [two-piece argument](TRANSFER.md#two-pieces) shows there are just two contacts with $B_x$, on distinct links. A private pair there would allow a second prescription and any three contacts on distinct links would have to be pairwise incompatible. Its two contacts are incompatible and hence a leaf and a degree-two neighbour. The four links have the form

```math
 xP,\quad xQ,\quad xap,\quad xbq,
```

where $P,Q$ are pairs in $A_x$, $a,b$ are also in $A_x$ and $p,q$ in $B_x$. We need no test of the order of $A_x$ beyond the following elementary size bound.

By a ten here we mean a ten-point, seven-edge system with transversal number four. In fact $B_x$ has these parameters. If it had more than seven edges, replace the whole piece by the ten in the [leaf replacement](TRANSFER.md#replacing-a-leaf), in roles $0,1$ at its two contacts. This preserves the contact cost, up to the difference of the two internal transversal numbers. At minimum cost one can include either contact separately. Including both costs one extra. All exterior edges stay critical. On deleting an interior edge, take a minimum transversal of $A_x$, the point $x$, and three points for the remaining interior. The resulting drop is one since $\tau(H)=\tau(A_x)+\tau(B_x)+1$ before replacement. Sparsity and linearity are preserved by joining along the two contacts. A forbidden configuration cannot cross such a join, by the same partition test used for the leaf replacement. This gives a smaller counterexample since the ten too has weight eight.

For $m\le7$ and weight eight the only possible parameters are $(10,7,4)$. Weight eleven is impossible for $m\le7$, hence $A_x$ has at least ten points too. Both observations follow by substituting $1\le\tau\le m$ and $m+2\le n\le2m+1$ in $45n=174\tau-34m-W$. The upper bound on $n$ follows by connectedness.

The [disjointness argument](TRANSFER.md#removing-several-high-points) now applies. No high point is in $B_x$. Deleting one there would leave at most nine points off the component of $A_x$ and $x$. Neither $a$ nor $b$ is high, since its deletion would leave a single link out of $B_x$, redundant in a critical remainder. Thus for another high $y$ the whole of $B_x$ stays connected to $x$ in $H-y$. It is disjoint from $B_y$ because $x$ is outside $B_y$.

## A simultaneous covering argument

Here is the extra step. Under the structure just obtained, we prove $V\lt3D$ in $H$, contradicting (1).

For a high $x$ we can temporarily replace its ten and the two links $xap,xbq$ by the one edge $xab$. The cost on the deleted ten is four if at least one of $x,a,b$ is chosen, and five otherwise. So the replacement subtracts exactly four from the transversal number. Indeed, in the latter case we can add $x$ in the new system for one point. Conversely a transversal of the new system lifts at cost four. The same calculation works after deleting an unaffected edge. Upon deleting $xab$, compare with removing just $xap$ before the replacement. The other link can always be met internally at minimum cost. Thus criticality is preserved. Connectivity is preserved as well. The replacement need not preserve Q. We will use it only for matching and incidence counts, which require neither linearity nor the exclusions. Multiple such replacements can be made together because the tens are disjoint and no outside contact $a,b$ lies in another ten.

Take a maximal independent set $X$ of high points, meaning that no two lie together on an edge. Write $k=|X|$. Delete them and their tens, leaving $R$. We have removed exactly $11k$ points and $11k$ edges, so $D(R)=D(H)$. By maximality $R$ is subcubic. Each $x\in X$ now gives **three pairs**

```math
 P,\quad Q,\quad \{a,b\}
```

in $R$. A transversal of $R$ meeting all three avoids the extra cost of $x$ upon restoration. We call this saving $x$. Within a group of three pairs the six points are distinct.

Remove $r$ redundant edges from $R$ until we have critical pieces $C_j$, keeping the isolates as separate pieces. Put $D_j=D(C_j)$ and $U_j=V(C_j)-3D_j$. An isolate has $D_j=1$, $V_j=-10$, $U_j=-13$. For a nontrivial piece the subcubic theorem gives $V_j\le7$ since $D_j\ge2$. Use capacities $s_j=0,1,2$ as before, taking zero for an isolate.

* If $s_j=0$, then $V_j\le-10$ by the [unavailable-point estimate](FORTY-TWO.md#bookkeeping), including the isolate convention.
* If $s_j=1$, then $V_j\le5$, and if also $D_j=2$ then $V_j\le3$. This is the [small-slack description](FORTY-TWO.md#all-orders-in-the-small-slack-description). It covers incompatible pairs involving a cubic point as well, by the [contact tests](FORTY-TWO.md#tests-at-slack-through-four).
* The only positive $U_j$ is one, requiring $D_j=2,V_j=7$ and capacity two. Call such a piece positive and let $p_+$ count them.

Let $b_x$ be the number of the three pairs at $x$ meeting a positive piece. Applying strict matching in the system obtained by replacing the tens at $X$ as above gives

```math
 2p_+\le r+\sum_{x\in X} b_x. \tag{3}
```

Indeed the links are just the $r$ redundant edges and the edges from the three pairs. Each replacement edge contains the deleted centre $x$, so it is distinct from every retained edge. When the set of positive pieces is empty (3) is automatic.

### Counting contacts

Count the endpoints of the three pairs over all $x\in X$, with multiplicity. The total in $C_j$ is at most $3D_j$.

Indeed every point can supply its degree deficit from three inside $C_j$, except that each unselected high point $y$ could supply one more. If one of its two crossing links was removed as redundant, the missing incidence already accounts for this. If both remain, its ten is represented in $C_j$. The leaf contact of this ten has degree two in $H$, hence has at least one unused incidence. No point of that ten is an endpoint of the pairs being counted. These compensations are disjoint for different $y$.

We need a sharper bound for any **one** $x\in X$ and a capacity-two piece $C=C_j$ with $D_j=2$. At most three of the six endpoints at $x$ can be in $C$.

Suppose there are at least four. The piece has no leaf, since a leaf and its neighbour would be incompatible. If $C$ contains another high $y$ and meets its ten, then it contains a retained crossing link and at least one edge inside that ten. The latter follows from minimum degree two. For the points of this ten in $C$, the sum of degree deficits in $C$ is at least four. In fact, writing $v,e$ for their number and the number of retained edges internal to them, we have $v\ge e+2$, and at most two crossing links add further incidences. This accounts for at least $3(v-e)-2\ge4$ unused incidences, while only one is needed to compensate for $y$. The total endpoint bound improves from six to at most three, impossible.

Thus for each high $y$ in $C$, the piece misses its ten entirely. We have $C\subseteq A_x$ since $B_x$ was removed. Replace precisely the tens of those $y$ in $A_x$ by the corresponding single edges through $y$ as above. The replacement works in $A_x$, which is connected and critical. Both crossing links of $y$ survive the deletion of $x$ and $B_x$. The piece $C$ remains untouched. In the resulting system each point of $C$ has degree at most three **even counting back the links at $x$**, as each high point in it has lost one incidence. Thus the number of links out of $C$ within the modified $A_x$ is at most $6-4=2$. By strict matching there can be none, and $C$ is the entire modified $A_x$. No replacement could then have been made, since the new edge would be a link. But $A_x=C$ would put all of both $P,Q$ in a piece with $D=2$. Adding $x$ and the two edges on $P,Q$ would violate sparsity. This proves the sharper bound.

### Assigning pairs

Fix a minimum transversal of $R$. It restricts to minimum transversals of all the pieces. For each redundant edge reserve one point of the fixed transversal on it, counting one reservation even if a point is used again. Let $r_j$ count these reservations in $C_j$. We can assign up to $\max(0,s_j-r_j)$ pair endpoints to $C_j$, retaining the reserved points. When $r_j\ge s_j$ keep the original choice there.

While possible, take a further centre in $X$ and assign one endpoint from each of its three pairs to its piece within the remaining capacities. Keep all earlier assignments fixed. Let $g$ count the centres taken. Let $a_j$ count assigned endpoints, $l_j=r_j+a_j$ and $q_j=\max(0,s_j-l_j)$. Thus $\sum_j l_j=r+3g$. We have

```math
 \tau(H)\le\tau(R)+5k-g .
```

For each selected centre we use four points in its ten and save the centre, and for each other centre we use it along with four points in its ten. It follows by counting the deleted points and edges that

```math
 \begin{aligned}
 U(H)&\le\sum_j U_j-6r+k-42g
 \\ &\le -\sum_j \max(0,-U_j)-\frac{11}{2}r+
        \sum_{x\in X}(1+b_x/2)-42g .
 \end{aligned} \tag{4}
```

The second line uses (3). The coefficient of $r$ on the first line is six since restoring one edge decreases $V$ by nine and $3D$ by three.

### Paying for the centres we did not save

Give each endpoint in $C_j$ the value in the table. The endpoint is counted once for each occurrence. Only endpoints of centres we did not save need to receive a value.

| Remaining capacity $q_j$ | Positive piece | Other piece |
| --- | --- | --- |
| 0 | $3/2$ | $1$ |
| 1 | $5/6$ | $4/9$ |
| 2 | $0$ | $2/9$ if $D_j\ge3$, otherwise $0$ |

The sum of the values within $C_j$ is at most

```math
 \max(0,-U_j)+\frac{11}{2}l_j. \tag{5}
```

To check this, allow all $3D_j$ possible endpoints. A positive piece has capacity two, $D_j=2$, and so can pay nine when $l_j\ge2$ and five when $l_j=1$. For other pieces consider the three rows.

* For $q_j=0$ we need $3D_j$. A piece with no initial capacity has $V_j\le-10$. One with capacity one has $V_j\le5$ and $l_j\ge1$. A piece of capacity two needs $l_j\ge2$ here and has $V_j\le7$.
* For $q_j=1$ we need $4D_j/3$. With a used slot we have $3D_j-7+11/2\ge4D_j/3$. Without one the initial capacity is one. Then $3D_j-5$ suffices for $D_j\ge3$ and $V_j\le3$ handles $D_j=2$.
* For $q_j=2$ and $D_j\ge3$ the available $3D_j-7$ is at least $2D_j/3$.

For a centre $x$ we did not save, some $t$ of its three pairs touch pieces with remaining capacities summing to at most $t-1$. Otherwise Hall's theorem allows the three extra assignments. We claim the values on these $2t$ endpoints sum to at least $1+b_x/2$.

1. If $t=1$, both endpoints have remaining capacity zero. They give two units, enough if the pair misses the positive pieces, and at least $5/2$ if it meets one.
2. If $t=2$, all four endpoints have value at least $4/9$. Each pair meeting a positive piece adds at least $5/6-4/9$ to that lower bound. For zero, one or two such pairs we thus have at least $16/9,13/6,23/9$ respectively. These exceed $3/2,2,5/2$ respectively, even allowing the third pair to meet a positive piece.
3. If $t=3$ and all remaining capacities there are at most one, the sum is at least $6(4/9)\gt5/2$. Otherwise one piece has remaining capacity two and all the others have zero. If this one piece has $D_j=2$, at least three endpoints are elsewhere by the sharper contact bound, giving at least three. If it has $D_j\ge3$, all six endpoints have value at least $2/9$. Each pair meeting a positive piece must have an endpoint of value $3/2$, so the sum is strictly greater than $1+b_x/2$.

Consequently (4) and (5) give

```math
 U(H)\le -42g+\frac52g+\frac{11}{2}\,3g=-23g .
```

The estimate is strict at zero. If $g=0$, there is at least one centre since $H$ is not subcubic. The second and third cases above have strict surplus. In the first case at least one piece with $q_j=0$ occurs, and the bound (5) for it has strict surplus by the first-row calculations. Thus $U(H)\lt0$ in all cases, contradicting (1). This proves the theorem.
