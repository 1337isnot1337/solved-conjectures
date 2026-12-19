# Transversals of linear triple systems without the five-edge configuration

**12 December 2026.** We prove the inequality proposed by [Amin Ouahchi, Section 8, Beyond 8/15](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex). We build on the [sparse proof](../erdos-757-stability/THIRTY-THREE.md) and use some of its finite checks. No independent review or Lean verification.

**Theorem.** Let $H$ be a finite linear triple system with no copy of

```math
 F=\{012,034,056,135,246\}
```

on seven distinct points. Write $n$ for its number of nonisolated points, $m$ for its number of edges, $c$ for the number of components with an edge and $\tau$ for its transversal number. Then

```math
 11\tau\le 3n+2m+c .
```

The term $c$ is necessary. Ouahchi gives two nine-point examples and the thirteen-point system of translates of $`\{0,1,3\}`$ modulo thirteen at equality. We also prove that in any connected equality case with an edge, a minimum transversal can be required to contain any two specified points.

No sparsity or arithmetic hypothesis is imposed. On progression systems the sparse result already gives the slightly stronger component correction. The exact Sidon density in [Erdős 757](https://www.erdosproblems.com/757) remains open.

## Reduction to regular systems

Use the notation, definitions and numbered formulas of the [sparse proof](../erdos-757-stability/THIRTY-THREE.md), in particular

```math
 D=n-m,\qquad p=3n+2m-11\tau,\qquad
 s=8n+7m+4-33\tau=3p-D+4.
```

We prove its critical bound in this larger class.

```math
 s\ge0\quad\text{on every connected edge-critical system with an edge}. \tag{C}
```

For intermediate calculations include isolated points in $n$ unless discarded explicitly. In a deletion followed by removal of $r$ extra edges to criticality, with $i$ isolates and nontrivial pieces $C_j$, write $W=\sum_j(4-s(C_j))$. Then the slack before those extra removals is $4+7r+8i-W$. In the strict matching rule each piece where an arbitrary point can be prescribed in a minimum transversal has capacity one, increased to two when any pair can be prescribed. Every nonempty group of positive-capacity pieces must meet strictly more links than its total capacity in the ambient connected critical system. We use the unavailable-point version as well.

Suppose $H$ violates (C) with a minimum number $M$ of edges. We first specify the exact changes needed in the sparse proof.

1. **Through the nonpositive-slack induction and the stronger contact tests**, the arguments apply unchanged, dropping the case where sparsity fails. When adding a triple on three leaves it suffices to check linearity and $F$. Thus every connected critical system with an edge and at most $M$ edges at slack at most zero has no leaf and has every pair compatible. The estimates (1)–(4) apply with the same size restrictions.
2. **The first deletion.** The replacement of a two-contact component uses only a leaf, so is still valid. Consequently $H$ has minimum degree two, maximum degree at most three, and deleting any cubic point leaves a critical system. In a split there is a single triple as one component, with one contact on each spoke. In particular its three points originally had degree two. In a connected deletion $J$ with a leaf the only change is that $D(J)=D(H)+2$ is now at least two, by subcubicity.
3. **The leaf lists for $1\le s(J)\le3$.** As before these concern connected subcubic critical systems with at most $M-3$ edges. The constructions and proofs through removal of a degree-two member of $U$ still apply. In the case where all members of $U$ are leaves, omit the sparsity-failure clause. The only other change is at the last step with four unavailable degree-two points, detailed next.

In this last step $L$ has minimum degree two, each of the four members of $U$ is on two edges with no other member, and each $K=L-x$ for $x\in U$ is connected and critical with $s(K)=s(J)-1\le2$. Adding any one of the four triples of $U$ must now create $F$, by the same negative-slack proof for the augmentation. Use the [four-colour enumeration](../erdos-757-stability/check_leaf.py) with no marked triple. Its check of the 96 patterns outside the ten-point case requires a mark in every one. Thus the eight edges through $U$ use just ten points. No sparsity test is made in obtaining this implication.

These eight edges cannot be all of $L$, since $8\cdot10+7\cdot8+4-s(J)-21$ is not divisible by 33. They have six units of degree deficit from three on their support, of which four at $U$ are unused by any other edge of $L$. Thus at most two incidences with other edges are possible. In particular no extra internal edge is possible. There must be at least two other edges by minimum degree two. We can now use verbatim the separation argument for a proper tight set containing $U$ in the [sparse proof, Four unavailable points of degree two](../erdos-757-stability/THIRTY-THREE.md#four-unavailable-points-of-degree-two). That argument uses only these incidence bounds, the properties of $K$ above and the addition of a triple with a new leaf. It excludes this case. This establishes all the same leaf lists.

The final attachment tests in that proof therefore apply. In addition a single triple cannot supply six distinct contacts, and the two tens have already been tested in [the three-spoke check](../erdos-757-stability/check_leaf.py). Among 104 and 98 admissible extensions respectively none has minimum degree two and $\tau=5$ as required. This rules out a connected cubic deletion with a leaf.

If $H$ has a degree-two point, the split argument in the sparse proof gives no adjacent cubic points. For $a$ cubic and $b$ degree-two points it gives $b\ge3a$, so [Ouahchi's proved inequality](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex) yields $15s(H)\ge3b-6a-6\ge b-6\gt-15$, impossible.

Hence $H$ is cubic. Every one-point deletion is connected and critical with slack $s(H)+4\ge0$. As $D(H)=0$, necessarily

```math
 s(H)=-2,\quad p(H)=-2,\quad n=m=M\equiv4\pmod{11},\quad M\ge15.
```

Here linearity excludes order four.

## Small separations in the cubic system

Split the edges of $H$ into two nonempty systems $A,B$ on their supports. Let $q$ be the number of shared points and $\delta=\tau(A)+\tau(B)-\tau(H)\ge0$. We prove that $q\ge3$, with equality only when one side is a single edge. As we rule out successively larger cuts, we can take both sides connected. Otherwise one component would give a smaller cut, since different components on one side have disjoint supports. We have

```math
 s(A)+s(B)=8q+2-33\delta .
```

Recall the separation calculation of the sparse proof. A noncritical side after $r\ge1$ redundant edge removals has slack at least $7+4r-4q$ since pieces on the shared points contribute at most $4q$ to $W$ and other pieces at most $3(r-1)$. An unavailable shared point costs its side at least $19+4E-4q$ where $E$ counts its incident edges on that side and any further redundant edges after deleting it. Indeed the other shared points account for at most $4(q-1)$ and the other pieces at most $3(E-1)$. When all shared points are unavailable on one side the stronger estimate is $12+4E$ there, by the unavailable-point rule.

For $q\le3$ this already forces $\delta=0$ since each side has slack at least $-1$. Every shared point must be unavailable on some side. This excludes $q=1$. For $q=2$ the two costs of at least fifteen force both points to be unavailable on the same side. That side has slack at least nineteen by the [two-leaf argument](../erdos-757-stability/THIRTY-THREE.md#four-unavailable-points-of-degree-two) (cost at least twenty if either degree is two, and otherwise join the two leaves to a fresh leaf). This exceeds eighteen.

Now take $q=3$ and suppose neither side is a single edge. The sum of deficits from degree three on each side is a multiple of three. The three shared points therefore all have degree one on one side $A$, two on $B$. Write $U$ for these points. Then $D(A)=2$, $D(B)=1$, so $s(A)\equiv2$ and $s(B)\equiv0$ modulo three. The slacks sum to 26. An unavailable point of $U$ costs at least eleven on $A$ or fifteen on $B$.

These costs cannot occur on both sides. Equality at eleven on $A$ would require $E=1$ on deleting such a leaf, and two pieces of slack zero each containing another shared point. Indeed the weight sum is at least eight, pieces away from the other shared points cannot have positive weight, and equality forces no isolates or negative weight. An extra piece of weight zero would have only one link, impossible. Each of the two pieces meets the deleted edge by connectivity, so each has at most two boundary points in $H$. We have excluded this.

### If all three are unavailable on $B$

Then $s(B)\ge20$, hence at least 21. We have $s(A)\ge5$. To see this, a critical $A$ of slack at most two with three leaves would have to be a single triple, by the leaf lists. The other side contains at least three edges by linearity and minimum degree two. For a noncritical $A$ of slack at most two we need $r=1$ and $W\ge9+8i$. At most three pieces contain shared points and each such piece has a leaf, so contributes at most three. This requires three such pieces, each needing at least three boundary points in $H$. The three shared points and the three incidences of the redundant edge cannot supply nine.

It follows that $s(B)=21$. Delete any $x\in U$ in $B$. Since it was unavailable, $W=5+7r+8i\le3(2+r)$. Thus $r=i=0$. With only two capacity units we get two pieces of slacks one and two. Their six required boundary points must use the four contacts on the two deleted edges and the two remaining shared points, all distinct. Neither contact pair can be private to a piece. Otherwise move its deleted edge into that piece, replacing two boundary points by at most $x$, again giving a cut of size at most two.

Both pairs therefore cross, and each piece contains one remaining shared point. This point must be incompatible with both its contacts, since we could hit the other deleted edge from the other piece. The two contacts in each piece must also be incompatible, since otherwise we could prescribe the shared point on the opposite side. By the contact tests of the sparse proof both pieces would be single triples, impossible.

### If all three are unavailable on $A$

We have $s(B)\ge0$. The three leaves in $U$ are on different edges since otherwise moving their common edge to $B$ leaves at most two shared points. Add a triple $f$ on $U$ to $A$. This increases $\tau(A)$ by one, so $s(A+f)=s(A)-26=-s(B)$. If no $F$ is created then $A+f$ is critical. Indeed $f$ survives removal of redundant edges. Apart from its piece the others have only $r$ possible links in $H$, giving slack at least $4+7r-4-3(r-1)>0$ if $r\ge1$. Thus $s(A+f)=s(B)=0$. Also $B$ is critical, as $r=1$ in the noncritical bound would require weight at least eleven and three pieces on the shared points, again with too few boundary points in $H$. Choose minimum transversals of $A+f$ and $B$ through the same two shared points by the zero-slack result. This beats additivity in $H$.

If the addition creates $F$, the three edges at the leaves share a cubic centre $h$ and their other ends $b_1,b_2,b_3$ form an edge $g$. Remove $h$ and the leaves in $A$ to get $C$. This is connected, since $g$ joins the three remaining ends. It has $D=1$ and meets the rest of $H$ in exactly the three $b_j$, of degree two in $C$. Thus $s(C)\ge0$ by the same separation bound and congruence. Since adding $h$ restores a cover, $s(C)\le s(A)-20\le6$, and the drop in $\tau$ must be one (a smaller drop costs 33). No two points of $g$ are compatible in $C$, since we could prescribe them and add the remaining leaf for a minimum transversal of $A$.

In fact $C$ is critical. Removing $r\ge1$ redundant edges gives

```math
 7r-2+8i\le W\le3(r+2)
```

by the three links through $h$. Thus $r\le2$, $i=0$. If $g$ survives, the upper bound is at most $4+3(r-1)$, too small. If $g$ is removed and $r=1$, its three points must lie in one piece, since we could otherwise prescribe two in different pieces while covering $g$. This leaves just one piece by connectivity, again too little weight. At $r=2$ equality requires four pieces of slack one. One misses $g$ and can have only one link, impossible.

By the edge test through slack four in the sparse proof and the congruence, $s(C)=6$. Delete $b_1,b_2$ in $C$. The three removed edges have five contacts including $b_3$. The transversal number drops by one and $W=2+7r+8i\le3(2+r)$, so $i=0$ and $r\le1$. Equality at $r=1$ requires three pieces of slack one. Their boundary in $H$ can use only the five contacts and the three extra incidences, fewer than nine. With $r=0$ there are at most two pieces, all points available by the weight bound. With two pieces prescribe $b_3$ and a contact in the other piece on one of the two other removed edges. Add the deleted point on the remaining edge, contradicting incompatibility on $g$. With one piece it has $s=2$, $D=2$ and a leaf $b_3$, hence is a single triple by the leaf lists. This would put four triples on five points in $C$, impossible by linearity.

This finishes the separation proof. A useful consequence is that **any nonempty family of at most $M-2$ edges of $H$ is sparse**, that is, on its support $D\ge2$. Indeed the sum of deficits is $3D$. If $D\le1$ the cut has size at most three, requiring a single-edge side. That side has to be the chosen family, of deficit $D=2$ itself.

## Deleting a claw

Call three pairwise nonadjacent neighbours $I$ of a point $v$ a claw. We prove that **no two of the three have another common neighbour**.

Delete $I$. It removes nine edges and isolates $v$. Before discarding isolates the remaining value of $p$ is at most $-2+33-9-18=4$. By the separation proof and sparse I11 every remaining edge family has $p\ge0$, including after further deletions. Thus there is just one isolate, the transversal number dropped by three, and after discarding $v$ the system $R$ has

```math
 D(R)=5,\qquad p(R)=1,\qquad s(R)=2.
```

Every component is critical and every point available. Otherwise remove a redundant edge or an unavailable point and get negative $p$. There are at most two components by sparsity. Our claim is equivalent to $R$ having no leaf.

Each $u\in I$ has a **group** of five distinct contacts in $R$. These consist of the singleton on the edge through $v$ and two pairs from the remaining edges, each pair nonadjacent in $R$. No minimum transversal of $R$ can contain the singleton and meet both pairs, since adding the other two points of $I$ would cover $H$. Call this the group condition. Singleton contacts from different groups are distinct. Each degree-two point occurs once altogether and each leaf twice.

If $R$ is connected with a leaf, the lists of the sparse proof force $X$ or $Y$. The [checker](check_general.py) enumerates all groups satisfying the group condition. For each of the 32 systems there are four groups on just two different five-point supports, with only one leaf in the system. The same support cannot be used twice. This excludes the connected case with a leaf.

### Two components

Write $A$ for the component of value zero and $B$ for the one of value one. Their $D$ values are two and three in some order. Say a group is mixed if it uses both components. There must be a mixed group, since otherwise we get a cut at $v$.

We collect the contact facts we will need. All uses of the two-edge test have enough room since $R$ has just $M-9$ edges.

* If $D(A)=2$, then $s(A)=2$. Apart from a single triple, every pair is compatible. Indeed a leaf forces the single triple, and deleting two incompatible nonleaves would leave $p\le 5-6<0$. In this case of all pairs compatible a mixed group has only one link meeting $A$. Otherwise assign one link to $B$ and the other two to $A$, violating the group condition. This assignment is possible by choosing the link to $B$ outside the two meeting $A$ if just two meet $A$. We get a cut of size at most three. Put all groups wholly in $A$ on its side, and groups wholly in $B$ on its side. For each mixed group place all its links on the $B$ side except a link with a pair private to $A$, which goes on the $A$ side. This costs at most one shared point per mixed group (possibly its centre). The point $v$ costs one only if some whole group is on the $A$ side. Neither component is a single triple in this case, contradicting the separation proof.
* At $D(A)=3$ we have $s(A)=1$. Incompatibility requires a leaf, hence a ten. In a ten the only incompatible pairs of contacts are the unique leaf with either neighbour.
* For $B$ we have $s(B)=5$ or four. Neither two leaves on one edge nor two leaves adjacent to the same point are possible by (3) of the sparse proof, applied at the neighbour. In the former assertion the single triple is excluded by $p(B)=1$. An incompatible pair on at least three incident edges must remove exactly three, since the remaining $p$ is at most six minus twice the number of edges removed. Thus two incompatible nonleaf contacts are adjacent. With three edges removed we get $p=0$, no isolates and only critical components. The new $D$ is $D(B)+1$.
* The two-edge test works on $B$ except possibly at $D(B)=3$, $n(B)=8$. Indeed a failure would give a critical augmentation with a leaf, of the same $D$ and slack $s(B)-3$. At $D=2$ this would require a single triple, and at $D=3$ a ten. We treat the eight-point case separately below.
* When deleting the incompatible pair in $B$ on three incident edges, or deleting a cubic point next to a leaf and discarding that one isolate, we get the same parameters $p=0$, $D=D(B)+1$. For the latter deletion this follows from $1+8-6-3=0$. If the result splits it has two components, both of $D=2$. Neither has all pairs compatible, by the strict matching rule in $B$ with three links. Thus both are single triples, forcing $n(B)=8$. Otherwise for $D(B)=3$ we get a connected component of slack zero, hence no leaf. For $D(B)=2$ the result is connected, and if it has a leaf it is a ten.

Except in the eight-point case, **a contact in $B$ incompatible with two other contacts must be a leaf**. Indeed the two others are adjacent by the two-edge test. If the first is a nonleaf, choose a nonleaf among the others too. Deleting those two removes three edges and cannot isolate the last contact. It must therefore be a nonleaf. All three are now pairwise adjacent of degree two, so must lie on one edge to avoid an isolate. After deleting the first two the third is a leaf. This forces a ten. Prescribe the third point and meet the other edge of the second by the two-edge test on the ten. Add the first point to get a minimum transversal containing a forbidden pair.

In a mixed group, both pairs cross. If one is private we can always meet all three links. Indeed a private pair can be hit together with any prescribed contact on that side by the two-edge test. Thus we can hit that pair and either other link touching its side, leaving the final link for the opposite side. If both other links are wholly opposite we use the test there instead. Consequently in the component of the singleton it is incompatible with both crossing contacts, and on the opposite side the two contacts are incompatible. Otherwise the group condition fails.

### The ten and the component of deficit two

Suppose $D(A)=3$. The mixed group forces $A$ to be a ten. It supplies nine incidences. A group uses zero, two, three or five of them. With three it needs the unique leaf as singleton, so at most one group can use three. Thus the counts are five, two and two. This requires two different singleton leaves in $B$.

There are only six units of deficit from degree three in $B$. If neither of two leaves had a cubic neighbour they would need four distinct degree-two neighbours, exceeding six units together with the leaves. Hence delete a cubic neighbour and the resulting isolate. This leaves a ten since a leaf is still present. Restore the new cubic point by a triple with a new leaf and one contact, and two other triples using disjoint nonadjacent pairs. All five contacts must be distinct noncubic points of the ten. Among 225 such extensions with at least two leaves, the [checker](check_general.py) finds none with $\tau=5$, the required value on twelve points. This rules out $D(A)=3$.

### The single triple

We have $A$ a single triple and $D(B)=3$. If $B$ has eight points it has five edges and $\tau=3$. Here the [checker](check_general.py) enumerates the five edges in lexicographic order, labelling points without gaps in order of first appearance. This includes a representative of every possibility, since a lexicographically minimum sorted edge list over all labellings has that property. Generating subcubic linear systems without $F$ of the required order and transversal number gives 86 labelled lists. Up to isomorphism there are two, grouping by the least sorted list of point incidence masks over all orders of the five edges. Add the single triple and enumerate the three groups by the group condition, increasing singleton labels and required multiplicities of contacts. Enforcing linearity and exclusion of $F$ leaves 1,116 extensions before any isomorphism reduction on the groups. Each has a cover of size six, whereas $H$ would need seven.

Now $n(B)>8$ since $p=1$ and $D=3$ imply $n(B)\equiv8$ modulo eleven. At most two points of $B$ are leaves. Otherwise each leaf would need two different degree-two neighbours, since a cubic neighbour deletion would leave another leaf in a zero-slack component. There are only nine units of degree deficit. The single triple supplies six incidences, with each group using zero, two or three. Counts two, two and two would need three distinct singleton leaves in $B$, impossible.

Thus two groups centred at $i,j$ use three contacts each in $A$, the group at $k$ none. Name the points of $A$ by $u,w,t$, with singleton contacts $u,w$ respectively. Write the four other triples through $i,j$ as

```math
 ita,\quad iwb,\quad jtc,\quad jud .
```

We know $a,b$ and $c,d$ are incompatible pairs in $B$. So too are $a,c$ and $b,d$. In fact if a minimum transversal contained the former pair we could add $k,u,w$, and for the latter $k,v,t$. All four cross pairs between $`\{a,d\}`$ and $`\{b,c\}`$ are therefore incompatible, in particular distinct across the sets.

If all four points are distinct then $a,d$ are adjacent and $b,c$ are adjacent by the two-edge test. Each pair contains a nonleaf. Delete one nonleaf from each. This is the incompatible three-edge deletion, leaving no isolates or leaves. But the partners each lose an edge and have degree at most two before deletion, a contradiction.

If both coincidences occur, the seven edges consisting of $A$ and the two groups use at most eight points, violating sparsity. Suppose then just $a=d$, up to symmetry. It is a leaf of $B$ by the repeated incidence. The contacts $b,c$ are adjacent and we may take $b$ a nonleaf. If $a,b$ were nonadjacent, deleting them would again leave no isolates or leaves, impossible at $c$. Thus $a,b$ are adjacent, and $c$ cannot be a leaf since $b$ cannot have two leaf neighbours. Similarly $a,c$ are adjacent. Since $a$ is a leaf, $abc$ is an edge. This gives eight edges on nine points, again impossible. This proves the claim about claws.

## No Berge triangles

At a point 0 write its edges as $012,034,056$. A cross pair consists of two adjacent neighbours of 0 in different pairs of $12,34,56$. Its existence means that 0 lies on a Berge triangle (three distinct edges for the three successive adjacencies). At any claw centred at 0, none of the chosen neighbours can belong to a cross pair. Indeed its other endpoint would have to be the mate of a chosen point and thus a second common neighbour. If there were a cross pair not using any chosen point, replace the chosen neighbour in one pair by its mate on this cross pair. This is still a claw, again impossible. Thus a point on a Berge triangle has no claw.

In fact the four cross pairs $13,14,23,24$ are impossible at any centre. Write their edges $13a,14b,23c,24d$ and let $`X=\{a,b,c,d\}`$ and $`Y=\{5,6\}`$. Delete 0 through 4 with their seven incident edges. These edges are covered by $0,1,2$. Thus the remaining system has $0\le p\le -2+33-15-14=2$ by sparsity, and the drop in $\tau$ is three. Every point left is available, as deleting an unavailable point would give negative $p$. No minimum transversal can contain a member of $X$ together with one of $Y$, even coincident. We could add just the other member of $12$ and the other member of $34$ relative to the hit cross edge. Hence $X,Y$ are disjoint.

The four points 1 through 4 have no claws, being on triangles. Thus $a$ is adjacent to both $b,c$, as otherwise there is a claw with 0 at 1 or 3. Similarly $d$ is adjacent to both. Linearity permits only $a=d$ or $b=c$ as coincidences. Both together give six edges on seven points. With just $a=d$ the remaining edge at $a$ must be $abc$, giving seven on eight. The other case is symmetric. Thus the four are distinct. Now all members of $X,Y$ have degree two in the remainder. Every cross pair between these two sets must be adjacent there, since deleting two incompatible nonadjacent points of degree two would leave $p\le2+11-6-8<0$. The four edges at $5,6$ must then use only these six contacts, giving eleven edges on eleven points in $H$. This too is impossible.

At a point 0 on a triangle, if some neighbour has no cross pair, all four cross pairs between the other two pairs must be present to prevent a claw. This has just been excluded. Thus every neighbour too is on a triangle. By connectivity, if any triangle exists the system is claw-free everywhere.

We invoke the earlier local argument in [A triple inside the neighborhood](https://github.com/1337isnot1337/solved-conjectures/blob/db4b910ec6511f223c3bb4d96395384c5a444f1b/research/erdos-757-stability/UNIFORM.md#a-triple-inside-the-neighborhood) and [Seven cross graphs](https://github.com/1337isnot1337/solved-conjectures/blob/db4b910ec6511f223c3bb4d96395384c5a444f1b/research/erdos-757-stability/UNIFORM.md#seven-cross-graphs), through row VI. Here are the hypotheses and the exact substitution for its cover estimates. The argument uses cubicity, linearity, exclusion of $F$, absence of claws, sparsity on the displayed small families (at most ten edges), and three local cover rules. If the edges incident to $t$ points are covered by $l$ of them and there are $e$ such edges, deleting those $t$ points gives

```math
 0\le p_{\rm rem}\le-2+11l-3t-2e .
```

This rules out $(l,t,e)=(3,6,e)$ for $e\ge7$, $(4,8,10)$ and $(5,10,e)$ for $e\ge12$. Six cubic points cannot have only six incident edges by sparsity. Thus the three-point and four-point rules hold, and the five-point rule ends in a contradiction even for twelve edges, without the last component calculation there.

Specifically the first cited argument excludes a triple internal to the neighbourhood, using the reciprocal-arrow test and the five rows for one internal triple. The second classifies the resulting cross graphs of maximum degree two. The matching case gives a claw or nine edges on at most ten points. In the table, row I is exactly the four cross pairs already excluded. The arguments for rows II through VI use only the local assumptions above. This exhausts the claw-free case. Hence $H$ has no Berge triangle.

## A deletion in the triangle-free case

We use the following statement repeatedly. Let $K$ be a connected critical subcubic system without a Berge triangle, of minimum degree two, with $s(K)\le2$ and at most $M-3$ edges. Suppose a degree-two point $x$ has a cubic neighbour $y$ on one edge and a cubic neighbour $z$ on the other. Then deleting $x,y,z$ leaves another system satisfying **all** these hypotheses.

First $K$ has no edge partition into two nonempty sides meeting in at most two points. Use the same separation calculation as before, now with slack sum at most $8q+6-33\delta$. Again $\delta=0$, $q=1$ is impossible and $q=2$ forces one side of slack at least nineteen. The two shared points are incompatible in the other side, by the same calculation (deleting both on the expensive side must lower the transversal number). The other side has slack at most three.

In fact in a critical triangle-free piece of slack through three with the size restriction above, either every pair is compatible or the piece is a single triple. Every other entry in the leaf lists contains a ten, hence a Berge triangle. For two incompatible nonleaves, (3) of the sparse proof forces an adjacent degree-two pair. Its deletion leaves weight at least five and at most six, with at most two capacity units, so two pieces of positive slack with an incompatible pair in each. At least one has slack one and thus has a leaf by (3), forcing a ten. This proves the assertion. A single triple cannot be the side of smaller slack since $K$ has minimum degree two. If this side is noncritical then $r=1$ and equality at slack three is necessary. The two pieces containing shared points must each have slack zero to furnish weight eight. No isolates or other pieces are possible by the weight bound and the one-link restriction on an additional piece of weight zero. Prescribe both shared points and hit the removed edge too using pair compatibility. This also contradicts incompatibility.

Delete $x,y,z$. There are six removed edges since $y,z$ are nonadjacent. Their contacts with the remainder have sizes $1,2,2$ at $y$ and $1,2,2$ at $z$. The transversal number drops by at most two since we can restore $y,z$. Thus the remaining slack is at most $s(K)+66-24-42\le2$. Remove $r$ further redundant edges and keep track of $i$ isolates as before. We have

```math
 2+7r+8i\le W\le3(5+r).
```

A smaller drop in $\tau$ would raise the left side by 33, so the drop is two. All points on the critical pieces are available since one unavailable point would cost weight at most $-15$, whereas the positive weights alone already have the indicated upper bound. If there are $k$ pieces then

```math
 3k\le10+3r-2i .
```

Indeed each piece needs three distinct boundary points in $K$, and each isolate takes at least two incidences. Since $W\le4k$, this excludes $i\ge1$.

A piece of positive weight other than a single triple has capacity two by the triangle-free assertion. A single triple has weight two, capacity one, and takes at most one contact from the group of links at $y$, similarly at $z$. Two incidences in one link would violate linearity and in two links would give a Berge triangle. Thus $W\le2(5+r)$, proving $r\le1$.

At $r=1$ we have $k=3$ or four. The following small matching check is in the [verifier](check_general.py). Give each piece the weight bound and capacity $(4,2)$ for a positive nonsingle piece, $(2,1)$ for a single triple or $(0,1)$ otherwise. The total weight bound is at least nine and the capacity total at most six. For each link list the multiset of pieces it touches, with one entry per incidence. Try both groups of lengths $1,2,2$ and the extra link of length three. Disallow a single triple occurring twice in one group or twice in the extra link. Each group together with the extra link must fail to assign its four links within capacities. Otherwise prescribe the assigned contacts and add just the centre of the other group, contradicting a drop of two. The numbers of pairs of failing groups, unordered and with the two pairs in a group unordered, are as follows.

| Weight bounds | Failing pairs including choice of extra link | Each piece has three incidences or more |
| --- | --- | --- |
| 2,4,4 | 101 | 0 |
| 4,4,4 | 207 | 3 |
| 0,2,4,4 | 5,462 | 0 |
| 2,2,2,4 | 77 | 0 |
| 2,2,4,4 | 214 | 0 |

In the three cases left, some capacity-two piece meets fewer than three distinct links, violating the strict matching rule. Hence $r=0$.

Now no single triple can occur as it needs three boundary points but only two groups exist. There is a positive-weight piece $P$, of capacity two. Each group is either wholly in $P$ or has at most one link meeting it. Otherwise we can assign the group to $P$ and another piece and pay only for the opposite centre. Since $P$ meets at least three links, one group is wholly in it. If the opposite group is not, this gives a cut of size at most two. Put the whole first group on the side of $P$. This costs $x$, and a possible exceptional link of the second group costs at most one more point. If it has a private pair in $P$ put it with $P$, and otherwise leave it opposite. Thus only one piece remains. It is critical and has no leaf by the lists. This proves the deletion statement.

### Following a shortest cycle

Choose a shortest Berge cycle of length $g\ge4$ in $H$, which exists by regularity of the incidence graph. Write its successive edges as $e_i=v_i c_i v_{i+1}$, indices modulo $g$, and the remaining edge at $v_i$ as $f_i=v_i a_i b_i$. Delete $v_0$. This gives a connected critical system of slack two and minimum degree two. Starting at $i=1$ and advancing by two, apply the deletion statement to $v_i$ with cubic neighbours $v_{i+1}$ and a choice $`w_i\in\{a_i,b_i\}`$. Do this for odd $i\le g-3$. If $g$ is even, $v_{g-1}$ has now lost both cycle edges, impossible. If $g$ is odd, $v_{g-2}$ and $v_{g-1}$ have each lost one cycle edge. Apply the statement to $v_{g-2}$ using $c_{g-2}$ and $w_{g-2}$. This makes $v_{g-1}$ lose its other cycle edge, again impossible.

Here are details ensuring the indicated cubic neighbours are available.

* In the incidence graph the chosen cycle has length $2g$. An exterior path between two cycle nodes, otherwise disjoint from the cycle, must have length at least $2g$ minus their shorter cycle distance, hence at least $g$. In particular cycle points have no chords, the $c_i$ are distinct, and the $f_i$ contain no other cycle points or $c_j$. For the last assertion a path $v_i,f_i,c_j,e_j$ has length three. Linearity handles paths back to the same node.
* For $g\ge5$ even a path of length four is too short. Thus no outside choice at one $v_i$ can have been hit by deleting a different cycle point, and no earlier outside choice can hit a later cycle point. In particular the outside pairs are disjoint. Also a deletion of a cycle point off $e_{g-2}$ cannot hit $c_{g-2}$. At $g=4$ only the first step is needed and $v_0$ cannot be adjacent to either choice at $v_1$ by triangle exclusion.
* Two outside choices at different steps cannot be adjacent for $g\ge7$, since this gives an exterior path of length six. An earlier choice cannot hit $c_{g-2}$ either, since this path to $e_{g-2}$ has length five. At $g=6$ the two relevant indices are 1 and 3, of cycle distance four in the incidence graph, so length six is again too short. At $g=5$ choose $w_1$ not adjacent to $c_3$, then $w_3$ not adjacent to $w_1$. For either choice both alternatives cannot be adjacent to the specified point, by triangle exclusion and linearity.

Thus at each step the current $v_i$ has lost exactly its incoming cycle edge and the two selected neighbours have lost none. The contradiction proves (C).

## From the critical bound to the general inequality

We finish assuming (C). This step uses no sparsity or degree hypothesis. It also proves that in a connected equality case every point has degree at least two and every pair of points is compatible.

Among connected systems with an edge take a smallest, by edge count, exception to these assertions or to $p\ge-1$. Write $J$ for this system. In a smaller connected system of value $-1$ (a **tight component**) two arbitrary points can therefore be prescribed. In a smaller connected system of value zero any point can be prescribed. Indeed deleting an unavailable point of degree $d$ preserves the transversal number and gives at most $2d$ components, hence before deletion the value is at least $3+2d-2d=3$.

The system $J$ must be critical. Otherwise removing a redundant edge gives total value at most $-3$, forcing three tight components and $p(J)=-1$. There is no leaf, and for any prescribed pair one spare component can hit the removed edge. This is impossible.

In $J$, or in any smaller connected critical system, delete one point or two incompatible points, incident in all with $d$ edges. The transversal number falls by at most one. After removing $r$ more edges to criticality let $i$ denote the number of isolates and $t$ the number of tight components. The strict matching rule gives $2t\le d+r-1$. Thus if $b$ denotes the initial value of $p$, we have

```math
 2r+3i-t\le
 \begin{cases}
  b+8-2d & \text{for one point},
  \\ b+5-2d & \text{for two incompatible points}.
 \end{cases}
```

With $b\le-1$ this excludes $d\ge5$ in the first line and $d\ge3$ in the second. At degree four it forces $b=-1$, $i=r=0$ and exactly one tight component. In particular if $b\le-2$ then $J$ is subcubic, so $D(J)\ge0$ and $s(J)\le-2$, contrary to (C).

Hence $p(J)=-1$, and $J$ has a leaf $z$ since otherwise every pair is compatible. By (C) and its leaf exclusion, $s(J)=1-D(J)\ge1$, so $D(J)\le0$. The sum of the degrees minus three over all points is nonnegative. There must be at least two points of degree four.

Choose **any** degree-four point $h$. Deleting it gives a tight component $A$ and at most one further component $B$, of value zero. This follows from the matching rule with two slots on $A$ and one on each other component. All remaining edges are critical. There are no isolates so $h$ is not adjacent to $z$, and $z$ is in $B$ since $A$ has no leaf. Of the four edges through $h$, at least three meet $A$ and at least two meet $B$. The minimum transversals of the two sides must fail to hit all four together, since deletion dropped the transversal number by one.

No edge through $h$ can have both other points in $B$. Otherwise this nonadjacent pair and a contact of any crossing edge in $B$ could be hit together, leaving two edges for $A$. Indeed a failure would give the two-edge augmentation of $B$ with $p=-1$ and a leaf, a smaller exception. Thus all edges through $h$ meeting $B$ cross to $A$, and their distinct contacts in $B$ are pairwise incompatible. Otherwise cover two from $B$ and the remaining two from $A$.

With just two such contacts, replace $B$ by a single triple on those contacts and a fresh leaf. This is linear and avoids $F$ since the replacement edge has a leaf. It is connected with $p=-1$ as before. Indeed both old and new pieces have value zero, either contact can be prescribed, and neither piece can meet both in a minimum transversal. Adding $h$ to minima of the two pieces always suffices. The new system has a leaf, so minimality forces $B$ itself to be a single triple.

With three or more contacts, take three of them. Any two are adjacent by the same augmentation argument as above applied to the third. Two leaves on one edge would force a single triple, by the first line of the estimate with $b=0$, $i\ge2$. Otherwise two of the three are nonleaves. By the second line they have degree two and deleting them leaves $d=3$, $r=i=0$, just one tight component, using both available slots. If the third point lies on their common edge, it must also be a nonleaf, so it too has degree two and becomes a leaf in the tight component. If it does not lie on that edge, it again has degree two by the same pair estimate, and becomes isolated. Both are impossible.

So in all cases $B$ consists of the leaf edge of $z$ alone. Each of its other two points must be adjacent to $h$ and have degree two in $J$. Indeed at least two contacts of $B$ are required and none is $z$. But the other edge of each of those two points would have to contain **every** degree-four point. There are at least two, contrary to linearity. This proves the connected assertion. Summing it over the components with edges proves the proposed inequality.

## Reproduction

Run the three checkers in the [sparse proof](../erdos-757-stability/THIRTY-THREE.md#sidon-subsets), then [the additional checker](check_general.py), with Python 3.12 or later and assertions enabled. They use only the standard library. The additional checks enumerate the groups of contacts after deleting a claw, the two-leaf extensions of tens and the link assignments in the triangle-free deletion. They also check the three cited equality examples. These are finite steps of the argument. The size of $H$ is unrestricted.
