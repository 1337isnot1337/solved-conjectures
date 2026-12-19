# A thirteen-twenty-fourths bound for Sidon subsets

**Partial theorem for [Erdős 757](https://www.erdosproblems.com/757).** Every finite set of $N$ real numbers with at least five distinct positive distances on every four points has a Sidon subset of size at least $13N/24$. This raises the [reported lower bound of 7/13](https://github.com/teorth/optimizationproblems/pull/706) by $1/312$. The [upper bound](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) remains $5/9$. The proof uses finite checks given below. It has no independent review or Lean verification.

## The hypergraph theorem

We work with linear triple systems. Distinct edges have at most one point in common. Call such a system **sparse** if every nonempty set of $r$ edges uses at least $r+2$ points. Forbid the configuration

```math
F=\{012,034,056,135,246\}
```

on seven distinct points, with each string denoting an edge. Count nonisolated points, edges and nontrivial connected components by $n,m,c$. Write $\tau$ for the minimum size of a transversal, a set meeting all the edges. Our claim on this class is

```math
24\tau\le 6n+5m+c. \tag{1}
```

To apply (1), take the three-term progressions as edges. A collision of pair sums on four distinct points gives two pairs of equal distances by reflection. Thus avoiding the progressions suffices for the Sidon condition, which allows repeated summands in its test. No point can be the middle of two different progressions. Neither extreme point of the union of a nonempty family of progressions can be a middle in that family. This gives sparsity. Linearity and exclusion of $F$ are [Ma and Tang, v2, Lemmas 2.5 and 5.2](https://arxiv.org/pdf/2602.23282v2). Since $m\le n-2c$ and $n\le N$, the maximum Sidon size satisfies

```math
N-\tau\ge N-\frac{11n-9c}{24}\ge \frac{13N+9c}{24}.
```

The proof builds on [Ouahchi’s Theorem 1 and its proof](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex), especially his edge additions and replacements. The slack in (1) is the sum of the slack in the inequality reported by [Iqbal](https://github.com/teorth/optimizationproblems/pull/706) and the slack in [Turcotte’s sparse I11 conjecture](https://github.com/hturcotte1/Erdos-757/blob/19e4584ad10efc9dcff1c781035a97eaeb098fc4/results/FINAL_REPORT.md). Neither of those two inequalities is used as an assumption. The key is a classification with a leaf at slack zero and one, followed by a different argument at slack two.

## Deletion and addition rules

Suppose $H$ is a counterexample with the fewest edges, say $M$. It is connected by additivity. Discard isolates throughout. Put

```math
s=6n+5m+c-24\tau,\qquad D=n-m.
```

Thus $s(H)\le-1$ and every smaller system in the class has nonnegative slack. Smaller always refers to edge count.

Deleting a point removes the edges through it. If a deletion in a connected $J$ removes $b$ specified points and $j$ edges, creates $i$ other isolates, leaves $k$ nontrivial components and lowers $\tau$ by at most $r$, the sum of the remaining slacks satisfies

```math
S\le s(J)+24r-6b-5j+k-1-6i. \tag{2}
```

We can take $r=b$. A point is **available** if some minimum transversal uses it. Two points are **compatible** if some minimum transversal uses both. They are adjacent when on a common edge. A leaf has degree one and a cubic point degree three.

* In a smaller connected system an unavailable point of degree $d$ costs at least $7+3d$ in slack. Indeed its deletion does not lower $\tau$, and $k+i\le2d$. Call a component heavy if its slack is at least ten.
* In $J=H$ or any smaller connected system with $s(J)\le2$, every edge is critical. Deleting an edge without lowering $\tau$ would leave total slack at most $2-5+2\lt0$, since at most three components remain. After a point deletion in such a $J$, every remaining component that is not heavy meets at least two different removed edges. Otherwise the component would already be separate after deleting just the one edge it meets. Choosing a minimum transversal there through a contact would make this edge redundant.
* Suppose in a connected piece $B$ with at most $M-3$ edges, a point $y$ is incompatible with both $p$ and $q$, where the three points are distinct and $p,q$ are nonadjacent. Add $pqw,wyz$ with $w,z$ fresh. This preserves linearity, and peeling off the new edges at leaves proves sparsity and exclusion of $F$. The transversal number rises by one, so $s(B)\ge2$. We call this the two-edge test.

Let $h$ count the heavy components after deleting a point of degree $d$ from a critical $J$ as above. Counting contacts and using (2) gives

```math
2k-h+i\le2d,\qquad
10h\le S\le s(J)+17-5d+k-6i,\qquad
19h+13i\le2s(J)+34-8d. \tag{3}
```

In $H$ this rules out degree above four. Degree four would force $h=i=0$ and $k=4$. For a cubic point in $H$ we have $h=i=0$ and $k\le3$. In either case $k=d$ is impossible. Each component then has exactly two contacts on different removed edges. The incidence graph between components and removed edges is a union of cycles. A perfect matching chooses one contact per component to hit all removed edges. Availability gives transversals covering $H$ without paying for the deleted point, contradicting (2) with $r=0$. Thus $H$ is subcubic. Deleting a cubic point leaves one or two components with total slack at most $k+1$.

In any such critical subcubic $J$ no point of degree two or three has two leaf neighbors by (3). In particular two leaves cannot share an edge unless $J$ is a single edge. A cubic point cannot have even one leaf neighbor if $s(J)\le1$.

If two points in $J$ are incompatible, deleting them lowers $\tau$ by at most one. Otherwise a minimum transversal could be chosen through both. For $j$ removed edges we have

```math
2k-h+i\le 2j,\qquad
10h\le S\le s(J)+11-5j+k-6i,\qquad
19h+13i\le2s(J)+22-8j. \tag{4}
```

For $j\ge3$ only $j=3$ is possible, with $h=i=0$ and $k\ge4-s(J)$. Equality $k=3$ in the contact bound is excluded by the same perfect matching argument. Thus only $s(J)=2$, $k=2$ can occur, with both components of slack zero. In particular **at slack at most one, two nonleaves are compatible, as are any nonadjacent leaf and nonleaf**.

## Two points incompatible with a third

Here is a useful consequence at slack at most one. Let $p,q$ be distinct noncubic contacts of a connected piece with at most $M-3$ edges. If a third point $y$ is incompatible with both, the two-edge test forces $p,q$ adjacent. In a nonsingle piece at least one of them, say $p$, is a nonleaf. By (4), $y$ is a leaf adjacent to $p$. Then $q$ cannot be a leaf, so $y$ is adjacent to both. This makes $y$ the third point of their edge. In particular there is at most one such $y$ and **the contacts are compatible unless the piece is a single edge**. Also, any incompatible pair in a nonsingle piece of slack at most one has a leaf among its members.

We will extend these facts as needed at slack two after proving the small-slack classification.

## A sparsity repair used below

Suppose one edge is added to a connected subcubic system in the class, preserving linearity and maximum degree. Suppose the result $P$ avoids $F$, has fewer than $M$ edges, but violates sparsity. A minimal violating point set spans exactly its size minus one edges, contains the added triple and has minimum induced degree two. These facts follow by removing the new edge or deleting a point of degree at most one.

The minimal set is unique if $P$ has positive $D$. Indeed two such sets have sparse intersection containing the added edge. Their union would span at least as many edges as points, forcing a whole cubic component by the degree bound. This is impossible by connectivity and $D\gt0$. Deleting a cubic point of the minimal set restores sparsity. There is such a point since linearity rules out a violation on three points and only three units of degree deficit from three occur inside the set.

In particular if the added edge joins three leaves, all its points have degree two and account for the full deficit. Every other point inside the minimal set is cubic there. No outside edge can touch the set, so it is all of $P$, with $D(P)=1$. Deleting a cubic point leaves no isolates and gives a connected system with $D=3$, since each component needs at least two units. Thus in this case $s(P)\ge-3$ by (2).

## Three unavailable points and an edge

We record two bounds used for the leaf analysis.

**Three unavailable points.** A connected subcubic piece of slack at most twelve with at most $M-2$ edges cannot have three unavailable points. They would all be leaves by the deletion cost. They are on distinct edges since deleting an unavailable leaf with another left isolated costs at least seventeen. Add a triple on the three leaves. The slack falls by nineteen, to at most minus seven. The preceding repair rules this out if no $F$ is created. In a new $F$ the added edge would avoid its center, as its points have degree two. Their old edges would go through a common cubic point and their other ends would form an edge. Deleting that center from the original piece leaves three isolates and just one nontrivial component, giving slack at most $12+3-18\lt0$.

We will also use that **two unavailable points are impossible at slack at most eleven**, when the piece has at most $M-2$ edges. Deleting one leaves no isolates and one or two components of total slack at most $k-1$. In two components prescribe the second point and hit the deleted edge from the other component. In one component its two contacts are nonadjacent, so availability and the two-edge test let us prescribe the second point while hitting the pair. This contradicts unavailability.

**An edge.** In a nonsingle connected subcubic piece of slack at most two with fewer than $M$ edges, an edge cannot have all three pairs incompatible. At least two of its points are nonleaves. By (4) these have degree two and deleting both leaves no isolates. Hence the third is also a nonleaf and has degree two. Delete all three. Four edges disappear and $\tau$ falls by at most two. The three outer pairs have at least three distinct contacts altogether by linearity. With $k+i\le6$, (2) yields

```math
0\le S\le11+k-6i.
```

The decrease of $\tau$ must be exactly two. Every nonisolated contact is unavailable, since otherwise we could restore a minimum transversal with two members of the original edge. Thus $10k\le S$. The contact count rules out $k=0$, and the inequalities force $k=1$, $i=0$. The preceding three-point bound gives the contradiction.

## The leaf classification

A **small piece** means a single triple or one of the two ten-point systems

```text
012 134 235 367 468 479 589
012 134 235 367 468 569 789
```

up to relabeling. Each has slack zero. The ten-point list uses the [ten-point enumeration](check_thirteen.py). Fix the leaf edge $012$ with $1,2$ of degree two. Up to renaming, their remaining edges are $134$ and either $256$ or $235$. Choose the four other triples from the seven remaining points. Test linearity, sparsity, exclusion of $F$, degree at most three and use of all ten points. Of 372 and 318 surviving labelings respectively, those with $\tau=4$ have just the two forms displayed. The program checks the reletterings and counts 33 and 32 minimum transversals.

**Claim.** If $J$ is $H$ or a smaller connected subcubic system of slack at most one, and has a leaf, then $J$ is a small piece.

We prove the claim first for slack at most zero, then for slack one. Some common steps are stated for slack at most two to permit their later use. At slack two we will only need systems with $D\ge4$ and at most $M-3$ edges. In the first step we allow $H$ itself, so a conclusion of slack zero excludes $H$.

### The basic removal

Assume $J$ is nonsingle with leaf $z$ on $zuv$. By (3), $u,v$ have degree two when $s(J)\le1$. For now assume degree two also when $s(J)=2$. Put $s=s(J)$. Write the other two edges as $uab,vde$. There are at least three distinct contacts in $`U=\{a,b,d,e\}`$. Delete $z,u,v$ to obtain $R$. We can restore a transversal with $u,v$, so

```math
0\le S\le s+14+k-6i,\qquad k+i\le4.
```

The drop of $\tau$ must be two. All nonisolated contacts are unavailable, as otherwise adding just one of $u,v$ suffices. Hence $10k\le S$. We cannot have $k=0$ since that would mean $i\ge3$. Thus $k=1$ and $i\le1$. One isolate would leave two unavailable contacts in slack at most eleven. We conclude that $R$ is connected with

```math
s(R)=s+15,\qquad D(R)=D(J).
```

Every point in $U$ has degree one or two in $R$.

### When all the contacts are leaves

If two contacts share an edge, delete both. The remaining system $B$ is connected, since $R$ cannot be a single triple of unavailable points. The minimum size is unchanged. Thus $s(B)=s-2$, forcing $s=2$. A third contact is a leaf of $B$. Indeed the third point of the deleted edge belongs to $B$ and cannot be unavailable in $R$, since a minimum transversal of $B$ through it still covers $R$. At the slack-two stage the slack-zero classification is already available, so $B$ is small. We have obtained $R$ by identifying a leaf of a single triple with a noncubic point of a small piece. We keep this outcome for the final enumeration.

Otherwise add a triple on three of the unavailable leaves. The result has slack $s-4$. If this creates $F$, the three old edges have a common center and their other ends form an edge. Delete the center in $R$, leaving three isolates and one component of slack at most $s$. The drop of $\tau$ must be one by (2). A compatible pair on the surviving contact edge would let us add the leaf of the remaining spoke and get a minimum transversal of $R$ using an unavailable leaf. Hence that component is a single triple by the edge result above. This gives $n(J)=10$, $m(J)=7$ and $\tau(J)=4$, a small piece.

If the addition avoids $F$, the sparsity repair forces $D(J)=2$ and $s\ge1$. We only need $s=1$ in this case. The added system has slack $-3$ and the three added-edge endpoints are its only degree-two points. One has a cubic neighbor, since its two incident edges have four distinct other points. Deleting that neighbor leaves a connected zero-slack system with $D=3$ and a leaf. The slack-zero classification gives one of the ten-point systems. The three-spoke check below rules this out.

### Deleting an unavailable degree-two point

Take $x\in U$ of degree two in $R$. Its two edges have four distinct contacts. Its deletion leaves total slack

```math
0\le S=s-2+k-6i,\qquad k+i\le4.
```

In particular $i=0$, and every component has all points available. Any component receiving just one contact must contain a member $y$ of $U$ other than $x$, by criticality in $J$ applied to the deletion of $z,u,v,x$. Otherwise it would meet only one removed edge.

Suppose $k\ge2$. If a component $B$ receives just one contact, prescribe $y$ there. When $k\ge3$ the other three contacts allow us to hit the two removed edges from distinct other components. This is impossible since we would have a minimum transversal of $R$ through $y$. For $k=2$ the other component $A$ has a pair of nonadjacent contacts $p,q$ from one edge and a contact $r$ from the other. Thus $r$ is incompatible with both $p,q$. The two-edge test forces $s(A)\ge2$, so $s=2$, $s(A)=2$, $s(B)=0$. This is another outcome for the slack-two stage. In fact adding $pqx,xrb$ to $A$, with $b$ the contact of $B$ and now treated as a fresh leaf, gives a zero-slack system with a leaf. It is subcubic since the contacts lost incident edges. The slack-zero classification gives a ten-point system. Also $y$ differs from $b$ and is incompatible with it in $B$, since we can hit the private pair from $A$. Thus $B$ is small. Again $R$ is obtained by identifying a leaf of a small piece with a noncubic point of another small piece.

In all remaining disconnected cases $k=2$ and each component receives two contacts. If each receives a whole pair, each must also contain a member of $U$ other than $x$ by criticality. In each component such a member must differ from both contacts and be incompatible with both, as the other component can cover its pair. The two-edge test forces total slack at least four, impossible.

Thus both removed edges cross. In each component a member of $U$ other than $x$ differs from both contacts and is incompatible with both. Indeed the other component can cover either remaining edge. At slack at most one we proved that there is room for at most one such member in each component and that the contacts are compatible except in a single triple. The extension to slack two will be proved separately below. As there must be at least two members in total, there is one per component. If either pair of contacts is compatible, choose both and prescribe the member in the opposite component. Consequently both components are single triples. Restoring the deleted points gives one of the ten-point systems.

Now suppose $R-x$ is connected. Its slack is $s-1$, so $s\ge1$, and $D(R-x)=D(J)+1\ge3$. If it has a leaf, the already established classification for the lower slack makes it a ten-point piece. The two-spoke check below rules this out.

**Spoke checks.** In a restoration of two or three edges through a fresh point the pairs of contacts are disjoint, the members of each pair are nonadjacent and all contacts were noncubic. The [extension check](check_leaf.py) tries all such pairs on each ten-point piece and enforces subcubic degree, linearity and exclusion of $F$. None of the 85 and 83 two-spoke restorations has $\tau=4$ with four unavailable noncubic points or with three such points including a leaf. The repeated member of $U$ would have to be a leaf in $R$. None of the 104 and 98 three-spoke restorations has minimum degree at least two and $\tau=5$.

This finishes the slack-zero step, since the connected case requires $s\ge1$. For the higher steps, outside of the small outcomes already recorded we can apply the connected case to every degree-two point of $U$. Therefore $R$ has minimum degree two. Any leaf would either persist or become an isolate. Each member of $U$ occurs only once, so there are four, and every neighbor of each is cubic in $R$ because deletion leaves no leaf. In particular no two lie on a common edge.

### Four degree-two contacts

A set of at least two points is tight if its induced edge count is its size minus two. Two tight sets meeting in at least two points have tight union by sparsity. In a tight set with more than two points every point lies on an induced edge.

**No proper tight set contains $U$.** First consider any $L=R-x$ for $x\in U$. It is connected with slack at most one. Suppose its edges split into two connected parts $A,B$ on their own supports meeting in $q=1$ or $2$ points. Then

```math
s(A)+s(B)=s(L)+6q+1-24\bigl(\tau(A)+\tau(B)-\tau(L)\bigr).
```

The bracket is a nonnegative integer and so must be zero. Each shared point is unavailable on at least one side, ruling out $q=1$. The same exclusion holds without connectedness of the two parts, since splitting at a single common point gives a connected split there. For $q=2$ both parts must be connected since otherwise there is such a one-point split.

Both unavailable points must be on the same side, of slack at most fourteen. They are leaves. Indeed deleting an unavailable degree-two point here leaves at most $k-3-6i$ units of slack with $k+i\le4$. Thus there are three or four components and all have slack at most one. We can prescribe the other point while meeting both removed edges from distinct components, except possibly when that point is in a component with a whole pair and the other components meet just the opposite edge. Then use the two-edge test to meet the pair while prescribing this point. All these choices contradict unavailability.

The leaves are on distinct edges. Adding a triple on them and a fresh point raises $\tau$ by one, so this side has slack at least thirteen. The other side has slack at most one and its two shared points are incompatible. Indeed deleting both leaves on the first side must lower $\tau$, by (2) with at most four components. Choosing both on the other side would therefore contradict additivity.

Now let $W$ be a proper tight set in $R$ containing $U$. Its six units of degree deficit include four at $U$, leaving at most two incidences from inside points to exterior edges. There are at least two exterior edges by minimum degree two. In $R-x$ the inside and outside edge families are still nonempty, since $W$ has at least four edges meeting $U$ and at most one exterior edge at $x$. At least two shared points are required by the split argument. Hence the two exterior incidences are at distinct points $r,t$ outside $U$, unchanged by each deletion. Each point has degree two inside and one outside.

The exterior part is fixed. If it has slack at most one, $r,t$ must both be leaves inside after every deletion, impossible as each has only two inside edges and each meets at most one member of $U$. If it has slack at least thirteen, $r,t$ are incompatible inside after every deletion, so at least one is a leaf. Every $x$ then meets one of them. All four incidences of $r,t$ inside are needed. In particular the points are nonadjacent and each $x$ meets just one of them. After deleting $x$ they are a nonadjacent leaf and nonleaf, contradicting (4).

**Adding a triple.** For each of the four triples on $U$, the addition preserves linearity and the degree bound. It increases $\tau$ by one, giving slack $s-4\lt0$. Thus it creates $F$ or its points lie in a tight set in $R$. For $D(J)\ge3$ at most one triple can avoid $F$, by the union property and the preceding exclusion.

For $D(J)=2$ we only need $s=1$. If a triple avoids $F$, take the unique minimal violating set in the augmented system, which has $D=1$. If that set contains a degree-two point of the augmented system, the point has a cubic neighbor inside, since only three degree-two points exist altogether. Deleting this neighbor restores sparsity and gives a connected system of slack zero with a leaf and $D=3$. This leads to the excluded three-spoke restoration. Thus the two original degree-two points outside $U$ are both outside the minimal set. Two such sets from different additions, viewed as tight sets in $R$, would have proper tight union containing $U$, again impossible.

In both ranges at least three triples create $F$. Any triple avoiding $F$ lies in a proper tight set containing exactly three members of $U$.

**Finite obstruction.** Write the two edges through each $x\in U$ as pairs on the other points, colored $x$. There are eight distinct pairs, two disjoint pairs of each color. At most four points belong to three pairs. Indeed deleting $U$ lowers $\tau$ by at most three since its points are unavailable. Thus (2) gives $S\le24+k-6i$ with $k+3i\le16$, and each point in three pairs becomes isolated.

A new $F$ on adding a color triple has two possible forms. If its center lies in the new edge, the two pairs of the center color form opposite edges of a four-cycle whose other edges have the other two colors. Otherwise there is a point on three pairs, one per color, with the three other ends forming an old edge. This edge cannot contain a colored pair or a point already incident with three pairs.

Here is the [four-color check](check_leaf.py). Each two colors occur together in a triple creating $F$, so their supports intersect. Enumerate multisets of nonempty subsets of the colors of size at most three, one subset per vertex, with four occurrences of each color and at most four subsets of size three. Pair the four occurrences of each color in all three ways. Reject repeated pairs. When the four-cycle witness is present we need no extra edge. Otherwise try the old edges just described or mark this color triple for the tight-set test. At most one triple can be marked. Retain only linear, subcubic, $F$-free patterns of the eight original edges and the selected old edges.

Thirty patterns already contain eight edges on ten points including all four colors. This tight set cannot be proper and cannot be all of $R$ since $6\cdot10+5\cdot8+1-24\tau$ cannot be sixteen or seventeen. In the other 96 patterns exactly one triple is marked. Test all intersections of a putative tight set with the displayed points containing just the three marked colors among $U$ and at least one whole incident edge for each of them. All edges on these points of $U$ are displayed. At least four incidences from inside points to exterior edges are already visible, exceeding the budget of six together with the three degree deficits at the marked colors.

This proves the classification at slack one. It also completes the four-contact case needed at slack two.

## The slack-two cases

We first justify the extension of the two-contact argument used in the disconnected case. Let $p,q$ be distinct noncubic contacts and $y$ a third noncubic point incompatible with both in a connected subcubic piece $B$ of slack two with at most $M-3$ edges. We show that $y$ is unique and $p,q$ are compatible.

If $p,q$ are nonadjacent, add $pqw,wyz$ as in the two-edge test. The result is subcubic with slack zero and a leaf, hence a ten-point system. The [fork check](check_twenty_four.py) removes either nonleaf neighbor $w$ of the unique leaf, dropping the isolate. It tests all nonadjacent noncubic pairs of the remaining system against its minimum transversals. For the eleven choices with a common incompatible noncubic point, this point is unique and the pair compatible.

For adjacent $p,q$ we need one observation from (4). An incompatible nonadjacent leaf and nonleaf in $B$ force the following eight-point system. Delete the leaf and the nonleaf, which has degree two. The three removed edges each give two contacts. Two zero-slack components remain, each meeting at least two removed edges. If a pair is wholly in one component and another edge crosses, the two-edge test permits hitting that pair together with the contact of the crossing edge. More explicitly, with two crossing edges use the other component to hit the remaining crossing edge. With one crossing edge each component has a whole pair, and the second component can hit its own pair. Either way all three edges could be covered without paying for the removed points, impossible by (2). The meeting condition excludes zero crossing edges.

Thus all three edges cross. The three contacts on each side are distinct and pairwise incompatible, or we could again hit all three edges. In a zero-slack piece this forces a single triple. Indeed the two-edge test would force the contacts pairwise adjacent, and in a nonsingle piece at most one could then be a leaf, leaving two compatible nonleaves. Hence the system has disjoint triples $012,345$ and edges $036,147,257$ where $6$ is the leaf and $7$ the nonleaf. In this system $7$ is the only nonneighbor incompatible with $6$. To include $6$ and any one point on $14$ or $25$, choose a point on the other pair in the opposite triple. Also $7$ is not adjacent to either neighbor of $6$.

Return to the adjacent contacts $p,q$. At least one is a nonleaf. If $y$ is a leaf, it must be adjacent to each nonleaf contact by the observation, since otherwise the other contact could not be adjacent to the exceptional nonleaf and incompatible with $y$. No contact can then be a leaf, since a nonleaf cannot have two leaf neighbors. Thus $y$ is the third member of the edge through $p,q$.

If $y$ is a nonleaf and one contact is a leaf, it is adjacent to that contact by the same eight-point observation. Otherwise the other contact, a neighbor of the leaf, is nonadjacent to $y$ and a nonleaf, hence compatible with $y$ by (4). Again $y$ is the third member of the contact edge. Finally if all three are nonleaves, $y$ must be adjacent to both by (4). If they are on three distinct pair edges, deleting $p,y$ isolates $q$, since $q$ has degree two, contradicting (4). This proves uniqueness in all cases. The edge result rules out incompatibility of $p,q$ as well.

### How slack two can arise

Suppose $J$ results from deleting a cubic point of $H$ and stays connected with a leaf. By (3) there were no isolates, so $D(J)=D(H)+2\ge4$ and $s(J)\le2$. The leaf classification excludes $s(J)\le1$. Thus $s(J)=2$, $s(H)=-1$, and the original cubic point costs one in the minimum transversal.

If a leaf of $J$ has a cubic neighbor $x$, delete $x$. Formula (3) forces exactly one isolate, two components of slack zero and five contacts. Write $z$ for the isolated leaf and $y$ for the remaining contact of $zxy$. The components meet at least two different removed edges each and have two and three contacts respectively. If $y$ is in the smaller contact group, prescribe it there. The opposite group has a private nonadjacent pair and one other contact, so the two-edge test lets us hit both remaining edges. This contradicts (2) with $r=0$. Thus the two other edges both cross, with $y$ in the three-contact group. Its two companions must each be incompatible with $y$, and the two contacts across from them must be incompatible with one another. Otherwise again all edges can be hit without paying for $x$. Each side has a leaf by (4), hence is small. This is the first finite case.

If no leaf has a cubic neighbor, use the basic removal with $s=2$. The extension just proved validates the argument for two contacts on each side. All cases were excluded there except when $R$ is formed by identifying a leaf of a small piece with a noncubic point of a second small piece. This is the second finite case.

### The last extension check

The [checker](check_twenty_four.py) constructs the two families directly, retaining $D(J)\ge4$, linearity, subcubic degree and exclusion of $F$.

1. For the first family choose the three contacts on one small piece with $y$ incompatible with both others. Choose the incompatible pair on the other small piece. Add the two crossing spokes in both orders and the edge on $x,y,z$.
2. For the second family perform each permitted identification. Use the unique leaf of a ten-point piece or any fixed point of a single triple on the first side by symmetry. In $R$ of slack seventeen choose two distinct pairs of nonadjacent noncubic unavailable points. Allow the pairs to meet. Add $zuv$ and extend the two pairs by $u$ and $v$ respectively.

The checker lists minimum transversals by branching on the chosen point of the first uncovered edge. It retains $J$ of slack two and tries all choices of three disjoint pairs of nonadjacent noncubic points including every leaf among the six contacts. These cover every possible restoration of $H$, which itself has no leaf by the classification. If some minimum transversal of $J$ hits all three pairs then $\tau(H)$ cannot be one larger. Otherwise the checker tests for $F$ in the restoration.

Each family gives 36 records on fifteen points and 16 on twenty-two points, without dividing by symmetries. Among all the choices only 48 restorations from the first family and 40 from the second pass the minimum-transversal test. Every one has $F$. Thus deleting a cubic point with a degree-two neighbor in $H$ must disconnect $H$.

## Finishing the proof

Delete a cubic point $x$ whose removal disconnects $H$. By (3) there are two components with total slack at most three, so every point in them is available. Each component meets at least two of the three spokes through $x$. Call the six neighbors of $x$ its terminals.

If a component $B$ has two terminals, replace it by a single edge on these and a fresh point. If it has three terminals on different spokes, replace it by a single edge on the terminals provided the three opposite terminals do not form an edge. These operations preserve linearity. The first adds an edge with a leaf, and in the second any new $F$ would have to use the replacement edge opposite the edge on the other three terminals, since all three replacement points have degree two. For sparsity check sets containing the new edge. With $b$ points of the opposite side, at most $1+\max(0,b-2)$ edges occur without $x$. Including $x$ adds at most $\min(3,b)$ edges. Both counts give the required deficit.

For the resulting system $H'$ one has $\tau(H')\ge\tau(H)-\tau(B)+1$. Indeed a transversal must use a point of the replacement edge. Extend a selected terminal to a minimum transversal of $B$ retaining the other choices, or exchange the fresh point for a minimum transversal of $B$. Thus $s(H')\le s(H)-s(B)$ because a single triple has slack zero. By minimality a replaceable component must already be a single edge. Two terminals would then leave a leaf in $H$, impossible.

Hence there are three terminals per side. If all spokes cross, at least one side is replaceable since two opposite terminal edges form $F$ with the spokes. Otherwise each side has one private pair and one contact of the crossing spoke. The latter must be incompatible with both members of its private pair, since the other component could hit the remaining spoke. The private pair is nonadjacent. The two-edge test requires at least two slack units in each component, impossible.

We conclude that every cubic point with a degree-two neighbor has a triple of degree-two neighbors, one from each spoke. Such a cubic point cannot be adjacent to another cubic point. The third member of their shared edge would have degree two, so both cubic points would require the other edge through this third member as their terminal triple. The remaining edge of each point of that triple would then contain both cubic points, contradicting linearity.

The system $H$ has minimum degree two and by sparsity contains a degree-two point. Connectivity now implies no two cubic points are adjacent. If $a,b$ count cubic and degree-two points, then $b\ge3a$ by counting neighbors, and $b=3D\ge6$. By [Ouahchi’s inequality](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex) we have $15\tau\le3n+4m+2$. Consequently

```math
15s(H)\ge3(6n-7m-11)=3(4b/3-a-11).
```

Here $4b/3-a\ge b\ge6$, so a negative integral slack requires $b=6$ and $a=2$. In that case all six edges are covered by the two cubic points, directly contradicting negative slack. This proves (1).

## Reproduction

Use Python 3.12 or later with assertions enabled. Run [the ten-point enumeration](check_thirteen.py), [the spoke and four-color checks](check_leaf.py) and [the two-contact and final extension checks](check_twenty_four.py) from this directory. The enumeration bounds are part of the proof. The checks cover the finite alternatives only.
