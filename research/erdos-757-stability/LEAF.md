# All zero-slack components with a leaf in the I11 induction

**Structural result, 12 December 2026.** We finish the [zero-slack leaf analysis](ZERO.md) for the [sparse 6/11 proposal](I11.md). The induction hypothesis in this note is essential. We do not prove the proposal or determine the exact constant in [Erdős 757](https://www.erdosproblems.com/757). An unconditional lower bound is [7/13](THIRTEEN.md).

## The statement

Work with finite linear triple systems in which every nonempty family of edges spans at least two more points than its size and there is no copy of

```math
F=\{012,034,056,135,246\}.
```

Write $n,m,\tau$ for the number of points, number of edges and minimum transversal size. Here isolated points count. Put

```math
p=3n+2m-11\tau,\qquad D=n-m.
```

Assume every system in this class with fewer than $M$ edges has $p\ge0$. In particular the hypothesis holds below a smallest counterexample to I11, if one exists. It is imposed on the whole class, without a degree restriction.

**Claim.** A connected system $J$ in this class with fewer than $M$ edges, maximum degree three or less, $p=0$ and a leaf is a single triple or one of these two systems up to renaming.

```text
012 134 235 367 468 479 589
012 134 235 367 468 569 789
```

These are the 33-cover and 32-cover examples of [the earlier study](ZERO.md). The [ten-point enumeration](check_thirteen.py) independently gives these representatives. We will use induction on the number of edges of $J$. The argument for $D\ge3$ uses the classification only on smaller systems of $D\ge3$. We establish that part first, then apply it to $D=2$.

## Tools

Keep the terms **available** for a vertex occurring in a minimum transversal, **compatible** for two vertices occurring together in one, and **adjacent** for vertices on a common edge. Deleting a point removes all edges through it.

- Deleting a vertex of degree $d$ changes $p$ by at most $8-2d$. If the vertex is unavailable, the change is $-3-2d$. Thus unavailable vertices cost at least $3+2d$ in slack. Every isolate accounts for three units.
- Every edge in a system with $p=0$ is critical. Deleting that edge alone would otherwise give $p=-2$. Consequently, if some points are deleted, a remaining component with $p=0$ cannot meet just one of the removed edges. It would already be a component after the removal of that edge alone, and an available point could cover it at no extra cost.
- In a zero-slack system two nonleaves are compatible, and so are any nonadjacent leaf and nonleaf. Otherwise deleting both lowers the transversal number by at most one while removing at least three edges, giving $p\le5-6$. Two leaves on a common edge force a single-edge component, and no cubic point has a leaf neighbor. Indeed deleting a degree-two point cannot leave two isolates, and deleting a cubic point cannot leave even one.
- In a zero-slack piece with room to add two edges while staying below $M$, a point $y$ is compatible with at least one of two other nonadjacent points $a,b$. Otherwise adding $abw,wyz$ with $w,z$ fresh increases the transversal number by one, yielding $p=-1$. Linearity is clear and peeling off the fresh points proves sparsity and exclusion of $F$. This is [Ouahchi’s two-edge test](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/c820c6797cb36e4bc1f39d9a0bd1597b78195f92/paper.tex) at I11 weights.

We need a separation observation. Partition the edges of a connected system of slack zero into two nonempty parts $A,B$ on their respective supports, sharing $q\le2$ vertices. Then

```math
0\le p(A)+p(B)=3q-11(\tau(A)+\tau(B)-\tau(A\cup B)).
```

The transversal numbers add since the bracket is a nonnegative integer. Each shared point must be unavailable on at least one side. This rules out $q=1$ and puts both unavailable points on the same side for $q=2$. On that side both are leaves because the slack is at most six. They are nonadjacent, since deleting one unavailable leaf with the other left isolated costs at least eight units. Adding an edge on the two leaves and a fresh point costs six units of slack, so that side has slack six and the other has slack zero. This use requires that the original union have fewer than $M$ edges, which suffices since both parts are nonempty.

The two shared points are incompatible on the zero-slack side. In fact deleting them both on the other side must lower its transversal number, since the loss of six point units and four edge units exceeds six. A minimum transversal containing both on the zero-slack side would therefore contradict additivity.

## Removing the leaf

Assume $J$ has more than one edge and its leaf $z$ lies on $zuv$. Both $u,v$ have degree two. Delete $z,u,v$ to get $R$. The two other removed edges have the form $uab,vcd$. Write $U$ for the distinct points among $a,b,c,d$. By linearity there are at least three. Adjoining $u,v$ suffices to restore a cover, so

```math
p(R)=-15+11(\tau(J)-\tau(R))=7,\qquad D(R)=D(J).
```

Indeed all smaller drops give negative slack. Every point of $U$ is unavailable in $R$ or one of $u,v$ would suffice. There are no isolates. Three would exceed the budget and one together with an unavailable nonisolated point would cost at least eight. All components meet $U$, so $R$ is connected. Each point of $U$ has degree one or two.

### Deleting an unavailable degree-two point

If $x\in U$ has degree two, $K=R-x$ has slack zero, no isolates and $D(K)=D(J)+1$. Its four contacts with the two removed edges are distinct.

If $K$ is disconnected, both components must be single triples, as follows. A component with just one contact must contain a point $y$ of $U$ other than $x$ by criticality in $J$, applied to deletion of $z,u,v,x$. Choose a minimum transversal through $y$. With at least two other components, assign the two edges at $x$ to different such components through their contacts. With just one other component it contains three contacts, including a nonadjacent pair from one edge. Use the two-edge test there to hit both edges. In either case this gives a minimum transversal of $R$ through $y$, impossible.

Thus two components get two contacts each. If each gets one whole pair, any $y$ in $U$ other than $x$ can be prescribed while hitting that pair, by availability or the two-edge test. This is again impossible. Both edges cross. In either component every $y$ of $U$ differs from the contacts and is incompatible with both, since the other component can hit the remaining edge. So the contacts are adjacent. In a nonsingle component at least one contact is a nonleaf. Thus $y$ is a leaf adjacent to it, and the other contact must also be a nonleaf since a degree-two point cannot have two leaf neighbors. So $y$ is adjacent to both. In all cases there is room for at most one such $y$, the third point of the contact edge. There must be one per component. A nonsingle component would have two compatible contacts, permitting a choice through the other component’s $y$. This proves the assertion. Restoring the deleted points now gives ten points and seven edges in $J$.

If $K$ is connected and has a leaf, its excess $D(K)$ is at least three. The inductive classification makes $K$ one of the two ten-point examples. The two-spoke check below excludes this case.

### Adding an edge on unavailable points

If every point of $U$ is a leaf, the [earlier reduction](ZERO.md#three-unavailable-leaves-in-arbitrary-order) applies. These leaves lie on distinct edges. Add a triple on three of them. An $F$ forces the ten-point example with 32 covers. Otherwise the new system is a minimal sparsity violation on its whole support, with $D(J)=2$. Its only noncubic points are the three added-edge endpoints of degree two. We return to this case below.

The outstanding case is therefore that some $x\in U$ has degree two and $R-x$ has no leaves. Then $R$ has minimum degree two, since a leaf would have persisted or become an isolate. No point of $U$ could occur twice among $a,b,c,d$, so $U$ consists of four degree-two points. For every $x\in U$ the preceding deletion argument applies. Excluding the ten-point outcome and the two-spoke extensions, every $K=R-x$ is connected and leafless. Hence all neighbors of $x$ in $R$ are cubic. In particular no edge contains two points of $U$.

## Four unavailable degree-two points

Call a set $S$ of at least two points **tight for sparsity** if the induced edge count is $|S|-2$. Two such sets meeting in at least two points have a union tight for sparsity, by counting their edges and subtracting at most the size of their intersection minus two. When such a set contains at least three points every point lies on an induced edge.

### No proper set tight for sparsity contains all four

Suppose $S$ is one. It has six units of degree deficit from degree three. The four points of $U$ already account for four. Thus at most two incidences from points of $S$ go to exterior edges, meaning edges not wholly in $S$. There must be exterior edges by connectedness and properness. There cannot be just one, since a point outside $S$ has degree at least two.

Fix $x\in U$ and delete $x$. The inside and outside edge families still have edges. On the inside at least four edges originally meet $U$, no two of these points sharing an edge. On the outside, even if both edges of $x$ were exterior this would leave $x$ isolated inside $S$, which is impossible. The two parts in $R-x$ must have at least two shared points by the separation observation. Thus the two exterior incidences are at distinct points $r,s$ outside $U$, both unchanged by each deletion, each with degree two inside and one outside. In particular every edge meeting $U$ is inside $S$.

The exterior part is fixed as $x$ varies. If its slack is zero, $r,s$ must both be leaves on the inside after each deletion. Both would have to be adjacent to all four points of $U$ inside $S$, impossible since each has only two inside edges. If the exterior slack is six, the inside after each deletion has slack zero and $r,s$ are incompatible there. At least one of them must be a leaf, so every $x$ is adjacent to at least one of $r,s$. There are exactly four incidences at $r,s$ inside $S$ and each involves at most one point of $U$. Consequently each $x$ meets just one of $r,s$, and no inside edge contains both $r,s$. Deleting $x$ leaves a nonadjacent leaf and nonleaf, which are compatible. This contradiction proves the assertion.

### The four triples

For each of the four triples $T$ on $U$, adding $T$ to $R$ preserves linearity and gives a subcubic system $R^+$ with $p=-2$. Indeed the minimum transversal number increases by one. There are fewer than $M$ edges. Thus either this creates $F$, or some set tight for sparsity in $R$ contains $T$.

Suppose first that $D(J)\ge3$. The whole of $R$ is not tight for sparsity. At most one of the triples can lie in a set tight for sparsity, by the union property and the exclusion of a proper set containing all four.

Suppose instead that $D(J)=2$. We may now use the established $D\ge3$ classification. If adding $T$ avoids $F$, a minimal violating vertex set $S$ in $R^+$ has $|S|-1$ edges and minimum induced degree two, and is tight for sparsity in $R$. This follows by deleting an edge or a point of degree at most one. The minimal set is unique. Two different minimal sets would both contain $T$, with sparse intersection, giving a union carrying at least as many edges as points. Such a union would be a whole cubic component in the subcubic system $R^+$, impossible since it is connected with $D=1$.

If $S$ contains any degree-two point of $R^+$, that point has a cubic neighbor in $S$. Indeed the three degree-two points of $R^+$ are the only ones in the whole system and two edges at one point have four distinct other points. Delete that cubic neighbor. This restores sparsity by uniqueness, gives no isolates and leaves slack at most zero, hence zero. The result is connected since $D=3$ and each component needs at least two units. It contains a leaf, so it is a ten-point example. The three-spoke check below rules this out.

In $R$ there are six degree-two points, two outside $U$. Both must therefore lie outside $S$. The union of two such sets for different triples would be proper and tight for sparsity and contain all of $U$. Hence in this case too at most one triple avoids creating $F$, and any such triple belongs to a proper set tight for sparsity containing exactly three of the four points.

This deletion argument also deals with the earlier case of three unavailable leaves when the added edge avoids $F$. There the minimal violating set is the entire system and a cubic neighbor of an added-edge endpoint again leaves a zero-slack system with $D=3$ and a leaf.

### Finite obstruction for the four triples

Three or more of the four additions must create $F$. The following is the complete finite test. The [checker](check_leaf.py) performs the enumeration.

Replace each triple through $x\in U$ by the pair of its other points, colored $x$. We get eight distinct pairs forming a simple graph of maximum degree three, with two disjoint pairs of each color. Removing $U$ from $R$ decreases $\tau$ by at most three, since a drop of four would permit a minimum transversal through all four unavailable points. Thus

```math
p(R-U)\le7-12-16+33=12.
```

A vertex on three colored pairs becomes isolated, so there are at most four such vertices.

A new $F$ using a triple of colors has just two forms.

1. If the added triple contains the center of $F$, the two pairs of the center color form opposite edges of a four-cycle. Its two other edges have the other two colors.
2. Otherwise a vertex is common to three pairs, one per color, and the three other ends form an old triple. In particular they cannot contain a colored pair or a vertex already incident to three pairs.

Every two colors occur together on at least one of the three triples creating $F$, so their vertex supports intersect. Enumerate vertices by the nonempty set of up to three colors incident to each. Each color occurs four times. For each multiset of these supports, choose independently one of the three perfect matchings per color and discard repeated pairs. For every color triple with a four-cycle witness we need retain no additional edges. For each other color triple choose an old triple as in the second form or mark the color triple for the sparsity test. At most one can be marked. Retain the eight original triples and all chosen old triples, rejecting failures of linearity, the degree limit or exclusion of $F$. This enumerates necessary conditions only.

Thirty patterns already have eight triples on ten points containing all four colors. They would give a set tight for sparsity, which cannot be proper. Nor can this be the whole $R$, since $3\cdot10+2\cdot8-7$ is not divisible by eleven.

In the remaining 96 patterns exactly one triple is marked. Consider the intersection of a putative set tight for sparsity with the displayed points. It must contain exactly the three marked colors, and an entire incident edge for each. Indeed all edges on these colors are displayed. The checker tests every such intersection. At least four incidences from inside points to exterior triples are already visible. Together with the three units of degree deficit at the marked colors, this exceeds the six units possible in a set tight for sparsity. The counts are enumeration records, without quotienting by every isomorphism or witness choice.

## The two small extension checks

In the two-spoke case one recovers $R$ from a ten-point example by adding a fresh point on two edges with four distinct contacts. In the three-spoke case one recovers $R^+$ by adding a fresh point on three edges with six distinct contacts. All contacts were noncubic before the addition and the contacts in each pair were nonadjacent. The [checker](check_leaf.py) enumerates exactly these choices, filtering for linearity, subcubic degree and exclusion of $F$.

- In the two-spoke case $R$ must have transversal number four and at least four unavailable noncubic points, or at least three including a leaf for the repeated label. None of the 85 and 83 extensions of the respective representatives qualifies.
- In the three-spoke case $R^+$ must have minimum degree two and transversal number five. None of the 104 and 98 extensions qualifies.

This proves the induction for $D\ge3$, and then the argument for $D=2$. The computations use Python integers and exhaustive enumeration with assertions. Run both [the ten-point check](check_thirteen.py) and [the extension and obstruction check](check_leaf.py) with Python 3.12 without optimization. There is no independent review or Lean verification.

## Consequence and limit

In a smallest counterexample to I11 with $p=-2$, deleting a cubic point leaves a zero-slack system. If it stays connected it cannot contain a leaf, because its value of $D$ is at least four. If it disconnects, the same replacement and two-edge argument as in [the 7/13 proof](THIRTEEN.md#finishing-the-proof) applies at weights $3,2,11$ with no component term. In particular three components are ruled out by the perfect matching, and a two-component separation gives a single triple of degree-two neighbors. Hence no two cubic points are adjacent. The count then contradicts the 7/13 bound. More explicitly, for $a$ cubic points and $b$ degree-two points, $b\ge3a$, and the 7/13 bound gives

```math
13p\ge 6n-7m-11=4b/3-a-11\ge-11.
```

This excludes $p=-2$. The [basic reduction](I11.md) leaves **$`p=-1`$** possible. A cubic deletion there has total slack one, and the classification here does not apply to that component of slack one.
