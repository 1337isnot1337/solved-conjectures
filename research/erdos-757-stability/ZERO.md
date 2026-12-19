# Leaf obstructions at zero slack

Retain the [sparse I11 setup](I11.md), including the minimum size $M$ of a hypothetical violation. All systems here are subcubic. A point is available if it belongs to some minimum transversal. We characterize the smallest nontrivial zero-slack components with leaves, then give restrictions in arbitrary order. The [checker](check_zero.py) verifies the two representatives directly.

## Statement

Suppose a connected member $J$ of the class has fewer than $M$ edges and

```math
p(J)=3n(J)+2m(J)-11\tau(J)=0.
```

If it has a leaf, then either it is a single triple, or it has at least ten points. At ten points there are exactly two possibilities up to relabeling. Each letter denotes a point.

```text
A    zuv   ura   vrb   qrc   qad   qbe   cde
B    zuv   uth   vty   hab   hcd   tac   ybd
```

They have 32 and 33 minimum transversals respectively. Both have transversal number four. In particular the absence of leaves in the strict counterexample does not extend without exceptions to its smaller pieces of slack zero.

## Reduction

Let $zuv$ contain the leaf $z$. Neither other point is cubic, since deleting a cubic point increases slack by at most two, insufficient for even one isolate. If there is another leaf on this edge, deleting the third point gives two isolates, forcing that point also to be a leaf. Hence we may assume both $u,v$ have degree two.

Delete $z,u,v$, leaving $R$. As in [the strict case](I11.md), three triples disappear and the transversal number falls by exactly two. Hence $p(R)=7$. The other two deleted edges had at least three distinct outside points, all unavailable in $R$. Indeed paying for one of $u,v$ suffices if a minimum transversal of $R$ hits the other outer edge. No outside point is isolated, since three isolates cost nine and one isolate together with a nonisolated unavailable point costs at least eight.

In fact $R$ has no isolates, and all unavailable points in it have degree one or two. No unavailable leaf is adjacent to another unavailable point. An unavailable point of degree $d$ can be deleted with no change in transversal number, leaving slack $7-3-2d\le2$. This gives the degree assertion and forbids any isolate in $R$. Every point left after this deletion is available. In particular a remaining neighbor can be prescribed in a minimum transversal. If the deleted point has degree one, that prescription makes its neighbor available in $R$.

Suppose two adjacent points $s,t$ are both unavailable of degree two, with edges $sta,sbc$ through $s$. In $R-s$ the point $t$ is a leaf, and the slack is zero. It cannot be compatible with $b$ or $c$, since a minimum transversal through such a pair would show that $t$ is available in $R$. Here compatibility means occurring together in a minimum transversal.

The component of $R-s$ containing $t$ must contain $b,c$ since minimum transversals of distinct components can be chosen independently. It is not a single triple since $b,c$ were together on $sbc$. Its slack is zero by additivity. Thus two adjacent unavailable points would give a strictly smaller nontrivial zero-slack example with a leaf.

## Orders through ten

Induct on the number of points through order ten. By the preceding reduction there are no adjacent unavailable points in $R$ in this range. Take $U$ to consist of the distinct outside points of the two deleted outer edges. Each edge of $R$ contains at least two points in the complement of $U$, and these pairs cannot repeat. If $n=n(J)$ then

```math
m(R)=m(J)-3\le {n-3-|U|\choose 2}.
```

The left side is positive since every outside point is nonisolated. We need $n\ge8$. At $n=8$ the right side is at most one, but one edge cannot meet the three or more points of $U$. At $n=9$ we have $4\le m(J)\le6$, inconsistent with divisibility of $3n+2m(J)$ by eleven. At $n=10$, $4\le m(J)\le8$ gives $m(J)=7$, and the pair count forces $|U|=3$.

These three points have at most four incidences in $R$. If they are all leaves, the fourth edge is a triple on the four remaining points. All the remaining pairs of these four points must occur, so the other three edges share the fourth point. Exactly one of the leaves is repeated in the two deleted outer edges, giving A.

Otherwise one of the three points, say $h$, occurs twice. Its edges can be written $hab,hcd$. The two remaining edges use the two leaves and two further pairs from the four points $a,b,c,d$. These pairs must be disjoint. If they shared a point, that point and $h$ would be a minimum transversal of $R$ since $\tau(R)=2$. But $h$ is unavailable. The two pairs thus form a second perfect matching. A leaf has to be the repeated outside point because of the degree bound. This is B.

The checker verifies linearity, sparsity, exclusion of the five-edge configuration and the stated minimum-cover counts for both. It distinguishes the two by those counts. This completes the induction.

## Three unavailable leaves in arbitrary order

There is a further restriction on $R$. If it has three unavailable leaves, these are its **only** unavailable points. Either $J$ is A, or $n(J)-m(J)=2$ and $n(J)\ge14$.

Let the three leaves be $x,y,w$. They belong to distinct edges, since deleting one leaves slack two. Add $xyw$ to $R$, raising the transversal number by exactly one and changing the slack to $-2$.

If this creates the forbidden configuration, the three old leaf edges pass through one cubic point $q$, and their other three endpoints form an edge. Deleting $q$ from $R$ leaves at most nine units of slack and three isolates. Thus after discarding those isolates the slack is zero. Unless the edge on the other endpoints is a single-triple component, at least two of its points have degree two in this graph. Indeed two leaves on one edge of a zero-slack graph would force the third to be a leaf too, and all three points lost an edge at $q$.

Those two degree-two points would be compatible. In a graph of slack zero, deleting an incompatible pair lowers the transversal number exactly once by availability, and gives slack $5-2j$ when $j$ edges disappear, impossible for $j\ge3$. Take the two together, then add the leaf on the remaining edge at $q$. This is a minimum transversal of $R$ using an unavailable leaf, a contradiction. The component through $q$ is therefore just the four-edge system in A. It has slack seven and only its three leaves are unavailable.

If there is no forbidden configuration, minimality forces a sparsity violation after the addition. Any minimal violating set has exactly one fewer edge than points and minimum induced degree two, as in [one-edge repair](I11.md). Since it contains $x,y,w$, the deficit of three from cubic degree is used up by these three points. All other points in this set are cubic, so it is an entire component. Before the addition, this component was tight for sparsity. Moreover the remaining components have zero slack. To see this, delete any cubic point of the violating set. The resulting graph is sparse by one-edge repair and its slack is at most zero. Its components all have zero slack.

In either case all other components of $R$ have no unavailable points. In the second case the only possible unavailable points within the identified set before addition are the three leaves, by the degree bound for unavailable points. Connectivity of $J$ then excludes any other component of $R$, since only unavailable points touch the two deleted outer edges. The first case gives A. In the second case $n(J)-m(J)=2$, so $5n(J)-4$ is divisible by eleven. The order bound already proved yields $n(J)\ge14$.

These tests do not classify all zero-slack systems or settle I11.
