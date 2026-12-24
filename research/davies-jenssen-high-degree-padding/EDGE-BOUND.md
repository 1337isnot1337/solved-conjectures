# The minimum-edge step in the thinning proof

The [thinning argument](THINNING.md) applies the following theorem to the graph left available by an independent set. If a finite simple triangle-free graph has $n$ vertices, $e$ edges and independence number $\alpha\le k$, then

```math
6n\le e+13k.
```

This is the theorem of [Radziszowski and Kreher (1991)](https://repository.rit.edu/article/643/). [Fraughnaugh and Locke](https://doi.org/10.1137/S0895480194266434) give an algorithmic proof of the same bound. For related neighbourhood deletions and mixed degrees see also [Bucić and Sudakov, Appendix A](https://arxiv.org/pdf/2007.03667#page=28). The argument below follows the Lean proof of this dependency. It suffices to take $k=\alpha$.

## Counting after a deletion

For any induced subgraph $S$, compute all degrees and counts inside $S$. Put

```math
P_b=e+(3b-5)\alpha-bn,\qquad P=P_6,\qquad D_j=jn-2e.
```

We use $b=5,6$. For a vertex $v$ of degree $d$, let $w(v)$ be the sum of the degrees of its neighbours and let $R_v$ be the graph after deleting its closed neighbourhood. Its neighbours are independent, so exactly $w(v)$ edges disappear. An independent set in $R_v$ extends by $v$. Hence

```math
\begin{aligned}
P_b(S)&\ge P_b(R_v)+w(v)+(2-d)b-5,
\\ D_j(R_v)&=D_j(S)+2w(v)-j(d+1).
\end{aligned}
```

Scores add across parts with no edges between them. In particular, if $P$ is negative but every proper induced subgraph has nonnegative score, any nonempty degree class closed under taking neighbours is the whole graph. See [definitions](TriangleEdgeBase.lean), [deletion](TriangleEdgeStep.lean) and [splitting](TriangleEdgeSplit.lean).

## Low degrees

Assume every proper induced subgraph has $P_b\ge0$. A vertex of degree at most one gives $P_b\ge b-4$ by deletion. Now suppose the minimum degree is at least two and a vertex $v$ and both its neighbours $x,y$ have degree two. Deleting the closed neighbourhood of $x$ costs at most one unit since $w(x)\ge4$. The vertex $y$ survives with degree at most one. Thus $P_b\ge b-5$.

At equality $w(x)=4$. In the remainder, $y$ must have degree one and its neighbour must also have degree one, since any extra contribution makes the inequality strict. The two deletions together remove five vertices and five edges, leaving score zero. The removed vertices had total degree at least ten, so every one had degree two and no edge crossed to the remainder.

For $b=6$ strengthen the induction to require minimum degree at least three whenever $P\le0$. Indeed, every degree-two vertex would have $w\le5$, and the preceding argument excludes two degree-two neighbours. Thus its neighbours have degrees two and three. Deletion leaves score zero, so the induction hypothesis gives minimum degree at least three there. The other neighbour of its degree-two neighbour survives and has lost an edge. Its original degree was at least four, contradicting the weight cap at the degree-two neighbour. These are the [low-degree lemmas](TriangleEdgeLow.lean).

## Excluding four-cycles for the auxiliary arguments

In this section and the next two, assume there is no four-cycle. Say that the degree-two vertices are **paired** if each has only degree-two neighbours. The [pairing lemma](TriangleEdgeSquare.lean) assumes minimum degree at least two, $w\le5$ at degree two, and the following induction condition. Deleting a degree-two vertex of weight five with its neighbours leaves minimum degree at least two and paired degree-two vertices.

To prove pairing in $S$, suppose a degree-two vertex $v$ has neighbours $x,t$ of degrees two and three. The other neighbour $y$ of $x$ survives in $R_v$ after losing an edge. Hence $y$ had degree at least three, and the cap at $x$ gives degree exactly three. In $R_x$, the vertex $t$ now has degree two. Both neighbours of $t$ besides $v$ survive in $R_x$ by the absence of triangles and four-cycles. They have degree two there by pairing. Each also survives in $R_v$ after losing an edge, so each originally had degree at least three. The only possible neighbour they lost in forming $R_x$ is $y$. This gives a four-cycle through $t$ and $y$, a contradiction.

## Maximum degree three, with no four-cycle

[Induct on the number of vertices](TriangleEdgeCubic.lean) to prove $P_5\ge0$ and, when $P_5\le0$, pairing and divisibility of $D_3$ by five. Under $P_5\le0$ the low-degree argument gives minimum degree at least two. The deletion inequality gives the weight cap at degree two, and weight five leaves $P_5(R_v)\le0$. Induction supplies the hypotheses for pairing.

If there is a degree-two vertex, the two deletions above give $P_5=0$ and decrease $D_3$ by five, as required. Otherwise the graph is cubic and $D_3=0$. A negative score would give $P_5(R_v)\le0$ after deleting any closed neighbourhood, since four vertices and nine edges disappear. But then $D_3(R_v)=6$, contradicting divisibility. In particular every nonempty cubic graph in this class has $P>0$, since $10P=13P_5+n/2$.

## Maximum degree four, with no four-cycle

[Induct simultaneously](TriangleEdgeTight.lean) to prove the following assertions.

1. $P\ge0$, with every vertex of degree four if $P=0$.
2. If $P\le1$ then the minimum degree is at least two and the degree-two vertices are paired. If any exist then $D_4=10$ and there are no degree-three vertices.

For $P\le1$ the minimum degree is at least two. Each $R_v$ contains a vertex that lost an edge, by following a two-edge path from $v$. Thus $R_v$ cannot be four-regular, and induction gives $P(R_v)\ge1$.

First suppose $P\le0$. The low-degree argument gives minimum degree at least three. At degree three we have $w\le10$. If a degree-three vertex $v$ meets a higher degree, its neighbours have degrees $3,3,4$ and $P(R_v)\le1$. There is a vertex of degree at most two in $R_v$. Otherwise the two other neighbours of a degree-three neighbour of $v$ both had degree at least four, violating the cap of ten at that neighbour.

By induction $R_v$ therefore has a degree-two vertex, $D_4(R_v)=10$ and no degree-three vertex. Exactly seven edges cross from the deleted neighbourhood into $R_v$. Their endpoints there are distinct, since there is no four-cycle. Each endpoint now has degree at most two, so $D_4(R_v)\ge14$, a contradiction.

Hence the degree-three vertices form a union of cubic components. If nonempty they have positive score by the preceding section, and their complement has nonnegative score. Thus all vertices have degree four. A negative score would imply $P(R_v)\le0$ by deletion at degree four and weight sixteen, which is impossible.

For the second assertion, $P(R_v)\ge1$ gives the cap of five at degree two. Weight five gives $P(R_v)\le1$, so induction gives pairing by the lemma. If a degree-two vertex exists, the two deletions remove five degree-two vertices with no crossing edge and leave a four-regular graph of score zero. This proves the assertion about $D_4$ and degree three.

## General triangle-free graphs

[The final induction](TriangleEdgeBound.lean) allows four-cycles. Prove $P\ge0$, minimum degree at least three when $P\le0$, and $D_3\le5$ when the maximum degree is at most three and $P\le1$. The minimum-degree assertion follows from the low-degree argument.

For the deficit assertion, the minimum degree is at least two. If all vertices have degree three then $D_3=0$. A degree-two vertex with two degree-two neighbours yields the five-vertex deletion, leaving a cubic graph of score zero, so $D_3=5$. At any other degree-two vertex, $w\ge5$. The remainder still has $P\le1$ and its $D_3$ increased by at least one. Apply induction there.

Suppose now $P<0$. At degree three we again have $w\le10$. Neighbour degrees $3,3,4$ would give $P(R_v)\le0$ and hence minimum degree at least three in $R_v$, contradicting the same cap argument as above. If any degree-three vertices exist the graph is therefore cubic by splitting. Then deletion gives $P(R_v)\le1$ but $D_3(R_v)=6$, contradicting the deficit assertion for the remainder.

The minimum degree $d$ is now at least four. At a minimum-degree vertex $w\ge d^2$, which forces $P\ge0$ if $d\ge5$. At degree four, negativity forces $w\le16$, so the degree-four vertices form a closed class. Splitting gives a four-regular graph. Each $R_v$ has $P(R_v)\le0$ and thus minimum degree at least three. A four-cycle through $v$ would leave its opposite vertex with degree at most two. This excludes all four-cycles, and the maximum-degree-four result gives the final contradiction.

The theorem `TriangleFreeIndependenceRatio.Edge.radziszowskiKreher` supplies exactly the published `RadziszowskiKreherBound`. The [verifier](THINNING.md#reproduction) checks its full statement and its use in the thinning proof.
