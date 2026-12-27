# Individual and simultaneous exchanges in a strong orientation

This note concerns Tutte's conjecture in <https://github.com/1337isnot1337/solved-conjectures/issues/375>. The goal is a nowhere-zero 3-flow on every loopless 4-edge-connected multigraph. We study one approach in the 5-regular case, with a prescribed perfect matching $M$. We assume its complement $H$ is 4-edge-connected. This extra hypothesis is not automatic.

Write $d(X)$ for the size of a cut of $H$, and $i_D(X),o_D(X)$ for the numbers of edges entering and leaving $X$ in an orientation $D$. Suppose every outdegree in $D$ is odd. The vertices of outdegree three form a set $P$ and those of outdegree one form a set $N$ of the same size. Then

```math
s(X)=|P\cap X|-|N\cap X|,
\qquad o_D(X)=d(X)/2+s(X),
\qquad i_D(X)=d(X)/2-s(X).
```

A set $P$ is feasible if an orientation of this kind exists. If each edge of $M$ goes between $P,N$, direct these edges from $P$ to $N$. This gives divergence three or minus three everywhere, hence a nowhere-zero 3-flow. The converse holds if the matching edges are required to have the majority direction at each end.

A strongly connected odd orientation exists initially. In fact every partition into $t\ge2$ nonempty classes has at least $2t$ crossing edges. The Frank–Király orientation theorem needs at least $2t-1$ and the parity condition $|V(H)|+|E(H)|$ even. Take every vertex in their prescribed set. See <https://infoscience.epfl.ch/entities/publication/fd74e48d-7530-4ee2-8d0f-f767ebb26910> and Theorem 1.36 at <https://www.laszlovegh.eu/papers/vegh-thesis.pdf#page=27>.

## A matching of exchanges

Write $x\Rightarrow y$ when there are two edge-disjoint directed paths from $x$ to $y$, including $x\Rightarrow x$ by convention. This relation is transitive by the cut criterion for directed paths. For $p\in P,q\in N$, exchanging their signs is feasible exactly when $p\Rightarrow q$. Indeed two paths may be reversed, and conversely the exchange subtracts two from the out-cut of every set containing $p$ and avoiding $q$.

**Theorem.** Suppose $D$ is strongly connected.

1. In the bipartite graph of possible exchanges, every nonempty proper subset $R$ of $P$ has strictly more than $|R|$ neighbours in $N$. The full set $P$ has all of $N$ as neighbours.
2. For every other feasible $P'$, even if its orientation is not strong, one can match $P\setminus P'$ onto $P'\setminus P$ by possible exchanges. Each exchange here is tested in the original orientation.

Call $X$ closed if $x\in X$ and $x\Rightarrow y$ imply $y\in X$. We first show that every nonempty proper closed $X$ is a disjoint union of terms, each the complement of a disjoint union of sets of in-cut one.

For each $x\in X$ take the intersection of out-cut-one sets containing $x$, one excluding each vertex outside $X$. These exist by the cut criterion and strong connectivity. The union of the intersections is exactly $X$. In a single intersection, whenever two sets have proper union replace them by their intersection. Its out-cut has size one by submodularity, since the union and intersection each have out-cut at least one. When this stops, the complements are disjoint sets of in-cut one.

Now merge any two intersecting terms by union. The complement of the merged term is the disjoint union of the nonempty pairwise intersections of the two families of complementary sets. Each such intersection has in-cut one, since the original two sets have proper union, missing the intersection of the terms. This proves the claimed form.

Each in-cut-one set $Y$ has $s(Y)=d(Y)/2-1\ge1$. Moreover $|P'\cap Y|\le |P\cap Y|$, since an increase by one would make the new in-cut negative. Taking disjoint unions and complements as above shows that every nonempty proper closed $X$ satisfies

```math
s(X)<0,\qquad |P'\cap X|\ge |P\cap X|.
```

For part 1 take the set of all vertices reached by $\Rightarrow$ from $R$. It is closed. If it is proper, it has more negatives than positives, and contains $R$. If it is the whole graph the claim is immediate. For part 2 take the same closure of a subset $R$ of $P\setminus P'$. It has at least as many elements of $P'\setminus P$ as of $P\setminus P'$, including in the case of the whole graph. Hall's theorem applies.

If a vertex $p$ reaches every vertex of $H$ by ordinary directed paths, reversing two edge-disjoint paths from $p$ to $q$ leaves $q$ able to reach every vertex. Every nonempty set avoiding $q$ had positive in-cut if it avoided $p$, and gains two if it contains $p$. This observation alone need not let us start the next exchange from the partner of $q$.

## Why the shortest sequence can fail

A defect of $M$ is an edge with both ends in the same class. The numbers of positive and negative defects agree. When they are nonzero, there is a sequence from a positive defect to a negative defect, alternating between possible exchanges $p\Rightarrow q$ and mixed edges of $M$ from $q$ to its partner. To see this take a perfect matching of possible exchanges by part 1, and follow it alternately with $M$ from a positive defect. In the union of the two matchings, with parallel copies allowed, the component is a cycle. One must encounter a negative defect before returning.

Take $H$ to be a doubled cycle on the integers from $0$ through $19$ in cyclic order. Direct one copy cyclically and the other from even to odd. This gives a strongly connected odd orientation of a 4-edge-connected graph. Let $M$ consist of

```math
(0,4),(11,17),(1,18),(19,2),(3,6),
(5,8),(7,10),(9,12),(13,16),(15,14).
```

The only possible exchanges are between consecutive vertices. A positive vertex has a path along the directed cycle and a second path along the other copy of an incident edge to each neighbour. The set consisting of that vertex and its two neighbours has out-cut one and excludes all other negatives.

The positive defect has exchange neighbours $19,1,3,5$, with partners $2,18,6,8$. The negative defect has exchange neighbours $10,12,16,18$. Thus the unique shortest sequence uses $0\Rightarrow1$ and $18\Rightarrow17$, joined by the matching edge $(1,18)$. These two exchanges cannot be made simultaneously. The set of vertices $18,19,0$ has out-cut three and the exchanges would decrease it by four.

A doubled even cycle does admit a feasible bisection separating the ends of every pair in an arbitrary prescribed matching. Pair consecutive vertices in a perfect matching $L$ of the underlying cycle. Give opposite signs along the alternating cycles of $L\cup M$. Each proper interval of the original cycle has absolute sign excess at most two, since at most two pairs of $L$ are cut. The same bound summed over the interval components of any set $X$ gives $|s(X)|\le d(X)/2$. These are precisely the cut conditions for feasibility, by assigning edges to outdegree slots at their tails. This example shows a limitation of the exchange argument and leaves the general existence question open.
