# A nonsimilarity must change a positive fraction of a crescent's distances

Partial work for [Erdős #217](https://www.erdosproblems.com/217), tracked in [issue #1188](https://github.com/1337isnot1337/solved-conjectures/issues/1188). The [affine](affine-rigidity.md) and [Möbius](mobius-rigidity.md) notes rule out specific types of transformations. This note instead limits the possible behavior of an *arbitrary* alternative realization or first-order deformation. No regularity, affine assumption, or Möbius assumption is imposed.

**Proposition.** Let $P$ be a planar crescent with $n\ge48$. If a labeled planar array $Q$ respects every original equal-length class of $P$ and is not similar to $P$, then, for any fixed scale $a>0$, more than $n^2/20$ unordered pairs of $Q$ have distances different from $a$ times their corresponding distances in $P$. Likewise, if an infinitesimal velocity preserves the equality pattern to first order but is not an infinitesimal similarity, then for every real $b$ more than $n^2/20$ pairs have half the derivative of squared distance different from $b$ times their original squared distance. In particular, in either case more than $n/20$ length classes must deviate from the proposed common scale or scaling rate.

## Matching graph and large agreeing clusters

In the finite case, first divide $Q$ by $a$. Call a pair good if its squared length now matches that of $P$, and bad otherwise. In the infinitesimal case subtract the velocity field $b p_i$ from the velocity at each $p_i$. Call a pair good if its resulting first squared-distance derivative is zero, and bad otherwise. In both cases the bad edges are entire original length classes, not individual edges chosen from those classes.

An agreeing cluster is a subset on which the scaled $Q$ equals $P$ after one common isometry, or on which the residual velocity agrees with one common infinitesimal Euclidean motion. For a specified agreement, enlarge the cluster by adding any vertex having three good edges into it. This is valid in the finite case because squared-distance differences to the three noncollinear neighbors determine that vertex uniquely. In the first-order case only two neighbors are needed: after subtracting the common Euclidean velocity, the new velocity is orthogonal to two independent directions, hence zero. A good triangle seeds an agreeing cluster. In the finite case this follows by congruence of the triangles; infinitesimally subtract a translation and rotation to kill the motion at the first two vertices, then the two directions to the third vertex force its residual velocity to vanish.

Suppose a maximal agreeing cluster for the chosen alignment has $s$ vertices and its complement has $t=n-s>0$. Each outside vertex has at least $s-2$ bad edges into the cluster. Since a bad class has no edge within the cluster, its edges are incident to the $t$ outside vertices. The no-four-concyclic condition gives maximum degree three within each class. Therefore a bad class has multiplicity at most $3t$. Crucially, multiplicities in a crescent are distinct, so the total number of bad edges is at most $3t(3t+1)/2$ even when $3t$ exceeds the maximum rank. Comparing the two bounds yields
~~~math
 t(s-2)\le |E_{\mathrm{bad}}|\le 3t(3t+1)/2,
 \qquad t\ge(2n-7)/11 .
~~~
This also proves directly that agreement on more than $(9n+7)/11$ vertices forces agreement everywhere, regardless of how the initial subset was found.

## Sparse bad edges would force a large agreeing cluster

Suppose the number of bad edges is at most $n^2/20$. At most $3n/5$ vertices have bad degree greater than $n/6$, by summing the bad degrees. The remaining pool has size at least $2n/5$. Greedily choose a good triangle in this pool: selecting the third vertex excludes at most $2(n/6+1)<2n/5$ vertices for $n\ge48$. This produces a fixed alignment. The three anchors and their common good neighbors comprise at least $n/2$ vertices because the union of their three bad neighborhoods has size at most $n/2$. They form an agreeing cluster.

Enlarge within that alignment as before. If the complement is nonempty, the first part gives $t\ge(2n-7)/11\ge n/6$. Since $s\ge n/2$, the number of bad edges across this cut is at least
~~~math
 t(s-2)\ge (n/6)(n/2-2)> n^2/20,
~~~
a contradiction. Thus the entire array agrees in the chosen alignment. Each length class has at most $n-1$ edges, giving the asserted count of deviating classes.

[Standard trilateration and infinitesimal rigidity](https://doi.org/10.1007/s00454-023-00605-x) give the local attachment step. The additional input here is the rank-histogram bound on all bad classes incident to an agreeing cluster's complement. This is a support bound, not a bound on the numerical magnitude of a deformation. It does not show that a hypothetical crescent admits a deformation, or exclude ones with changes spread through enough classes.
