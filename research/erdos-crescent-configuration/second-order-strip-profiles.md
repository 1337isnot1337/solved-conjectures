# Second-order profiles in separated two-cluster crescents

**Erdős #217, issue #1188. Partial obstruction.** The [strip-cover result](two-cluster-strip-cover.md) bounds the longitudinal widths by a constant times $R^2/D$. At that scale the transverse quadratic term in the squared distance cannot be neglected. It gives two tests: propagation of fine-scale atoms, and a forced equality for a cloud splitting into two pieces at this scale.

## The normalized cross distance

Let the coordinates be longitudinal and transverse. Consider one strip of each cluster, centered longitudinally at $s$ and $t$ respectively, measured relative to that cluster's center. Set $D'=D+t-s$, with $D$ the distance between the cluster centers and $R$ the sum of the cluster radii. Write each point in its strip in terms of local coordinates $(X,Y)$, where its longitudinal deviation from the strip center is $(R^2/D)X$, and its transverse coordinate relative to the cluster center is $RY$. For points $a,b$ in the two strips,
```math
\frac{|b-a|^2-(D')^2}{R^2}
=2(D'/D)(X_b-X_a)+(Y_b-Y_a)^2
 +(R/D)^2(X_b-X_a)^2.
```
Assume $R/D\to0$ and bounded profile coordinates $(X,Y)$ in both strips. Since $|s|,|t|=O(R)$, the right hand side differs uniformly by a term tending to zero from
```math
F(a,b)=2(X_b-X_a)+(Y_b-Y_a)^2.
```
The same formula applies with separate values of $t$ for different strips; a comparison of distances to two such strips must use their different constants $(D')^2$ if comparing them to each other.

## Two fine-scale atoms force a finite opposite profile

Suppose the ambient set has $n$ points, at most $n-1$ distinct distances, and no four concyclic points. Suppose the common weak limit of the normalized profiles in one strip of $B$ contains atoms at $(X_1,Y_1)$ and $(X_2,Y_2)$, with $Y_1\ne Y_2$. Assume the strip has a positive limiting fraction of all vertices. Let $p_i>0$ be the mass of the $`i`$th atom **relative to the whole set** (the conditional atom mass times the strip's limiting fraction).

Then in any fixed opposite strip of $A$ of positive limiting size, every simultaneous weak limit of the profile measure has finite support, of cardinality at most
```math
\left\lfloor\frac{3}{p_1}\right\rfloor
\left\lfloor\frac{3}{p_2}\right\rfloor .
```

To prove it, fix atom $i$ and define the scalar function on the opposite profile
```math
G_i(X,Y)=Y^2-2Y_iY-2X.
```
Given distinct points in the support of the limiting distribution of $G_i$, take finitely many of them with disjoint, separated neighborhoods. For every sufficiently large size each neighborhood contains the value at an actual anchor in the opposite strip, by weak convergence. Take the points of $B$ in a small open neighborhood of atom $i$; their number has lower limiting fraction at least $p_i$. For each anchor the normalized distances to those points lie arbitrarily close to its $G_i$ value plus the constant $2X_i+Y_i^2$. This uses the uniform approximation and uniform continuity in the compact profile domains. Choose the neighborhoods so that these ranges are disjoint across the anchors. Each anchor sees at least a third as many exact lengths as points in the atom neighborhood. Since the total palette has at most $n-1$ lengths, the number of chosen support points is at most $3/p_i$, by passing to the limit. Thus each push-forward has at most the displayed factor of support points. The support of the profile measure lies in the inverse image of the product of the two finite supports. The two scalar values determine $Y$ uniquely by subtraction, since $Y_1\ne Y_2$, and then determine $X$. This proves the product bound.

In particular this is a genuine second-scale propagation, not just a first-order strip cover. It requires two atoms at different heights. A measure supported on a diffuse curve inside the strip need not have even one such atom.

## Forced equality when one cluster splits into two clouds

Suppose $A$ and all of $B$ are each contained in one strip of the indicated width, with common choices of $s,t$. Partition $B=B_1\cup B_2$. Assume all of $A$, all of $B_1$, and all of $B_2$ converge uniformly in their normalized profiles to $P_0,P_1,P_2$ respectively. Suppose $P_1,P_2$ have different $Y$ coordinates. Then a sequence of crescent configurations must satisfy
```math
F(P_0,P_1)=F(P_0,P_2).
```

Indeed, within each of the three clouds all lengths are $o(R)$. Edges between the two clouds of $B$ have lengths asymptotic to $R|Y_1-Y_2|$, so these cannot share a length with edges inside any cloud or edges to $A$, which have length asymptotic to $D$. If the two $F$ values differ, the common second-order transformed cross distances from $A$ to the two clouds of $B$ eventually lie in disjoint ranges. All three cross pairs then have exclusive distance bands, exactly the hypothesis of the [three-block obstruction](three-band-certificate.md) for $n\ge10000$. This is a contradiction. Equivalently, the two limiting child profiles must lie on the same level of the parabola $2X+(Y-Y_0)^2$.

There is also a version for empirical weak convergence rather than uniform convergence. Assume the limiting profile measure of $A$ is supported just at $P_0$, and that of $B$ just at $P_1,P_2$, with all three limiting fractions relative to the whole set strictly greater than $1/5000$. Keep all but $o(n)$ points in shrinking neighborhoods of those profiles. The preceding separation applies among those good points if the two $F$ values differ. Assign the remaining points to the blocks arbitrarily, respecting their coarse side. Then in each distance class at most one type has good-good edges. The number of minority edges in that class is no greater than the number of edges with a removed endpoint: its most common type has size at least the number of good-good edges. Thus the total minority count is $o(n^2)$, contrary to the [robust three-block mixing bound](three-block-minority.md). The same limiting equality follows.

I checked the exact expansion and two-functional inversion on 1,000 rational examples.

## Gap

Finite support at the first scale does not imply uniform concentration or two distinct atoms at the second scale. And the forced parabola-level coincidence is possible algebraically. Neither result proves that arbitrary large crescents have the stated two-cluster structure, let alone excludes every such structure. The full [Erdős #217](https://www.erdosproblems.com/217) remains open.
