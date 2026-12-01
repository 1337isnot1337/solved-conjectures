# Parity bounds for correlated nearest centers

Let $C$ be any nonempty set of even centers in $Q_n$, and let $f(x)=d(x,C)$ and $M(x)$ be the distance and the nearest-center list at $x$. A direction toward a nearest center is one where its bit differs from the center. We count the capacity of rules that retain directions toward one nearest center at most vertices and use the union of directions toward all nearest centers at eligible ties. The bounds apply to arbitrary dependence between the centers. They hold before imposing square avoidance on the retained edges.

- If every vertex has at most two nearest centers, the full union on the even side has density at most $1/2+O(n^{-1/2})$. If no two centers are antipodal, its density is exactly one half.
- Fix an integer $s\ge2$. Allow the full union on the even side at vertices with exactly $s$ nearest centers, provided the centers vary on at most $sn/(s^2+s-1)$ coordinates. Use directions toward only one center elsewhere. The density is at most $1/2+1/(2(n-1))$ when $n\ge2$. For two centers the separation cutoff is $2n/5$.
- If the number of centers is subexponential in $n$, the unrestricted full union on the even side has density at most $1/2+o(1)$, with no bound on the nearest-list sizes.

The first two claims address correlated centers and ties in the [nearest-center construction](nearest-center-ties.md). These claims do not give a linear-state representation or a nearest-center representation of arbitrary square-free cube subgraphs.

## Crossing edges and parity

Adjacent vertices have $f$ values differing by one, because $f$ is 1-Lipschitz and all centers have the same parity. Orient each edge from its higher endpoint to its lower endpoint. For a coordinate $i$ at a vertex $y$, write $S_i(y)$ for the nearest centers whose bit differs from $y_i$. If this set is nonempty, the neighbor in direction $i$ is lower and its nearest-center list is exactly $S_i(y)$. Indeed, its distance to these centers decreases by one. Distances to all nonnearest centers at $y$ exceed $f(y)$ by at least two, so those centers cannot attain the lower distance.

Fix a priority order and assign every vertex to its first nearest center. A downward edge stays within its assigned cell exactly when its direction is toward the higher endpoint's assigned center. In that case the lower list still contains that center and is a subset of the higher list. The first center therefore remains the first. Conversely, if the assigned center is the same, the direction must be toward it to decrease its distance.

Thus exactly $f(y)$ internal edges run down from $y$. The number of downward crossing edges at $y$ is
```math
g(y)=\#\{i:S_i(y)\ne\varnothing\}-f(y)
=\sum_{i:S_i(y)\ne\varnothing}\left(1-\frac{\lvert S_i(y)\rvert}{\lvert M(y)\rvert}\right).
```
The last equality holds because all centers in $M(y)$ are distance $f(y)$ from $y$. In particular $g(y)$ does not depend on the priority order. Define $I_e,I_o$ to count the internal edges whose high endpoint is even or odd, and $B_e,B_o$ for the corresponding crossing edges. Write $E=n2^{n-1}$ for the total edge count. Then
```math
I_e+I_o+B_e+B_o=E,\qquad (n-1)(I_e-I_o)=B_e-B_o.
```
For the second identity let $\chi$ be the parity sign, positive at even vertices. An edge with high endpoint $y$ contributes $\chi(y)$ to the sum over edges of $\chi(x)f(x)+\chi(y)f(y)$. The left-hand sum is $n\sum_y\chi(y) f(y)=n(I_e-I_o)$. The contributions split between internal and crossing edges as on the right.

## Nearest lists of size at most two

For a pair $S$ of centers let $D$ be its difference set. On the vertices with exactly this nearest list we have $g=\lvert D\rvert/2$. Fix the bits in $D$. Flipping an exterior coordinate toward both centers keeps exactly the same list. Flipping away keeps both centers nearest, because a previously nonnearest center can at best catch up. Under the global bound of two nearest centers it cannot join the list. Thus all exterior flips preserve the region with nearest list $S$. If the exterior is nonempty, the region contributes zero to $B_e-B_o$ by pairing opposite parities.

An antipodal nearest pair can tie only at distance $n/2$. If there is any other antipodal pair of centers, at least one of that pair is at distance at most $n/2$, so the first pair cannot be the exact nearest list. Consequently the unbalanced contribution is at most $(n/2)\binom{n}{n/2}$, interpreted as zero if there is no antipodal pair. The full union on the even side has $I_e+B_e$ edges. The displayed identities now give $(I_e+B_e)-E/2=n(B_e-B_o)/(2(n-1))$, and the central binomial coefficient bound proves the first claim.

In fact, the global bound of two nearest centers forces at most two centers in the whole family. To see this, if there are at least three centers choose a triple minimizing its largest mutual distance $L$ and then its sum of mutual distances. In each coordinate where the triple is nonconstant, one center is the minority. Let $a,b,c$ be the three sizes of these minority classes. They have a common parity since all three pair distances are even. Starting from the coordinatewise majority vector, flip $(a-t)/2$, $(b-t)/2$, $(c-t)/2$ bits in the respective classes, where $t=\min(a,b,c)$. The resulting vertex is at distance $(a+b+c-t)/2=L/2$ from all three centers. If a fourth center were closer to that vertex, it would be at distance strictly less than $L$ from each member of the triple. If an original pair has distance less than $L$, replacing the third center reduces the largest mutual distance. If all pairs have distance $L$, the replacement reduces the sum. Both contradict the choice. Thus the three are nearest centers together.

## Ties of a fixed size and bounded separation

The eligible lists $S$ have size $s$ and vary on a coordinate set $D$ of size $d\le sn/(s^2+s-1)$. For a fixed eligible list and a fixed setting of the bits in $D$, let $T$ be the set of vertices in the exterior subcube with exact list $S$. Wherever $T$ is nonempty, the number $k$ of mismatches inside $D$ is the same for each center of $S$. On that section $g=d-k$, because the union covers all directions in $D$ and the common mismatches outside it. Each coordinate in $D$ disagrees with at least one center, so $k\ge d/s$ and $g\le (1-1/s)d$.

Multiply the parity sum over $T$ by the exterior cube dimension $n-d$. In the resulting sum over exterior edges, terms cancel for edges with both ends in $T$, leaving one term of absolute value one for each exterior boundary edge. Therefore the absolute parity imbalance weighted by $g$ on this section is bounded by the number of exterior boundary edges times
```math
\frac{g}{n-d}\le\frac{(1-1/s)d}{n-d}\le\frac1{s+1}.
```

At such a boundary edge, the exterior flip must go away from all centers in $S$, because flipping toward all of them keeps exactly the same nearest list. The outside vertex $y$ is one unit higher and its list strictly contains $S$. By the characterization of downhill lists, $S_i(y)=S$ in that direction $i$. At $y$ the same direction contributes $1-s/\lvert M(y)\rvert\ge1/(s+1)$ to $g(y)$. Each direction at each $y$ accounts for at most one such boundary edge, and $y$ has a larger list than the eligible size. Thus we can pay the parity discrepancy of every eligible section from crossing edges whose high endpoints are ineligible.

Write $D_e,D_o$ for the counts of downward crossing edges at eligible even and odd vertices, and $B'$ for the number of downward crossing edges at all ineligible vertices. The disjoint charge proves $\lvert D_e-D_o\rvert\le B'$. An admissible rule has at most $I_e+D_e$ edges. Since $E=I_e+I_o+D_e+D_o+B'$, we get
```math
I_e+D_e-\frac E2
=\frac{I_e-I_o+D_e-D_o-B'}2
\le\frac{I_e-I_o}2
\le\frac{E}{2(n-1)}.
```
This proves the second claim.

## Subexponential center families

For uniform $x$ on the entire cube, $n-2d(x,c)$ is a sum of independent uniform signs for each fixed $c$. The exponential moment bound for such a sum and a union bound over centers give $\mathbb E\max_{c\in C}(n-2d(x,c))\le\sqrt{2n\log\lvert C\rvert}$. Thus the total crossing count $B_e+B_o=E-\sum_x f(x)$ is at most $2^n\sqrt{n\log\lvert C\rvert/2}$. From the parity identity, the density of the even full union is at most
```math
\frac12+\frac{n}{n-1}\sqrt{\frac{\log\lvert C\rvert}{2n}}.
```
This establishes the last claim. In particular, a positive excess from the union construction would require exponentially many centers and, for an exactly-two modification, eligible center separations beyond $2n/5$.

## Limit of the boundary charge

The cutoff reflects a pointwise limitation. At a vertex with three nearest centers, consider a configuration where each of the three two-center mismatch patterns occupies a fraction $t$ of the coordinates and the remaining coordinates match all centers. Then the pair separations are $2tn$, and the total crossing contribution at the vertex is $tn$. The sum of the three exterior boundary charges, if all are used, is $3t^2n/(1-2t)$. It exceeds $tn$ for $t\gt1/5$. This is only an obstruction to this absolute-value charge. It leaves open whether signed cancellation between larger lists can control more distant pairs.
