# A subcubic third moment for translations

This is a reduction for [Erdős #660](README.md). Let $P$ be a set of $n$ points in convex position in $\mathbb R^3$. Let $H$ be a real symmetric matrix with three distinct eigenvalues, and let $J$ count the nonzero displacement labels $\mathcal Q(w)=(|w|^2,w^{\mathsf T}Hw)$. Fix $\varepsilon\gt 0$ and suppose $J\le (1-\varepsilon)n/2$. Write $r(v)=|S_v|$ for $`S_v=\{p\in P:p+v\in P\}`$. Then
```math
\sum_{v\ne 0}r(v)^3=O_\varepsilon(n^{8/3}),\qquad
\sum_{v\ne 0}r(v)^2=O_\varepsilon(n^{7/3}).
```
Thus nonzero translations account for $o(n^3)$ pairs of triangles in the [triangle class reduction](two-forms-no-four-coplanar.md#count-triangles-with-exactly-two-zero-edges-separately). A fixed deficit with a common triaxial form would require a cubic contribution from central inversions.

## Scalar layers and ordinary label pairs

For either of the two scalar orientations, write $A,B$ for the vertices in two different parallel layers. Their cross displacements have at most $2J$ distinct vectors. Indeed, for $F(w)=w^{\mathsf T}(H-\lambda_2I)w=\ell_1(w)\ell_2(w)$, one factor is fixed and nonzero on cross displacements, and the joint label fixes the other. The remaining line meets a fixed Euclidean sphere at at most two vectors.

Each nonzero difference within a planar convex-position set occurs at most twice, by the [projection of an overlap](two-form-translation-overlaps.md#projection-of-an-overlap-and-bounds-on-its-scalar-slices). Thus if $r_{A-B}(w)$ counts its representations as a difference from $A$ to $B$,
```math
\sum_w r_{A-B}(w)^2
=\sum_d r_{A-A}(d)r_{B-B}(d)
\le |A||B|+2\min(|A|^2,|B|^2)\le 3|A||B|.
```
Cauchy–Schwarz gives $|A-B|\ge |A||B|/3$, so $|A||B|\le 6J$. In particular the second largest layer in either scalar orientation has $O(\sqrt J)$ vertices. In any nonscalar orientation, a joint label fixes two squared coordinates in an orthonormal eigenbasis of the planar compression of $H$. It allows at most four displacements within that direction plane and each occurs at most twice in a layer. Thus every nonscalar layer also has $O(\sqrt J)$ vertices.

Remove one largest layer per scalar orientation and call the remaining set $P_0$. Each removed layer has at most $J+1$ vertices by the [layer bound](two-forms-no-four-coplanar.md#refine-the-contribution-from-scalar-planes). Thus $|P_0|\ge\varepsilon n-2$. Call a joint label $(s,t)$ ordinary if $s\gt0$ and $t/s$ is different from all three eigenvalues of $H$. From any $a\in P$, at most $O(\sqrt J+1)$ vertices $q\in P_0$ give nonordinary $\mathcal Q(a-q)$. At the middle eigenvalue, they belong to the two scalar layers through $a$, and at either extreme eigenvalue they are on an eigenaxis line through $a$. Convex position bounds each such line by two vertices.

Fix any nonzero noneigenaxis $v$. For each $p\in S_v$ there are $\Omega_\varepsilon(n)$ choices of $q\in P_0$ for which $\mathcal Q(p-q)$ and $\mathcal Q(p+v-q)$ are both ordinary, once $n$ is sufficiently large. The [shifted-label incidence bound](two-form-translation-overlaps.md#incidences-between-an-original-and-a-shifted-label) puts all resulting $w=p-q$ into $O(J^{4/3})$ possible vectors. If $m_v(w)$ counts all representations $w=p-q$ with $p\in S_v$ and $q\in P$, Cauchy–Schwarz on the ordinary representations gives
```math
\sum_w m_v(w)^2\gg_\varepsilon n^{2/3}r(v)^2.
```

## Recover the same moment from opposite sides of repeated differences

For every $v\ne0$, counting pairs of representations of $w$ gives
```math
\sum_w m_v(w)^2-nr(v)=\sum_{d\ne0}r(d)r_{S_v-S_v}(d).
```
For fixed $d\ne0$, a contribution to $r_{S_v-S_v}(d)$ comes from $p,p+d$ with both $p,p+d$ in $S_v$. This is equivalent to $p,p+v$ both belonging to $S_d$. Summing over $v\ne0$ therefore counts the $r(d)(r(d)-1)$ ordered pairs of distinct points in $S_d$. Consequently
```math
\sum_{v\ne0}\left(\sum_w m_v(w)^2-nr(v)\right)
=\sum_{d\ne0}r(d)^2(r(d)-1)\le E,
\qquad E=\sum_{d\ne0}r(d)^3.
```
All summands on the left are nonnegative. For noneigenaxis $v$ with $r(v)\ge A_\varepsilon n^{1/3}$, a sufficiently large fixed $A_\varepsilon$ makes the diagonal term $nr(v)$ at most half the Cauchy–Schwarz lower bound. Hence the sum of $r(v)^2$ over these shifts is $O_\varepsilon(n^{-2/3}E)$. The [individual overlap bound](two-form-translation-overlaps.md) gives $r(v)=O(n^{5/9})$ for noneigenaxis shifts, so these large shifts contribute $O_\varepsilon(n^{-1/9}E)$ to $E$ itself. The light shifts contribute at most $A_\varepsilon^2 n^{2/3}\sum_v r(v)=O_\varepsilon(n^{8/3})$. The eigenaxis cube sum is $O(n^{5/2})$ by the same overlap bound. Absorbing $O_\varepsilon(n^{-1/9}E)$ for sufficiently large $n$ proves the third moment bound. The second follows by Cauchy–Schwarz using $\sum_v r(v)=n^2$.

For example, if $`r_+(t)=|\{p\in P:t-p\in P\}|`$, the identity $\sum_t r_+(t)^2=\sum_v r(v)^2$ shows that inversion parameters matching at most $n^{2/3}/\log n$ vertices contribute $O_\varepsilon(n^3/\log n)$ to their cube sum. The remaining gap is the contribution from larger central inversions and the lack of a common second form for unrestricted Euclidean distance data.
