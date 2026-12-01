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

## Inversions below and above the intermediate scale

Write $`R_t=\{p\in P:t-p\in P\}`$ and $r_+(t)=|R_t|$. The identity $\sum_t r_+(t)^2=\sum_v r(v)^2$ shows that inversion parameters matching at most $n^{2/3}/\log n$ vertices contribute $O_\varepsilon(n^3/\log n)$ to their cube sum.

For the upper range, let $T$ be any family of parameters with $k\le r_+(t)\lt 2k$ for all $t\in T$, and put $L=|T|$. If $t,u$ are different and $p\in R_t\cap R_u$, then $t-p,u-p\in P$ differ by $u-t$. The map $p\mapsto t-p$ is injective, so $|R_t\cap R_u|\le r(u-t)$. For noneigenaxis differences this is $O(n^{5/9})$. Along any line of possible parameters $u$, the sum of $r_+(u)$ is at most $2n$. For each $p\in P$, the possible partners $u-p$ are on one line and at most two of them can be vertices. Thus for each $t\in T$ there are at most $6n/k$ elements of $T$ distinct from $t$ along the three eigenaxis lines through $t$. For these pairs use $r(u-t)=O(n^{3/4})$ from the [eigenaxis overlap bound](two-form-translation-overlaps.md#eigenaxis-shifts).

Counting intersecting pairs by their common point and applying Cauchy–Schwarz gives
```math
\frac{L^2k^2}{n}\le\sum_{t,u\in T}|R_t\cap R_u|
=O\bigl(Lk+L^2 n^{5/9}+L n^{7/4}/k\bigr).
```
If $k\ge B n^{7/9}$ for a sufficiently large absolute $B$, the term $L^2n^{5/9}$ can be absorbed on the left. For a nonempty $T$, multiplying the resulting inequality by $nk/L$ gives $L k^3=O(nk^2+n^{11/4})$. Summing over dyadic levels proves that inversion occupancies in the range from $B n^{7/9}$ to $s$ contribute $O(ns^2+n^{11/4}\log n)$ to the cube sum. This also holds for an arbitrary subfamily with maximum occupancy $s$, so the high range contributes $o(n^3)$ whenever the largest retained overlap is $o(n)$.

## Return the global moment bound to a single shift

Under the same fixed-deficit hypothesis, every noneigenaxis shift satisfies the sharper bound $r(v)=O_\varepsilon(n^{1/3})$. Fix such a shift and set $h=r(v)$. In the identity for $\sum_w m_v(w)^2$, split the nonzero differences $d$ within $S_v$ into the light, heavy and eigenaxis groups used to bound $E$. The light group contributes at most $A_\varepsilon n^{1/3}h(h-1)$ because the total number of internal ordered nonzero differences is $h(h-1)$.

In the heavy noneigenaxis group, the second moment of $r(d)$ is $O_\varepsilon(n^{-2/3}E)=O_\varepsilon(n^2)$. By injectivity of the projection of $S_v$ to planar convex position, each nonzero internal displacement occurs at most twice. Consequently
```math
\sum_{d\ne0} r_{S_v-S_v}(d)^2\le 2h(h-1).
```
Cauchy–Schwarz bounds the heavy noneigenaxis contribution to $\sum_{d\ne0}r(d)r_{S_v-S_v}(d)$ by $O_\varepsilon(nh)$. In the eigenaxis group, there are at most $3h$ ordered pair representations inside $S_v$. Each point has at most one companion along each eigenaxis by convex position. Using $r(d)\le n$ bounds this last contribution by $3nh$. Including the diagonal term $nh$ and using the ordinary shifted-label lower bound gives
```math
c_\varepsilon n^{2/3}h^2\le A_\varepsilon n^{1/3}h^2+C_\varepsilon nh.
```
For sufficiently large $n$, absorb the quadratic term on the right, then divide by $h$ when positive. This proves the $O_\varepsilon(n^{1/3})$ bound.

Use this bound in the intersection estimate for the inversion sets $R_t$. The middle term becomes $O_\varepsilon(L^2n^{1/3})$, which can be absorbed for $k\ge B_\varepsilon n^{2/3}$. The eigenaxis term is unchanged. Hence occupancies in the range from $B_\varepsilon n^{2/3}$ to $s$ contribute $O_\varepsilon(ns^2+n^{11/4}\log n)$ to their cube sum, for any retained subfamily with maximum occupancy $s$.

In particular, for a fixed joint deficit there are positive constants $a_\varepsilon,b_\varepsilon,B_\varepsilon$ such that either some inversion matches at least $a_\varepsilon n$ vertices or at least $b_\varepsilon n$ distinct inversions each match between $a_\varepsilon n^{2/3}$ and $B_\varepsilon n^{2/3}$ vertices. Indeed the triangle argument requires a cube sum $\Omega_\varepsilon(n^3)$ for the inversion parameters. Occupancies below $a_\varepsilon n^{2/3}$ contribute only $O_\varepsilon(a_\varepsilon n^3)$ by the second moment. In the absence of a macroscopic inversion the upper tail contributes only $O_\varepsilon(a_\varepsilon^2 n^3+n^{11/4}\log n)$. Take $a_\varepsilon$ small enough that these contributions leave a cubic sum in the middle band. Each parameter in the band contributes at most $B_\varepsilon^3n^2$, giving the asserted number of parameters. The unrestricted Euclidean-distance conjecture also lacks the common second form used in this argument.

## Consequences of the intermediate inversion alternative

Suppose $T$ is a family of $\Omega_\varepsilon(n)$ inversion parameters with $r_+(t)$ between fixed positive multiples of $n^{2/3}$. Its size is also $O_\varepsilon(n)$ by the inversion second moment. There are $\Omega_\varepsilon(n^{7/3})$ occurrences of ordered pairs of distinct vertices within the sets $R_t$ for $t\in T$. For each nonzero displacement $d$, at most $r(d)^2$ of these occurrences can have displacement $d$: from $p,p+d\in R_t$ recover $p,t$ from $p,t-p-d\in S_d$. Displacements in a fixed nonscalar direction plane together account for at most $O_\varepsilon(n^{11/6})$ of these occurrences when they are off the eigenaxes. Indeed the total of their multiplicities $r(d)$ is at most $n$ times the maximum parallel layer occupancy $O(\sqrt n)$, and their maximum multiplicity is $O_\varepsilon(n^{1/3})$. The eigenaxis displacements together have first moment $O(n)$ and second moment $O_\varepsilon(n^{3/2})$ by the [eigenaxis refinement](two-form-macroscopic-inversion.md#a-shifted-label-pair-on-an-eigenaxis).

Discard the three coordinate planes in an eigenbasis of $H$, each a nonscalar direction plane. The displacements with $r(d)\le c n^{1/3}$ account for at most $c n^{7/3}$ occurrences, by their first moment. Taking $c$ small leaves $\Omega_\varepsilon(n^{7/3})$ occurrences for displacements with all three eigenbasis coordinates nonzero and $r(d)$ between positive multiples of $n^{1/3}$. Each such direction contributes at most $O_\varepsilon(n^{2/3})$ occurrences. Thus there must be $\Omega_\varepsilon(n^{5/3})$ such displacement vectors.

For each of these vectors $v$, there are $\Omega_\varepsilon(n^{4/3})$ ordered pairs $(p,q)$ with $p\in S_v$, $q\in P_0$ and both shifted labels ordinary. All but $O_\varepsilon(n)$ of the pairs have unique $w=p-q$ among all pairs with $p\in S_v,q\in P$. To see this, the off-diagonal count $\sum_{d\ne0}r(d)r_{S_v-S_v}(d)$ is $O_\varepsilon(n^{1/3}r(v)^2+n^{1/2}r(v))=O_\varepsilon(n)$, using the maximum shift occupancies and at most $3r(v)$ internal eigenaxis pairs. Each pair with a repeated $w$ contributes at least one to that off-diagonal count. Each ordinary pair of joint labels corresponds to at most two vectors $w$, so the ordinary shifted-label incidence bound is attained in order of magnitude for all these $v$.

For every such shift the projected label curves in the [shifted-label proof](two-form-translation-overlaps.md#incidences-between-an-original-and-a-shifted-label) are the genuine quartic curves from that proof. Its conic case requires the axis perpendicular to both $v$ and $Hv$ to be an eigenaxis, which would make $v$ have a zero eigenbasis coordinate. Thus eliminating the intermediate inversion alternative via that incidence step requires ruling out near-saturation for many genuinely quartic shifts on the same palette. The usual point-curve upper bound alone allows this order of magnitude.

The center set $T$ itself has nonzero difference energy $\Omega_\varepsilon(n^{7/3})$. In fact Cauchy–Schwarz at the common vertices gives $\sum_{t,u\in T}|R_t\cap R_u|\ge (\sum_{t\in T}r_+(t))^2/n=\Omega_\varepsilon(n^{7/3})$. The diagonal contributes $O_\varepsilon(n^{5/3})$. The eigenaxis pairs contribute $O_\varepsilon(n^{11/6})$, using at most $O_\varepsilon(n^{1/3})$ centers per eigenaxis line and the $O_\varepsilon(\sqrt n)$ eigenaxis bound. Every other pair has overlap at most $O_\varepsilon(n^{1/3})$. Therefore $\Omega_\varepsilon(n^2)$ ordered parameter pairs have overlap at least $c_\varepsilon n^{1/3}$. Their differences $v$ satisfy $r(v)\ge c_\varepsilon n^{1/3}$, and at most $O_\varepsilon(n^{5/3})$ vectors satisfy that condition by the translation first moment. One more application of Cauchy–Schwarz, to the representations of these parameter differences, gives the claimed center energy.

## A further gap in the inversion range

The following earlier estimate is subsumed by the upper-tail bound in the preceding section. It records the cross-energy approach with a fourth translation moment.

Let $0\lt\eta\lt1$ be fixed. For inversions matching between $C_{\varepsilon,\eta}n^{2/3}$ and $n^{17/24}/\log n$ vertices, the sum of the numbers of ordered nonscalar triangles in their matched sets is $O(\eta n^3)+o_{\varepsilon,\eta}(n^3)$. Here $C_{\varepsilon,\eta}$ can be any sufficiently large fixed constant. The upper exponent comes from comparing different inversion sets using the shifted-label bound.

First, the translation estimates give a fourth moment bound. For light noneigenaxis shifts use $r(v)^4\le A_\varepsilon^3nr(v)$, for heavy noneigenaxis shifts use $r(v)=O(n^{5/9})$ and the bound $O_\varepsilon(n^{-2/3}E)=O_\varepsilon(n^2)$ for their second moment, and for eigenaxis shifts use $r(v)=O(n^{3/4})$ and first moment $O(n)$. These give, respectively, $O_\varepsilon(n^3)$, $O_\varepsilon(n^{28/9})$ and $O(n^{13/4})$. In particular
```math
E_4=\sum_{v\ne 0}r(v)^4=O_\varepsilon(n^{13/4}).
```

Write $`A_i=\{p\in P:\ell_i(p)=a_i\}`$ for the two largest scalar layers chosen above, and $U_t=R_t\cap P_0\cap(t-P_0)$. The set $U_t$ is invariant under $p\mapsto t-p$. If $\ell_i(t)\ne 2a_i$, then reflection maps $A_i$ to a different parallel layer, so at most $O(\sqrt n)$ vertices of $R_t$ are in $A_i$, and at most as many are mapped into $A_i$. If $\ell_i(t)=2a_i$, reflection fixes the layer and a point outside it cannot be mapped into it. Hence $|(R_t\cap P_0)\setminus U_t|=O(\sqrt n)$.

The parameters satisfying both $\ell_i(t)=2a_i$ lie on a line. Their first moment is at most $2n$, so their contribution for occupancies at most $n^{17/24}/\log n$ is $o(n^3)$. For a parameter outside this line with $|U_t|\lt\eta r_+(t)$, all but $\eta r_+(t)+O(\sqrt n)$ of its matched vertices are in at most one of the two scalar layers. If neither layer is fixed by the reflection then $r_+(t)\le\eta r_+(t)+O(\sqrt n)$ instead. In either case the number of nonscalar ordered triangles in $R_t$ is $O((\eta r_+(t)+\sqrt n)r_+(t)^2)$. The sum of these bounds is $O(\eta n^3)+O_\varepsilon(n^{17/6})$. For the cubic term, use $\sum_t r_+(t)^3\le n^3+E$: if $a(x,y)$ is the number of ordered triples in $P$ of the form $(p,p+x,p+y)$, the sum moment for inversions counts $\sum_{x,y}a(x,y)a(-x,-y)$ and the translation moment counts $\sum_{x,y}a(x,y)^2$, so the inequality is Cauchy–Schwarz. The quadratic term uses the second moment bound above.

It remains to count the parameters with $|U_t|\ge\eta r_+(t)$. In a dyadic level $[k,2k)$ of inversion occupancies, let $T$ be the set of such retained parameters and set $L=|T|$. For $t,u\in T$ with noneigenaxis difference $v=u-t$, every ordinary cross pair $p\in U_t,q\in U_u$ gives both labels $\mathcal Q(p-q)$ and $\mathcal Q(p-q+v)$. The second label is that of the reflected displacement up to sign. For each $p$, all but $O(\sqrt n)$ choices of $q$ have both labels ordinary, since both $q$ and $u-q$ range injectively over subsets of $P_0$. Consequently $\Omega_\eta(k^2)$ pairs range over $O(J^{4/3})$ distinct $w=p-q$. Cauchy–Schwarz gives
```math
\sum_w r_{U_t-U_u}(w)^2\gg_\eta k^4/n^{4/3}.
```
When $k\ge C_{\varepsilon,\eta} n^{2/3}$, the diagonal contribution $|U_t||U_u|\le4k^2$ is at most half this lower bound. The remaining part is $\sum_{d\ne0} r_{U_t-U_t}(d)r_{U_u-U_u}(d)$. For each $d\ne0$, one has $\sum_t r_{U_t-U_t}(d)\le r(d)^2$. In fact, if $p,p+d\in U_t$ then $p,t-p-d$ both belong to $S_d$, and these two points determine $p,t$. Squaring this bound and summing over $d$ shows that the sum of all the off-diagonal cross energies over $t,u\in T$ is at most $E_4$.

If $L\le 12n/k+2$, then $Lk^3=O(nk^2)$, since $k\le n$. Otherwise at least $L^2/2$ ordered pairs have noneigenaxis difference by the eigenaxis line bound. The off-diagonal energy estimate gives $L^2 k^4/n^{4/3}=O_{\varepsilon,\eta}(E_4)$, hence $Lk^3=O_{\varepsilon,\eta}(n^{55/24}k)$. Summing these two estimates over dyadic levels through $n^{17/24}/\log n$ gives $o_{\varepsilon,\eta}(n^3)$. For any desired error coefficient in the $n^3$ scale, choose $\eta$ small and then fix the corresponding lower threshold constant $C_{\varepsilon,\eta}$. The band near $n^{2/3}$, the band between $n^{17/24}/\log n$ and $B n^{7/9}$, and macroscopic inversions are still possible sources of the required excess.
