# An arithmetic surface for the scalar return cutoff

Let $E/F$ be the Salem extension in the even-degree, finite-split quaternion packet. Write $d=[F:\mathbb Q]$, $D=|D_F|$, $\mathfrak d=\mathfrak d_{E/F}$, $L=\log\beta$ for the positive primitive relative-unit period, and $M=D^{3/2}\zeta_F(2)/(4\pi^2)^d$. Let $H_{\rm sc}$ be the least distance cosine of a principal scalar self-return on a record representing one. This is also a radius obstruction on every active mixed degree-one record. It has the following upper bound, independent of the order of $\beta$ in a residue group:
```math
 H_{\rm sc}\le 1+\frac{32\pi^2 M^2}{L^2}(N_F\mathfrak d)^8.        \tag{AS1}
```
For bounded Salem measure, $d,D^{1/d}\to\infty$, and fixed $\theta,\epsilon>0$, the same records all have at least $D^{1/2+\theta-\epsilon}$ **common, rationally independent scalar self-return lengths** in one interval of distance cosines $[U,2U]$ with
```math
 D^{1+\theta-\epsilon}\le U,\qquad 2U\le 2D^{3+\theta}.             \tag{AS2}
```
The interval may depend on the field. The construction uses units of a specific order and counts their integral action on the original six-dimensional lattice. [First scalar self-return and its ideal test](the-first-scalar-return-on-records-representing-one.md). [Mixed unit rows and their physical radii](exterior-squares-and-simultaneous-collars-on-the-mixed-unit-rows.md).

## The integral action, including the dyadic gluing

Work first with the target $O_E\perp R$, where $R$ is any maximal order of the totally definite auxiliary quaternion algebra. Form the other quaternion algebra $C=E\oplus Ej$ with $j^2=-1$ and $jx=\bar xj$. Its order $\mathscr O=O_E\oplus O_Ej$ admits the anti-involution $`(a+bj)^*=\bar a+bj`$. For example this is quaternion conjugation followed by conjugation by the trace-zero element $\beta-\bar\beta$ of $E$. The fixed ternary space $F\oplus Ej$ has quadratic form $s^2+N_{E/F}(y)$ on $s+yj$. Identify its integral lattice with the scalar quaternion line plus the binary lattice at our target. The group $`\Gamma=\mathscr O^1/\{\pm1\}`$ acts on this ternary space by $`v\mapsto qvq^*`$. Over the primary place this is the usual spin action on the hyperbolic plane: it preserves the ternary norm, its kernel on norm-one elements is the center, and $C$ is split there. The other real places of $C$ are definite. Thus $\Gamma$ acts by orientation-preserving isometries and has compact quotient. [Even Clifford algebra and the maximal-order area](ternary-area-and-period-trace.md#3-maximal-order-area-and-a-discriminant-inequality).

The action preserves the entire target six-lattice after extension by the identity on the pure quaternion three-space of $R$. Indeed if $q=a+bj$, then $Na+Nb=1$ and
```math
      q1q^*=1-2Nb+2abj\ \in\ 1+2(O_F\oplus O_Ej).                 \tag{AS3}
```
For $x\in R$ its scalar part is $\mathrm{Trd}(x)/2$. Its displacement therefore lies in $O_F\oplus O_Ej$ by (AS3). The original binary lattice already maps integrally, and the same assertions for $q^{-1}$ give equality of lattices. In particular no congruence restriction on $q$ is needed at primes over two.

The reference axis $A$ is the hyperplane in this hyperbolic plane with positive unit normal $1$. Its stabilizer in $\Gamma$ consists precisely of the elements with $a=0$ or $b=0$, by (AS3). Norm-one units in $E$ act on the binary coordinate by multiplication by their square. Their positive translation generator therefore has length $2L$. The element $j$ reverses the axis; the full stabilizer is infinite dihedral. For every other group element the two axes have distinct lifts and hence are ultraparallel by the integral marked separation. Their distance cosine is the absolute polar inner product of their unit normals, namely $|1-2Nb|$ at the primary place. These are physical principal scalar self-returns, since the action preserves the ternary space and every normalized complement $R$. The mixed-row similarity carries exactly the same heights and lengths to every record active on any mixed unit row. [Lift separation IPR2](integral-binary-coefficients-and-coplanar-axis-counts.md). [Mixed-row similarity](exterior-squares-and-simultaneous-collars-on-the-mixed-unit-rows.md#transporting-a-mixed-row-and-recognizing-scalar-contacts).

## Area and complementary element norms

Write $V=\mathrm{area}(\Gamma\backslash\mathbb H^2)$ in curvature minus one. The reduced discriminant of $\mathscr O$ is $\mathfrak d$: the reduced trace product on the two orthogonal summands of $\mathscr O$ has discriminant ideal $\mathfrak d$ on each, since conjugation and sign preserve the determinant ideal. For a maximal overorder $\mathcal O$ with algebra discriminant $\mathfrak D_C$, its index ideal over $\mathscr O$ is $\mathfrak c=\mathfrak d/\mathfrak D_C$. This follows from the determinant change of basis over each finite discrete valuation ring. In particular $\mathfrak c\mathcal O\subseteq\mathscr O$ by the elementary divisors. The kernel of reduction modulo $\mathfrak c\mathcal O$ on $\mathcal O^1$ lies in $\mathscr O^1$ and its index is at most $(N\mathfrak c)^4$. The maximal-order area formula now gives
```math
 8\pi M\ \le V\le
 8\pi M(N\mathfrak c)^4
       \prod_{\mathfrak p\mid\mathfrak D_C}(N\mathfrak p-1)
 \le 8\pi M(N\mathfrak d)^4 .                                      \tag{AS4}
```
Here the maximal-order area is used with the actual subgroup index. In the growing-degree bounded-measure regime, $N\mathfrak d=\exp(o_B(d))$ and $|\log L|=o_B(d)$. [Area formula and normalization](ternary-area-and-period-trace.md#3-maximal-order-area-and-a-discriminant-inequality). [Relative discriminant and primitive-period estimates](sharp-period-scale-from-the-dyadic-weil-action.md).

A strip of radius $r$ about $A$ modulo its full stabilizer has area $2L\sinh r$. As long as $2r$ is no larger than the first self-distance for $\Gamma$, the open strip embeds in its quotient. There is a nonstabilizing element since $\Gamma$ has finite coarea and its axis stabilizer does not. Proper discreteness and the compact quotient of the axis under its translations make the minimum a positive, attained distance. The strip-area inequality at half this distance bounds the group cutoff. Formula (AS3) identifies it with the following least complementary-norm height.
```math
 H_{\rm sc}\le H_\Gamma\le1+V^2/(2L^2),\qquad
 H_\Gamma=\min_{\substack{a,b\in O_E,\ ab\ne0\\Na+Nb=1}}
                         |1-2N b|_0 .                                \tag{AS5}
```
Here the area bounds $H_\Gamma$ and the subgroup inclusion bounds $H_{\rm sc}$ by $H_\Gamma$. Equations (AS4)–(AS5) prove (AS1). In particular every admissible assignment on an active mixed unit record has $\cosh(2s)\le1+32\pi^2M^2\exp(o_B(d))/L^2$, regardless of the quaternion order chosen for that record.

The two cutoffs can coincide. In the example $F=\mathbb Q(\phi)$, $\phi^2=\phi+1$, $\lambda+\bar\lambda=5+8\phi=t$, the complete test (SR6) gave $H_{\rm sc}=67+110\phi$. Put $k=33+55\phi$, $a=\phi^5=3+5\phi$ and $b=(73+118\phi-t\lambda)/a$. The element $a$ is a unit, $a^2=k+1$, and the numerator of $b$ has relative norm $-k(k+1)$ by the quadratic equation for $\lambda$. Thus $Na+Nb=1$ and $1-2Nb=67+110\phi$, proving equality in this field. [Complete finite test SR6](the-first-scalar-return-on-records-representing-one.md#the-incoming-class-changes-the-first-height-in-a-quartic-packet).

## Common independent lengths from overlaps of strips

Let $r(t)$ count nontrivial double cosets of the full axis stabilizer with distance cosine $t$. At fixed $t$, the signed element $1-2Nb$ has at most two possible values in $O_F$ by injectivity of the primary embedding. Each fixes the two element norms $Na,Nb$. A prescribed nonzero norm $u$ admits at most $\tau_F((u))$ principal ideals of possible representatives: at a split prime the two exponents sum to the exponent of $(u)$, and elsewhere the exponent is determined if feasible. The generators of such an ideal of fixed norm differ by $`\{\pm\beta^m\}`$. Left and right multiplication by $\beta^m,\beta^n$ shift the exponents of $a,b$ by $(m+n,m-n)$, an index-two subgroup. Central signs eliminate one of the two independent sign choices. At compact places $0<Na,Nb<1$. At $t\le H$ the norms of the two base ideals are at most $(1+H)/2$. Therefore
```math
 \max_{2\le t\le H}r(t)\le
 8\max_{N\mathfrak a,N\mathfrak b\le(1+H)/2}
                    \tau_F(\mathfrak a)\tau_F(\mathfrak b)
                     = D^{o_B(1)}\qquad(H\le D^K) .                  \tag{AS6}
```
In the last estimate $K$ is fixed; apply the ideal divisor bound with an arbitrarily small fixed exponent before taking $D^{1/d}\to\infty$. [Divisor bounds in polynomial ranges](rank-one-short-perpendicular-incidence.md).

Periodize the indicator of the radius-$`r`$ strip over all distinct translated axes and write $m_r$ for their multiplicity on the surface. Its integral is $2L\sinh r$. For two different axes choose positive unit normals $n_1,n_2$ with inner product $t>1$. The vector $n_1-n_2$ is timelike of absolute norm length $\sqrt{2(t-1)}$. At every point $x$ of their strip intersection both normal pairings have absolute value at most $\sinh r$. Dividing their difference by $\sqrt{2(t-1)}$ bounds the distance cosine to the resulting future unit point by $\sinh r\sqrt{2/(t-1)}$. Hence the intersection area is at most $2\pi\sinh r\sqrt{2/(t-1)}$ by the area of a hyperbolic ball; it vanishes for $t>H=\cosh(2r)$. By IPR2 all contributing $t$ are at least two. Unfold $\int m_r(m_r-1)$ over ordered pairs of axes. Each double coset contributes at most its strip-intersection area, since its finite common stabilizer divides the integral. Cauchy–Schwarz on the surface gives
```math
 (2L\sinh r)^2/V-2L\sinh r
 \ \le\ C\sinh r\sum_{2\le t\le H}r(t)t^{-1/2}.                   \tag{AS7}
```

Take $H=D^{3+\theta}$ and, first, $0<\epsilon<\theta$. The sum on the right after removing $C\sinh r$ is at least $D^{\theta/2-o_B(1)}$ by (AS4). Put $X=D^{1+\theta-\epsilon}$. Signed heights are integral and have compact absolute values at most one, so the ideal-box estimate bounds their number up to $Y$ by $C^d(1+\sqrt Y+Y/\sqrt D)$. Summing over dyadic intervals and using (AS6) bounds the portion through $X$ by $D^{o_B(1)}(1+\sqrt{X/D})$. The remaining sum still has size at least $D^{\theta/2-o_B(1)}$. Each remaining distinct height contributes at most $D^{o_B(1)}X^{-1/2}$, giving at least $D^{1/2+\theta-\epsilon/2-o_B(1)}$ distinct heights. Some dyadic interval $[U,2U]$ starting at or above $X$ carries the asserted number, since there are only $O(\log D)$ intervals between $X$ and $H$. For larger $\epsilon$ use the result for a smaller one. Their perpendicular lengths lie in an interval of width $\log2+o(1)$ and are jointly rationally independent by (IL2): distinct returned units in such an interval have distinct embedded fields, and a minimally dependent set of these Salem units must have a common field. This proves (AS2). These are scalar lengths on the active records; their existence gives the upper cutoff (AS1) and does not yield a lower bound on the first return or a Lehmer gap. [Interval count GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates). [Independent self-return lengths IL2](independent-self-return-lengths-in-a-fixed-interval.md#rank-of-a-list-of-lengths).
