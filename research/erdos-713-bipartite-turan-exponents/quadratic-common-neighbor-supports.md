# Common-neighbor supports for varying quadratic rules

**Partial result toward Erdős #713.** For the [mixed quadrilateral chain](mixed-side-counterexample.md), consider the [affine cross model](quadratic-singleton-collision-bound.md) with arbitrary masks, and a symmetric rule of degree at most two in each variable for the singleton edges. If its quadratic coefficient in the neighbor slope is nonconstant in the center slope, the leading edge coefficient is bounded strictly below $L=0.5180287852\ldots$ at every cross deletion rate. The estimate in the range $r\ge11/29$, where $r$ is the singleton proportion among all physical vertices, is less than $0.51$.

## Pairs that can have a singleton common neighbor

Work over a prime field of odd order $Q$. Write the rule as $c+c'=P(m,m')$ for line parameters $(m,c)$ and $(m',c')$, with $y=mx+c$. By symmetry, put

```math
 P(m,t)=A m^2t^2+B_0(mt^2+m^2t)+C mt+D(m^2+t^2)+E(m+t)+F.
```

The varying-coefficient assumption is $(A,B_0)\ne(0,0)$. Define $L_s=As+B_0$, $M_s=B_0s+C$, and $N_s=Ds+E$. Endpoints of distinct slopes $m,m'$ can share a singleton of slope $t$ only when, for $s=m+m'$,

```math
 L_s t^2+M_s t+N_s=(c-c')/(m-m').
```

Call the unordered endpoint pair reachable if this equation has a solution in the field, regardless of whether the resulting center or its edges are kept. Same-slope distinct lines have no singleton common neighbor. The pairs for which $L_s=0$ number $O(Q^3)$ over all endpoints, and number $O(Q)$ inside the neighborhood of any paired point. Here and below the constants do not depend on the coefficients of $P$.

For fixed slopes with $L_s\ne0$, reachability is determined by whether the discriminant is a square, including zero. As a function of $c-c'$, the discriminant is affine with nonzero slope. Across arbitrary sets of intercepts $I,J$, the count is $|I||J|/2+O(\sqrt{Q|I||J|})$. Indeed the quadratic character of a nonconstant affine function has all additive Fourier coefficients bounded by $\sqrt Q$ by the Gauss sum identity, and the zero of the discriminant accounts for at most $\min(|I|,|J|)$ pairs. To see the Fourier bound directly, the zero-frequency sum vanishes and, for a nonzero additive frequency, squaring the Gauss sum modulus and grouping the two nonzero inputs by their ratio gives $Q$. Parseval and Cauchy–Schwarz now give the stated estimate for $I,J$.

Let $R$ denote the reachable pairs within the selected singleton set $B$. Summing the fixed-slope estimate over all slope pairs gives

```math
 |R|=|B|^2/4+O(Q^{7/2}).
```

This uses each intercept set's size at most $Q$, and counts each unordered pair once. Equal slopes and the exceptional slope sums affect only the error term.

## Reachability inside a cross neighborhood

For any paired point $(x,y)$, lines through the point have $c=y-mx$. Hence for distinct slopes $m,m'$ with $L_s\ne0$, reachability is determined by whether

```math
 H_x(s)=(B_0s+C)^2-4(As+B_0)(Ds+E+x)
```

is a square, including zero. For all but at most two values of $x$, this is either a nonconstant linear polynomial in $s$ or a quadratic with distinct roots over the algebraic closure. To check this, its leading quadratic coefficient is $B_0^2-4AD$. If that coefficient is nonzero and $A\ne0$, the discriminant in $s$ has leading coefficient $16A^2$ as a quadratic in $x$. If $A=0$, the assumption gives $B_0\ne0$, and the discriminant in $s$ is linear in $x$ with coefficient $16B_0^3$. If the leading quadratic coefficient vanishes, then $A\ne0$ and the coefficient of $s$ is affine in $x$ with slope $-4A$.

For each of the nonexceptional $x$, the additive Fourier coefficients of $s\mapsto\chi(H_x(s))$ are $O(Q^{3/4})$, where $\chi$ is the quadratic character with $\chi(0)=0$. The linear case follows from the Gauss sum identity above. For the quadratic case write $H_x(s)=k((s-s_0)^2-\delta)$ with $k\delta\ne0$. The character equals $\chi(k)$ times the number of solutions of $z^2=(s-s_0)^2-\delta$, minus $\chi(k)$. Parameterizing the solutions by $h=(s-s_0)+z$ gives $h\ne0$ and $s=s_0+(h+\delta/h)/2$. The zero-frequency character sum has modulus one. A nonzero-frequency sum is, up to a constant of modulus one, of the form $K(a,b)=\sum_{h\ne0}e(ah+b/h)$, where $e$ is a fixed nontrivial additive character and $ab\ne0$.

For completeness, orthogonality gives $\sum_{a,b}|K(a,b)|^4=Q^2 N$, where $N$ counts ordered quadruples of nonzero field elements satisfying $h_1+h_2=h_3+h_4$ and $h_1^{-1}+h_2^{-1}=h_3^{-1}+h_4^{-1}$. When the common sum is nonzero, the reciprocal sum also fixes the product, so for each first pair there are at most two last pairs. When the sum is zero there are $(Q-1)^2$ quadruples. Thus $N\le3(Q-1)^2$. For fixed nonzero $ab$, all $Q-1$ choices of $(a,b)$ give the same value by scaling $h$. This proves the required $O(Q^{3/4})$ bound.

The two copies of each point can have different retained neighborhoods. In either copy, write $T$ for its retained slope set. The count of reachable unordered pairs inside $T$ is $|T|^2/4+O(Q^{7/4})$ at any nonexceptional $x$. Indeed the sum of $\chi(H_x(m+m'))$ over ordered $(m,m')\in T^2$ has modulus at most $O(Q^{3/4})|T|$, by Parseval and Cauchy–Schwarz. The roots of $H_x$, the case $L_s=0$, and the diagonal $m=m'$ affect only $O(Q)$ pairs each. There are at most $4Q$ physical vertices at exceptional abscissae. Their counts are at most $O(Q^2)$ per vertex.

## Codegree and edge bounds

Write $X$ for the set of selected paired points, $\mathcal A$ for its two physical copies, and $d_B(w)$ for the number of singleton neighbors of a vertex $w$. The [paired condition](paired-vertices.md) gives at most one singleton common neighbor for a singleton pair. If a pair has a singleton common neighbor, it has no paired common neighbor. All other singleton endpoint pairs can have at most two paired common neighbors. Therefore the sum of singleton wedges and half the reachable physical cross wedges is at most $|R|$. The preceding two estimates yield

```math
 \frac12\sum_{w\in B}d_B(w)^2
 +\frac18\sum_{v\in\mathcal A}d_B(v)^2
 \le\frac{|B|^2}{4}+O(Q^{15/4}).
```

The replacement of singleton binomial coefficients by half squares costs only $O(Q^3)$, since every singleton has at most one neighbor of each slope.

Use the [masked degree variables](masked-affine-cross-moments.md#setup-and-limiting-variables), with $a=\lim |X|/Q^2$, $b=\lim|B|/Q^2$, and $a,b>0$. Here $U$ is the normalized singleton degree and $X_1$ is the retained cross degree at a physical paired vertex divided by $bQ$. Division by $bQ^4/2$ in the limit gives

```math
 \mathbb E U^2\le \frac b2(1-a\mathbb E X_1^2)\le\frac b2(1-a(1-d)^2).
```

This is half the singleton second-moment cap obtained by counting all pairs together. The argument imposes no restriction on the paired internal edges and, since the estimates hold on all abscissae except at most two, allows any dense point set $X$.

To get an edge bound, set $s=2a+b$, $r=b/s$, $p=1-r$ and $t=s(1-d)^2$. By the new bound and the earlier paired second moment bound, the edge coefficient is at most

```math
 \frac12\left(p\sqrt{p(1-rt)}+r\sqrt{\frac r2(1-pt/2)}+2pr\sqrt t\right).
```

Apply Cauchy–Schwarz to the first two terms. Their sum is at most $\sqrt{(p^2+r^2)(p+r/2-5prt/4)}$. For fixed $r$, a second Cauchy–Schwarz inequality between this term and $2pr\sqrt t$ gives an upper bound on the squared edge coefficient of

```math
 \frac14(p+r/2)(p^2+r^2+16pr/5)
 =\frac14(1-r/2)(1+6r(1-r)/5).
```

The factored polynomial has derivative $(7-36r+18r^2)/40$, which is negative throughout $11/29\le r\le1$. At $r=11/29$ its value is $253471/975560\lt(51/100)^2$. At $r\le11/29$, the [paired-codegree bound](affine-coordinate-masks.md#optimizing-with-the-deletion-bound) already gives a strict uniform gap below $L$. If either density vanishes, the general paired moments bound the internal coefficient by $1/2$ and the cross coefficient vanishes.

Together with the [pencil theorem](singleton-pencil-bound.md) for affine neighborhoods, this leaves the case $A=B_0=0$ with $D\ne0$ for arbitrary point sets. The [reverse collision bound](constant-quadratic-singleton-rule.md) handles that constant coefficient at larger deletion rates when the paired points form vertical fibers.
