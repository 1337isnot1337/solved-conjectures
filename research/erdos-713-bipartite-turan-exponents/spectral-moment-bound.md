# Spectral stability of the paired moments

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md), the unrestricted extremal number satisfies

```math
 \limsup_{n\to\infty}\frac{\mathrm{ex}(n;H)}{n^{3/2}}
 \le \frac{2621569}{5000000}=0.5243138.
```

The [previous moment bound](mixed-codegrees.md) gave $\sqrt{11/40}=0.5244044\ldots$. The new ingredient is that a paired graph near equality in either same-side codegree count has concentrated degrees on that side. This limits the negative covariance that would otherwise improve the mixed count.

The [linear deficit bound](linear-codegree-stability.md) strengthens the covariance estimate below and gives a further improvement to $0.524311$.

## Spectral bounds for both degree covariances

Apply the [paired-vertex reduction](paired-vertices.md) at cost $O(n)$ and use its parts $A$ of physical paired vertices and $B$ of singleton vertices. Put $p=|A|/n$ and $r=|B|/n$. The [degree moments](mixed-codegrees.md#three-moment-bounds) give $\sum_z d(z)^2=O(n^2)$. Delete edges incident to vertices of degree above $n^{3/4}$, costing $O(n^{5/4})$ edges and preserving the paired condition.

Write the adjacency matrix after deletion in blocks $M,N,N^{\mathsf T},K$, with $M$ on $A$ and $K$ on $B$. The Gram matrices

```math
 G_A=M^2+NN^{\mathsf T},\qquad G_B=K^2+N^{\mathsf T}N/2
```

have off-diagonal entries in $[0,1]$, apart from partner entries of $G_A$. The entries of $G_A$ count ordinary common neighbors of endpoints in $A$. The entries of $G_B$ count common neighbors of singleton endpoints with weight $1/2$ at paired vertices and one at singleton vertices. Any two singleton endpoints with more than one common neighbor have exactly one matched pair as their common neighbors, so the weight bound holds.

Let $P_A,P_B$ be the orthogonal projections off the constants on the two parts. Define $M_A,M_B$ as the two same-side moments divided by $n^2$, and let $M_{AB}=\sum_z d_A(z)d_B(z)/n^2$. Along a subsequence where the moment limits exist, put $\delta_A=p^2-M_A$ and $\delta_B=r^2-M_B$, using the limits on the right. Both are nonnegative. On each ordinary off-diagonal entry, the squared difference from one is at most the difference from one. The sum of the latter differences, divided by $n^2$, tends to the corresponding $\delta_A$ or $\delta_B$. Indeed the contribution of all diagonal and partner entries is $O(n^{3/2})$, by the linear degree bound. The exceptional part of each matrix difference from the all-one matrix has norm $O(n^{3/4})$, since it is diagonal or supported on partner blocks. Therefore the norms of $P_A G_A P_A/n$ and $P_B G_B P_B/n$ are at most $\sqrt{\delta_A}+o(1)$ and $\sqrt{\delta_B}+o(1)$.

In each part, let $h_A$ or $h_B$ be the covariance sum of the two degree vectors after subtracting their separate means, divided by $n^2$. The two columns obtained by applying $P_A[M\ N]$ to the normalized indicators of $A,B$ are the centered degree vectors on $A$ divided by $\sqrt{|A|},\sqrt{|B|}$. Their Gram matrix divided by $n$ is positive semidefinite and bounded above by $(\sqrt{\delta_A}+o(1))I$. Its off-diagonal entry is $h_A/\sqrt{pr}$. For $B$ use $P_B[N^{\mathsf T}/\sqrt2\ K]$ instead. Its analogous off-diagonal entry is $h_B/\sqrt{2pr}$. An off-diagonal entry of a positive semidefinite two-by-two matrix bounded above by $cI$ has absolute value at most $c/2$, by testing on the sum and difference of the coordinate unit vectors. Thus in the limit

```math
 |h_A+h_B|\le\frac{\sqrt{pr}}2
       \left(\sqrt{\delta_A}+\sqrt{2\delta_B}\right).
```

The same two-column argument bounds the two degree variances on each side by constant multiples of its square-root deficit. The norm argument also gives $\lVert P_A N\rVert,\lVert N P_B\rVert=o(\sqrt n)$ when both deficits vanish. In that case $N$ differs from the constant matrix of its own edge density by $o(\sqrt n)$ in operator norm.

## Localizing a potential extremum

Use $E$ for a subsequential limit of $e(G)/n^{3/2}$ after the deletions, and $T=0.5243138$. Suppose $E\ge T$. Generalize the [earlier weighted Cauchy calculation](mixed-codegrees.md#three-moment-bounds) by taking any $0\lt k\lt1$. Set

```math
 \gamma=2-k,\qquad z=1/k-\gamma,\qquad
 P=p+r(\gamma^2+z^2),\qquad Q=p^2+2kpr+2k^2r^2.
```

Then $4E^2\le PQ$. Take $k=3/4-9r/20$ outside $[3/5,63/100]$ and $k=1457/2000-423r/1000$ within that interval. The [rational certificate](verify-spectral-moment-bound.py) checks that $PQ\lt 4T^2$ outside $[123/200,309/500]$. Within this smaller interval it checks $PQ\le4U^2$ with $U=0.524314$. Thus only $123/200\le r\le309/500$ is possible.

On this interval $P\ge2$. For instance $k\le47/100$ gives $\gamma\ge153/100$ and $z\ge59/100$. Let

```math
 c=2E/P,\qquad \zeta=Q-4E^2/P\le2(U^2-T^2)\lt(13/20000)^2.
```

Let $v,w$ be the mean degrees into $A,B$ on $A$, divided by $\sqrt n$ and taken in the subsequential limit. Let $y,u$ be the corresponding means on $B$. Then $pw=ry$. Define the mean deviations $(X,Y,Z)$ by comparing $(v+kw,y+ku,ku)$ to the multiples $(c,\gamma c,zc)$ of the Cauchy equality vector. Write $D=pX^2+rY^2+rZ^2$. Squaring the distance to that equality vector for the full degree arrays gives $M_A+2kM_{AB}+2k^2M_B-4E^2/P$. Jensen's inequality on the two parts bounds this distance below by $D$. Since $M_{AB}\le pr$, it follows that

```math
 D+\delta_A+2k^2\delta_B\le\zeta.
```

## Contradiction from the mixed moment

The mean degrees at zero deviation are

```math
 y_0=(\gamma-z)c,\qquad w_0=ry_0/p,\qquad
 v_0=c-kw_0,\qquad u_0=zc/k.
```

The certificate checks the two inequalities below throughout the restricted interval for $r$ and for $T\le E\le U$. The first is the excess of the mixed moment at zero deviation. The second controls how fast that moment changes with the mean deviations.

```math
 p w_0(v_0+u_0)\ge pr+7/10000,
 \qquad \frac{A_0^2}{p}+\frac{B_0^2+C_0^2}{r}\le\frac9{16},
```

where $A_0=pw_0$, $B_0=r(v_0+u_0-kw_0)$, and $C_0=pw_0/k-B_0$. To see these are the linear coefficients, use $w-w_0=r(Y-Z)/p$, $v-v_0=X-k(w-w_0)$, and $u-u_0=Z/k$ in $pw(v+u)$.

Thus the linear change in the mixed mean is bounded by $(3/4)\sqrt D$. The quadratic term is $p(w-w_0)(v-v_0+u-u_0)$, bounded in absolute value by $7D$. Indeed $|p(w-w_0)|\le\sqrt{2rD}\le1.12\sqrt D$ and

```math
 |v-v_0+u-u_0|\le
 \left(\frac1{\sqrt p}+\frac{k\sqrt{2r}}p+\frac1{k\sqrt r}\right)\sqrt D
 \le 6\sqrt D.
```

Combining the linear change and both covariance errors by Cauchy–Schwarz, their sum in absolute value is at most $\sqrt\zeta$. Here the sum of squared coefficients for the three quantities $\sqrt D,\sqrt{\delta_A},\sqrt{2k^2\delta_B}$ is at most $9/16+(pr/4)(1+1/k^2)\lt1$, using $pr\le1/4$ and $k\ge23/50$. The true mixed moment is $pw(v+u)+h_A+h_B$. It is therefore at least

```math
 pr+\frac7{10000}-\sqrt\zeta-7\zeta\gt pr,
```

a contradiction.

## Exact checks

The [companion verifier](verify-spectral-moment-bound.py) uses rational coefficients and the [power-to-Bernstein formula](mixed-codegrees.md#exact-polynomial-bound). For the Cauchy bounds it verifies positivity of $4T^2k^2-k^2PQ$, or the same polynomial with $U$ in place of $T$. For the surplus and gradient checks it clears the positive denominators and uses $E=T$ in the former and $E=U$ in the latter, since both expressions before comparison are proportional to $E^2$. All intervals are closed, and the verifier only accepts subintervals on which every Bernstein coefficient is positive. Run it with Python 3 from this directory.
