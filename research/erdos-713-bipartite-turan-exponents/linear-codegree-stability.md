# A linear codegree deficit bound

**Partial result toward Erdős #713.** For the [mixed-side quadrilateral chain](mixed-side-counterexample.md), the unrestricted leading upper coefficient improves to $0.524311$. The [earlier spectral estimate](spectral-moment-bound.md) gave $0.5243138$ using the square root of each codegree deficit. A trace argument makes the estimate linear and proves that constant degree profiles bound the edge count throughout the range containing the maximum.

## Centering and grouping the vertices

Retain the notation and the high-degree edge deletion of the [spectral moment bound](spectral-moment-bound.md#spectral-bounds-for-both-degree-covariances). Consider either Gram matrix $G=G_A,G_B$ on a part of size $m$, with $m/n\to t>0$. Write $\delta$ for its normalized moment deficit, so $m^2-\sum_{i,j}G_{ij}=(\delta+o(1))n^2$. Let $P$ project off the constant vector on this part. Then

```math
 \limsup \frac{\lVert PGP\rVert}{n}\le\frac{\delta}{t}.
```

To prove this, replace the diagonal and partner entries by one, producing a symmetric matrix $G'$ with all entries in $[0,1]$. The change has norm $o(n)$, since the exceptional entries lie in disjoint blocks of size at most two and the maximum degree after deletion is $o(n)$. Its entry sum changes by $o(n^2)$, by the degree-sum bound. In particular $G'$ has smallest eigenvalue at least $-o(n)$.

It suffices to consider a subsequence on which the largest eigenvalue of $PG'P$ is at least $\epsilon n$ for some $\epsilon>0$. Let $f$ be a unit eigenvector for it. The entries of $PG'P$ are bounded in absolute value by two, so each $|f_i|$ is at most $2/(\epsilon\sqrt n)$ by the eigenvector equation. For any fixed $h>0$, partition the vertices by bins of width $h$ for $\sqrt n f_i$. The number of nonempty bins is bounded independently of $n$. Write $R$ for the projection onto vectors constant within each bin, so $\lVert f-Rf\rVert\le h$. The projections $R$ and $P$ commute.

The trace of $RG'R$ on the bin subspace is at most $m$. The Rayleigh quotient of a normalized indicator of a bin $S$ is at most $|S|$, since the entries of $G'$ are at most one. On removing the constant vector from this subspace, its trace is at most

```math
 m-\frac1m\sum_{i,j}G'_{ij}
 = (\delta/t+o(1))n.
```

All eigenvalues on the compressed subspace are at least $-o(n)$, so its top eigenvalue is at most this trace plus $o(n)$, since the subspace has bounded dimension. Replacing $f$ by $Rf$ changes its Rayleigh form by at most $2hm$, using $\lVert PG'P\rVert\le m$. First let $n$ tend to infinity and then let $h$ tend to zero. This proves the claimed bound.

The same two-column argument as in the [earlier estimate](spectral-moment-bound.md#spectral-bounds-for-both-degree-covariances) now gives the covariance bounds

```math
 |h_A|\le\frac12\sqrt{r/p}\,\delta_A,\qquad
 |h_B|\le\sqrt{p/(2r)}\,\delta_B
```

for paired and singleton fractions $p,r$. These bounds require the paired condition and make no assumption on the cross support.

## Constant degree profiles as an upper bound

Take $61/100\le r\le5/8$ and $p=1-r$. The candidate vector of normalized degrees is $(v_{\ast},w_{\ast})$ on the paired part and $(y_{\ast},u_{\ast})$ on the singleton part. Put

```math
 w_{\ast}=\sqrt{r\rho},\qquad v_{\ast}=\sqrt{p(1-\rho)},\qquad
 u_{\ast}=\sqrt{r-p\rho/2},\qquad y_{\ast}=pw_{\ast}/r,
```

where $\rho$ is the root in $[0.936,0.95]$ of $w_{\ast}(v_{\ast}+u_{\ast})=r$. These degrees saturate the three moment budgets. The [exact verifier](verify-spectral-moment-bound.py) checks the existence and uniqueness of the root in the bracket and the bounds on the multipliers below. Define

```math
 \gamma=\frac{2-w_{\ast} /(2u_{\ast})-y_{\ast}/v_{\ast}}
 {v_{\ast}+u_{\ast}-w_{\ast}y_{\ast} /(2u_{\ast})-w_{\ast}y_{\ast}/v_{\ast}},\qquad
 \alpha=\frac{1-\gamma w_{\ast}}{2v_{\ast}},\qquad
 \beta=\frac{1-\gamma y_{\ast}}{2u_{\ast}}.
```

The verified bounds are $0\le\gamma\le1$, $\alpha\ge9/10$ and $\beta\ge2/5$.

Expand the quadratic function $\alpha M_A+\beta M_B+\gamma M_{AB}$ about the candidate constant vectors. Its linear change equals $2(E-E_{\ast})$, where $E$ is the actual edge coefficient limit and $E_{\ast}=(pv_{\ast}+2pw_{\ast}+ru_{\ast})/2$. Indeed the linear coefficients on the internal degrees are $2\alpha v_{\ast}+\gamma w_{\ast}=1$ and $2\beta u_{\ast}+\gamma y_{\ast}=1$. The two linear coefficients on cross degrees add to two by the definition of $\gamma$, and the cross degree totals of the two sides agree. Thus

```math
 2(E-E_{\ast})\le -\alpha\delta_A-\beta\delta_B
   -\gamma(pr-M_{AB})-\mathcal Q,
```

where $\mathcal Q$ is the quadratic remainder.

Decompose $\mathcal Q$ into its contribution from the part means and its two within-part covariance contributions. The contribution from the means is nonnegative. Indeed cross totals give $\Delta y=(p/r)\Delta w$, and the Schur complement after removing the two internal mean shifts has sign given by

```math
 \frac\beta2+\alpha\frac pr
 -\frac{\gamma^2}{4\alpha}
 -\frac{\gamma^2p}{4\beta r}>0.
```

Here $3/5\le p/r\le16/25$ and the stated multiplier bounds suffice. On the singleton part the quadratic form in the centered degrees is positive semidefinite since $\alpha\beta\ge9/25\gt\gamma^2/4$. On the paired part the two centered square terms are nonnegative, and the covariance term is at least $-\gamma\sqrt{r/p}\delta_A/2$ by the linear deficit bound. Its possible loss is absorbed by $-\alpha\delta_A$, since $\gamma\sqrt{r/p}/2\le\sqrt{5/3}/2\lt9/10$. This proves $E\le E_{\ast}$ for every limiting paired graph in the stated range.

## Exact localization and normalization

The [companion verifier](verify-spectral-moment-bound.py) checks $PQ\lt4(0.524311)^2$ outside $[61/100,5/8]$ using the [weighted Cauchy expression](spectral-moment-bound.md#localizing-a-potential-extremum). Use its original weight outside $[3/5,16/25]$ and its adjusted weight inside that interval. The certificate uses Bernstein coefficients as before.

For the remaining range write $z=p/r$. The bracket equation for $\rho$ is

```math
 \sqrt{\rho}\left(\sqrt{z(1-\rho)}+\sqrt{1-z\rho/2}\right)=1.
```

The checker verifies that the left side decreases with $\rho$ and with $z$ on the whole bracket, along with the endpoint signs used to start bisection. Hence $\rho$ increases with $r$. It encloses the root at each endpoint of a verified subinterval by outward-rounded dyadic arithmetic and uses the enclosing interval for all $r$ between them. It checks the multiplier bounds and $E_{\ast}\lt0.524311$ on each subinterval. The certificate uses 9,741 subintervals, all closed. The degree deletions cost $o(n^{3/2})$, so they do not change the stated leading bound.

The construction coefficient $0.5180287852\ldots$ remains below this upper coefficient. The constant profiles bound the edge count in the relevant range, and their realization by paired graphs is open.
