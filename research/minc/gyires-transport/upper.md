# The Gram permanent when the spectral gap can vanish

Use $G,D,K,S,H,\Lambda,\eta$ as in the [lower bound](lower.md), and write $N=\mathop{\mathrm{per}}G/d_n$. We prove

```math
 \log N\le\tfrac12\Lambda+O(S).
 \tag{1}
```

If $S\to\infty$, $\sum_i s_i^2=o(S)$ and $\Lambda=O(S)$, we prove the sharper bound

```math
 \log N\le\tfrac12\Lambda-\tfrac12\log\det(I+G)+5\eta S+o(S).
 \tag{2}
```

In this argument $\eta$ is fixed, $0\lt\eta\le1/4$. All complex Gaussians are proper, with variance meaning the expectation of the squared modulus after subtracting the mean. We allow singular covariances.

## The regularized Gaussian integral

Write $\psi(t)=t-1-\log t$ for $t\gt0$, extended by $+\infty$ at zero. Define

```math
 J_0=I-G+\eta\sqrt G D\sqrt G,\qquad
 C=\sqrt G J_0^{-1}\sqrt G .
```

Here $J_0$ is positive definite since $D$ is positive definite and $\ker(I-G)$ is fixed by $\sqrt G$. Gaussian pairing expresses $\mathop{\mathrm{per}}G$ as the expected product of squared moduli with covariance $G$. Write the Gaussian as $\sqrt G$ times a standard complex Gaussian, and change that standard density to precision $J_0$. For a centered complex Gaussian $Z$ of covariance $C$ this gives exactly

```math
 \mathop{\mathrm{per}}G
 =\frac{e^{-n}}{\det J_0}
 \mathbb E\exp\left(\sum_i\big(\eta s_i |Z_i|^2-\psi(|Z_i|^2)\big)\right).
 \tag{3}
```

We use $\psi(t)\ge(\sqrt t-1)^2$ and $t\le2+2(\sqrt t-1)^2$. Thus the expectation in (3) is bounded by $e^{2\eta S}$ times

```math
 \mathcal I=\mathbb E\exp\left(-a\sum_i\psi(|Z_i|^2)\right),
 \qquad a=1-2\eta\ge1/2.
```

We will prove

```math
 \log\mathcal I\le -\tfrac12\log\det(I+2C)+O(S),
 \tag{4}
```

with $2\eta S+o(S)$ in place of $O(S)$ under the assumptions of (2). To see the consequences, note

```math
 \begin{aligned}
 \det J_0
 &=\det(I-\eta D)\det(I-G+\eta D(I-\eta D)^{-1})
 \ge e^{-2\eta S}\det H,
 \\ \det J_0\,\det(I+2C)&=\det(I+G+\eta\sqrt G D\sqrt G)\ge\det(I+G).
 \end{aligned}
```

The first identity follows by moving a factor $\sqrt G$ around the determinant of an identity plus a product, then factoring out $I-\eta D$. Substituting into (3) and using Stirling proves (1) and (2) from the two forms of (4).

On the range of $G$, $C$ is the inverse of the compression of $G^{-1}-I+\eta D$, with the inverse of $G$ taken there. On the kernel it vanishes. In particular

```math
 C\preceq H^{-1},\qquad C(I+C)^{-1}\preceq G .
 \tag{5}
```

Indeed $G^{-1}-I\succeq I-G$ on the range, and the inverse of the compression of a positive definite matrix is bounded by the compression of the inverse. For the second bound add the identity to the precision on the range and invert.

## A radial integral bound

Use the partition [constructed in (5)](lower.md#choosing-a-partition) of the lower bound with $\epsilon=1$. Thus $h=O(S)$ and $`\mathop{\mathrm{tr}}F(H^{-1}-I)_+\le2S`$. We claim

```math
 \mathop{\mathrm{tr}}(F C)=O(S).
 \tag{6}
```

Let $P$ project onto eigenspaces of $H$ below $1/2$, and let $P'=I-P$. On the first space $`PCP\preceq 2(H^{-1}-I)_+`$ by (5). On the second $P'CP'\preceq 2I$. The part of $C$ with eigenvalues at most one has trace at most $2S$ by (5), while the remaining part has rank at most $2S$. Thus $\mathop{\mathrm{tr}}(P'CP')\le 6S$. Now $C\preceq2PCP+2P'CP'$ gives (6).

For a centered complex Gaussian $X$ with covariance $0\preceq B\preceq C$, let $m=\min(\lceil S\rceil,\mathop{\mathrm{rank}} B)$. For $0\lt b\le1$ we show

```math
 \log\mathbb E\exp\left(-b\sum_i(|X_i|-1)^2\right)
 \le -\tfrac12\log\det(I+2B)
   +O\left(m\log(2+S/m)+m\log(1/b)\right),
 \tag{7}
```

with error zero if $m=0$. This already gives the rough form of (4) by taking $B=C$ and $b=1/2$.

Choose one representative $i_j$ uniformly in each class $j$ of size $r_j$, independently. Let $Y$ have rows $\sqrt{r_j}$ times the representative rows of $B^{1/2}$. Hölder's inequality bounds the left side in (7) by the average over these selections of

```math
 \log\mathbb E\exp\left(-b\sum_j r_j(|X_{i_j}|-1)^2\right).
 \tag{8}
```

Indeed the integrand before taking the log and expectation in (7) is the weighted geometric mean of these integrands.

Expand $\det(I+2YY^T)$ in principal minors. Put $k=\min(h,\mathop{\mathrm{rank}} B)$, so $k=O(m)$. There are at most $(eh/k)^k$ terms of order at most $k$, by the binomial theorem with parameter $k/h$. Higher minors vanish. Choose a largest term $2^{|J|}\det((YY^T)_{J,J})$ and keep just its coordinates in (8), allowing $J$ empty. The modulus of a complex Gaussian of variance $\sigma^2\gt0$ with any mean has density bounded by $C_0/\sigma$ for an absolute $C_0$. In the region where the real coordinate is larger in absolute value, condition on the imaginary coordinate. The absolute derivative of modulus with respect to the real coordinate is at least $1/\sqrt2$ on each of two branches. Exchange the roles on the other region. This proves the bound by the one-dimensional Gaussian density.

Apply this bound successively to the coordinates $\sqrt{r_j}X_{i_j}$ in $J$, conditioning each on the preceding ones and integrating in reverse order. The chosen submatrix is positive definite for a nonempty $J$. The product of the conditional variances is its determinant. Integrating the one-dimensional radial penalties centered at $\sqrt{r_j}$ thus bounds (8) by

```math
 -\tfrac12\log\det(I+2YY^T)
 +O\left(k\log(eh/k)+k\log(1/b)\right).
```

It remains to compare determinants. Set $Q=U^TB^{1/2}$. We have $`\mathbb E\|Y-Q\|_F^2=\mathop{\mathrm{tr}}(F B)=O(S)`$, by the within-class sum of squared deviations. For positive semidefinite $V,W$ we use

```math
 \log\det(I+V+W)\le\log\det(I+V)+\log\det(I+W),
```

by factoring $I+V$ and using $W^{1/2}(I+V)^{-1}W^{1/2}\preceq W$. Since $B=Q^T Q+B^{1/2}F B^{1/2}$, replacing $B$ by $Q^T Q$ costs at most $O(S)$ by (6). It also costs at most $q\log(1+O(S/q))$ with $q=\mathop{\mathrm{rank}} B$, by concavity on the nonzero eigenvalues of the discarded term. Together these estimates give cost $O(m\log(2+S/m))$.

Use $Q^T Q\preceq 2Y^TY+2(Y-Q)^T(Y-Q)$. The factor two on $Y^T Y$ costs at most $k\log2$. The other term costs at most $`k\log(1+4\|Y-Q\|_F^2/k)`$, since $Y-Q$ has rank at most $k$. Average and use concavity. Since $k=O(m)$, $h=O(S)$ and $x\log(1+c/x)$ increases with $x$ for $c\gt0$, these errors and the count of minors give (7).

## The part with bounded covariance

We now assume the hypotheses of (2). Fix $T\ge2$. Suppose $Y$ is centered complex Gaussian of covariance $B$ with

```math
 0\preceq B\preceq T I,\qquad
 \mathop{\mathrm{tr}} B=O_T(S),\qquad \sum_i B_{ii}^2=o(S).
```

For an arbitrary deterministic complex vector $x$ we prove, uniformly in $x$,

```math
 \mathbb E e^{-a\sum_i\psi(|x_i+Y_i|^2)}
 \le\frac{\exp\left(o_T(S)-c(1+T)^{-1}\sum_i(|x_i|-1)^2\right)}
 {\sqrt{\det(I+2aB)}} ,
 \tag{9}
```

where $c\gt0$ is absolute and $a=1-2\eta\ge1/2$. Uniformity in the shift is important. We will use large shifts in nearly singular directions.

### A local bound

Fix a sufficiently small $\alpha\gt0$ depending on $T$. First restrict the expectation to $\max_i |Y_i|\le\alpha$. Define $\theta_i=\arg x_i$ arbitrarily at zero, and $w_i=\mathop{\mathrm{Re}}(e^{-i\theta_i}Y_i)$. Put $u_i=|x_i|-1$, and let $h_i=u_i$ for $|u_i|\le\sqrt\alpha$, $h_i=u_i/4$ otherwise. On the restricted event, with $\varepsilon=C_0\sqrt\alpha$ and an absolute $C_0$,

```math
 a\psi(|x_i+Y_i|^2)
 \ge (2a-\varepsilon)(h_i+w_i)^2-\varepsilon |Y_i|^2 .
 \tag{10}
```

Indeed in the first range the modulus minus one is $u_i+w_i+O(|Y_i|^2)$ and $\psi((1+t)^2)=2t^2+O(|t|^3)$. Absorb the squared error using $(p+q)^2\ge(1-\sqrt\alpha)p^2-q^2/\sqrt\alpha$. In the second range the left side is at least $a(|u_i|-\alpha)^2$, whereas $|h_i+w_i|\le |u_i|/4+\alpha$. This proves (10) for sufficiently small $\alpha$ and sufficiently large indices in the sequence.

Once (10) is used, drop the restriction. Take $\varepsilon T\le1/2$. The exponential of $`\varepsilon\|Y\|^2`$ changes the covariance to $B'=B(I-\varepsilon B)^{-1}$, at cost $\det(I-\varepsilon B)^{-1}\le\exp(2\varepsilon\mathop{\mathrm{tr}} B)$. With $D_\theta=\mathop{\mathrm{diag}}(e^{i\theta_i})$, the real vector $w$ now has covariance $`V=\tfrac12\mathop{\mathrm{Re}}(D_\theta^* B' D_\theta)`$. For $p=2a-\varepsilon$, the remaining integral equals

```math
 \det(I+2pV)^{-1/2}
 \exp\left(-p h^T(I+2pV)^{-1}h\right).
```

Concavity of log determinant applied to a Hermitian matrix and its complex conjugate gives $\det(I+2pV)\ge\det(I+pB')\ge\det(I+pB)$. Replacing $p$ by $2a$ on the right costs at most $\varepsilon\mathop{\mathrm{tr}}B$ in log determinant. Also $`\|V\|_{\rm op}\le T`$ and $`\|h\|^2\ge\|u\|^2/16`$. We have proved (9) for the restricted expectation with $O(\varepsilon\mathop{\mathrm{tr}}B)$ in place of $o_T(S)$ and some absolute constant $c_1$ in place of $c$.

### Removing the restriction

We explain why a large number of coordinates causes no loss proportional to the order. Write $Y=B^{1/2}g$ for standard complex Gaussian $g$. At a fixed sample, start with no rows selected. If some coordinate of the residual after orthogonal projection of $g$ off the span of the selected row functionals has modulus greater than $\alpha$, select that row. Here the tested coordinates are those of $B^{1/2}$ times the residual. Continue until all are at most $\alpha$. The selected rows are linearly independent.

For a final set $J$ let $P_J$ be orthogonal projection onto the span of the conjugate transposes of those rows. Gram–Schmidt in the selection order gives

```math
 \|P_J g\|^2\ge\sum_{i\in J}\alpha^2/B_{ii}.
 \tag{11}
```

Each new normalized direction has squared coefficient at least the corresponding summand, because the squared norm of the new row after projection is at most $B_{ii}$. Zero rows are never selected. The event in (11) and the terminal bound on $B^{1/2}(I-P_J)g$ depend on the set alone. Thus we may sum upper bounds over unordered sets, using just these two necessary conditions. No Gaussian independence conditional on an adaptive selection is assumed.

For a fixed set, $P_Jg$ and $(I-P_J)g$ are independent. Given the first, absorb $y=B^{1/2}P_Jg$ into the shift. Apply the restricted estimate to the second with covariance $B_J=B^{1/2}(I-P_J)B^{1/2}$. We have

```math
 \log\det(I+2aB)-\log\det(I+2aB_J)\le |J|\log(1+2T)
```

by the rank and norm of the positive difference. Also

```math
 \sum_i(|x_i+y_i|-1)^2
 \ge\tfrac12\sum_i(|x_i|-1)^2-\|y\|^2,\qquad
 \|y\|^2\le T\|P_Jg\|^2 .
```

Decrease $c_1$ to at most $1/4$. The exponential cost of the shift is at most $`\exp(\|P_Jg\|^2/4)`$. On (11) its integral is bounded by

```math
 2^{|J|}\exp\left(-\sum_{i\in J}\alpha^2/(4B_{ii})\right),
```

using $`\mathbb E\exp(\|P_Jg\|^2/2)=2^{|J|}`$. Summing the resulting factors over sets costs at most

```math
 \prod_{i:B_{ii}\gt0}\left(1+2\sqrt{1+2T}\,e^{-\alpha^2/(4B_{ii})}\right)
 =\exp(o_{T,\alpha}(S)).
```

Indeed $e^{-\alpha^2/(4t)}\le C_\alpha t^2$ for $t\gt0$ and $\sum_i B_{ii}^2=o(S)$. For each fixed $T$, first take the sequence limit and then let $\alpha$ decrease to zero. The earlier cost $O(\varepsilon\mathop{\mathrm{tr}}B)$ divided by $S$ vanishes in these limits. This proves (9) with $c=c_1/2$.

## Combining the two estimates

Split $`C=B+C_>`$ by eigenvalues at threshold $T$, with $B$ the part at most $T$. By (5), $B\preceq (1+T)G$, so it satisfies all the conditions of (9). Decompose $Z=X+Y$ independently with covariances $`C_>`$ and $B$. Apply (9) conditional on $X$, then (7) with $b=c/(1+T)$ to $X$. To replace $2a$ by 2 in the determinant in (9), use
$`\log\det(I+2B)-\log\det(I+2aB)\le4\eta\mathop{\mathrm{tr}}(B(I+B)^{-1})\le4\eta S`$
by $2a\ge1$ and (5). The resulting determinants multiply since the two covariances have orthogonal ranges. With $`k_T=\mathop{\mathrm{rank}}C_>`$ this proves

```math
 \log\mathcal I+\tfrac12\log\det(I+2C)
 \le 2\eta S+o_T(S)+O\left(k_T\log(2+S/k_T)+k_T\log(1+T)\right).
 \tag{12}
```

The constant in the last term is absolute. The contribution is zero for $k_T=0$.

It remains to justify a threshold with sufficiently small error even when there is an eigenvalue on the scale of the order. We have

```math
 \log\det(I+C)
 =\log\det(I+\eta\sqrt G D\sqrt G)-\log\det J_0
 \le\log n+\Lambda+3\eta S .
```

The largest eigenvalue of $C$ is at least $n/(\eta S)$ by testing its inverse on the constant unit vector in the range of $G$. Therefore the sum of $\log(1+\lambda)$ over all the other eigenvalues of $C$ is $O(S)$ when $\Lambda=O(S)$. In particular

```math
 \sum_{j\ge1}(k_{2^j}-1)_+=O(S).
```

For each fixed positive integer $q$, some $1\le j\le q$ satisfies $`j(k_{2^j}-1)_+\le C S/(\sum_{l=1}^q 1/l)`$ by averaging. In (12) the little-oh bound holds simultaneously for these finitely many choices of $T=2^j$. Divide by $S$ and pass first to the limsup along the sequence, then to $q\to\infty$. Both terms involving $k_T$ vanish since $x\log(2+1/x)\to0$ at zero. This proves the sharp form of (4), and hence (2).
