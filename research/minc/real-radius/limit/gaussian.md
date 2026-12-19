# A Gaussian estimate uniform up to the top singular value

This proves [estimate (2) and the conditional bound for (1)](README.md#a-uniform-perturbation-estimate). A standard complex Gaussian has density $\pi^{-1}e^{-|z|^2}$ on the plane. Proper complex Gaussians below are complex linear images of independent standard ones. Positive absolute constants denoted by $c,C$ can change from line to line.

## Transverse noise

Let $x\in\mathbb C^n$ be deterministic, and let $Y$ be a mean-zero proper complex Gaussian of real covariance $K\succeq0$, where $Kx=0$. Define

```math
 D(x)=\sum_i (|x_i|-1)^2,\qquad \tau=\|K\|_{\rm op},\qquad V=\|K\|_F.
```

For $\tau$ smaller than an absolute constant,

```math
 \mathbb E\prod_i |x_i+Y_i|^2
 \le C\exp\{\|x\|^2-n-cD(x)+CV^2\}.
 \tag{3}
```

We refine the [shifted Gaussian estimate](../hilbert_schmidt_limit.md#a-shifted-gaussian-estimate). Let $h$ be the convolution of $\log|z|^2$ with a fixed smooth radial probability density supported in $|z|\lt1/4$. Subharmonicity gives $h\ge\log|z|^2$ and equality for $|z|\ge1/4$. Derivatives of orders one through four are bounded. In real coordinates,

```math
 \begin{aligned}
 h(z)&\le |z|^2-1-c(|z|-1)^2,
 \\ |\Delta h(z)|&\le C (|z|-1)^2,\qquad
 \|\nabla h(z)-2z\|\le C\big||z|-1\big|.
 \end{aligned}
```

Outside the smoothing disk use $\log r\le r-1$ and differentiate $\log|z|^2$. Inside, $h\le\log(1/4)\lt-1$, and the derivative bounds suffice.

Write $Y=Tg$ in real coordinates with $g$ standard real Gaussian and $TT^T$ consisting of two copies of $K/2$. Set $H=\sum_i h(x_i+Y_i)$ and $q_i=K_{ii}$. Expanding each isotropic marginal through degree three, with quadratic contribution $q_i\Delta h(x_i)/4$, gives

```math
 \mathbb E H\le\|x\|^2-n-(c-C\tau) D(x)+C V^2.
```

The fourth moments sum to $2\sum q_i^2\le2 V^2$. The expected gradient of each summand in its two original coordinates is $\nabla h(x_i)+O(q_i)$. Crucially $T^T x=0$, so we can subtract $2x$ from this list before applying $T^T$. Thus

```math
 \|\mathbb E\nabla_g H\|^2\le C\tau(D(x)+V^2).
```

The Hessian in $g$ is $T^T M T$ with $M$ block diagonal of bounded operator norm. Its operator norm is $O(\tau)$ and its Frobenius norm is $O(V)$ by Schatten Hölder. Gaussian Poincaré on the components of the gradient gives

```math
 \mathbb E\|\nabla_g H\|^2\le C(\tau D(x)+V^2).
```

Use the rotation argument in the linked estimate. For an independent copy $g'$ first apply Jensen to the centering by $\mathbb E H$. Write $H(g)-H(g')$ as the integral of a directional derivative along the quarter-circle rotation of the pair. Jensen over the angle, followed by Gaussian integration of the independent velocity, yields

```math
 \mathbb E e^{H-\mathbb E H}\le
 \mathbb E\exp(\pi^2\|\nabla_g H\|^2/8).
```

The same argument with scalar multiples of $`G=\|\nabla_g H\|`$ gives $\Pr(G\gt\mathbb E G+t)\le\exp(-ct^2/\tau^2)$ since $G$ is $C\tau$-Lipschitz. One can smooth the norm at zero and pass to the limit. For sufficiently small $\tau$ this bounds the last exponential moment by $2\exp(C\mathbb E G^2)$ using $G^2\le2(\mathbb E G)^2+2(G-\mathbb E G)_+^2$. The zero covariance case is immediate. Decrease the upper bound on $\tau$ to absorb $C\tau D(x)$, proving (3).

## A disk integral

Let $u$ be a real unit vector orthogonal to $\mathbf1$. For $z=x+iy$ in the disk $|z|\le\sqrt n$ put

```math
 r=|z|,\quad a=\sqrt{1-r^2/n},\quad
 D_u(z)=D(a\mathbf1+zu),\quad
 m=\sum_i u_i^3,\quad P(z)=2ax+mr^2.
```

For $0\le h\le1$ and any fixed $c\gt0$, with planar area measure $dA$,

```math
 \int_{r\le\sqrt n} e^{-h r^2-cD_u(z)}\,dA(z)
 \le C_c\min\{\sqrt n,h^{-1/2},\|u\|_\infty^{-1}\}.
 \tag{4}
```

At $h=0$ omit the middle bound. Write $b_i=|a+u_i z|$. Because $P=\sum_i u_i(b_i^2-1)$, Cauchy–Schwarz gives

```math
 |P|^2\le D_u\sum_i u_i^2(b_i+1)^2\le D_u(8+2D_u).
```

Consequently $e^{-cD_u}\le C_c e^{-c'|P|}$ for some $c'\gt0$.

For a point chosen uniformly in the full disk,

```math
 \left(2ax/\sqrt n,\ 2ay/\sqrt n,\ 1-2r^2/n\right)
```

is uniform on the unit sphere in three dimensions. Indeed its longitude is uniform and its height is independent uniform on $[-1,1]$. Thus $P$ is uniform on an interval of length $2\sqrt{n+n^2 m^2/4}$, by rotation invariance. In particular

```math
 \int_{r\le\sqrt n} e^{-c'|P|}\,dA
 \le C_c\,\frac n{\sqrt{n+n^2m^2/4}}\le C_c\min(\sqrt n,1/|m|).
```

Use the infinite convention at $m=0$. On a smaller disk of radius $R$ the integral is at most $C_c R$. Indeed, for $R\ge\min(\sqrt n,1/|m|)/8$ use the full disk bound. Otherwise $\partial_x P=2a-2x^2/(na)+2mx\ge1$, so integrate first along horizontal lines. Decomposition at radii $2^j h^{-1/2}$ for $j\ge0$ now gives the second bound of (4). Finally $`D_u\ge(r\|u\|_\infty-2)_+^2`$ by any coordinate of maximum modulus. The same decomposition at radii $`2^{j+2}/\|u\|_\infty`$, keeping half the exponent for this tail, gives the third bound.

## Two leading coordinates

Let $s\in[1/2,1]$, and let $Q$ be positive semidefinite, real, of Frobenius norm at most one, annihilating $\mathbf1$ and $u$. For independent standard complex Gaussian scalars $A,B$ and independent mean-zero proper noise $Y$ with covariance $\eta Q$, the permanent of $J+suu^T+\eta Q$ is

```math
 \mathbb E\prod_i\left|A/\sqrt n+\sqrt s\,B u_i+Y_i\right|^2 .
```

This is complex Gaussian pairing, or direct integration of monomials. Put $`B'=\sqrt s\,B`$ and $w=|A|^2+|B'|^2$. Relative to two independent standard complex coordinates the pair $(A,B')$ has density multiplier

```math
 s^{-1}\exp(-(s^{-1}-1)|B'|^2).
```

In the reference law $w$ has density $we^{-w}$ on the positive axis. After removal of the phase of $A$, which preserves the noise law, the leading vector is

```math
 \sqrt{w/n}\,(a\mathbf1+zu),
```

where $z$ is uniform on the disk in (4), independent of $w$. Indeed $|B'|^2/w$ is uniform on $[0,1]$ under the reference law and the relative phase is uniform. Here $|B'|^2=w|z|^2/n$.

If $w\ge n/4$, take $\eta$ sufficiently small and apply (3) with covariance $n\eta Q/w$. The deterministic vector $a\mathbf1+zu$ has squared norm $n$ and lies in its kernel. At fixed $A,B'$ we obtain the bound

```math
 C (w/n)^n\exp(-cD_u(z)).
 \tag{5}
```

The same argument applies to the conditional geometric mean of two such products for $u,v$ with separate transverse covariances, retaining the exponential for either one with $c$ halved. The density multiplier is bounded by $2\exp(-(1-s)|z|^2/4)$. After division by $d_n$, the radial integral extended to all $w$ contributes

```math
 \frac1{n!}\int_0^\infty w^{n+1}e^{-w}\,dw=n+1 .
```

The disk measure is divided by $\pi n$. Apply (4) with $h=(1-s)/4$.

For $w\lt n/4$, the conditional product moment with fixed direction is nondecreasing in $w$. Expand its holomorphic product in homogeneous degrees in $Y$ and use circular symmetry. This gives a polynomial in $w$ with nonnegative coefficients. Hence (5) at $n/4$ bounds the moment by $C4^{-n}$. The same bound holds for the geometric mean. The density multiplier is at most two and $d_n\ge e^{-n}$, so this contributes at most an absolute constant after normalization. These bounds prove (2) and its conditional version.
