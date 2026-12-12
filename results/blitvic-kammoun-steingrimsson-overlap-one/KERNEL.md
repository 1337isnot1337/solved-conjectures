# The fixed-boundary kernel and its tilted counts

Use (3)–(7) of [the range theorem](FROM-ZERO.md). In particular $v$ has integral one, is nonnegative, absolutely continuous and unimodal, and has maximum at most $1+p/c$. Put

```math
 G(z)=\sum_{n\ge0} G_n z^n,\qquad R(q)=(cq)^c,\qquad
 W(q)=p(q+2).
```

The bounded weights and the simplex volume prove entire convergence.

## 1. A finite determinant approximation

The kernel $J(y,x)$ is totally nonnegative for increasing row and column coordinates. The step kernel $\mathbf1_{y>x}$ has this property by subtracting consecutive nested rows, and its $c$-fold integral composition on $[0,1]$ is $J$. Composition preserves the property by Cauchy–Binet, for example using finite Riemann sums.

For interior coordinates form

```math
 D(y,x)=\frac{J(y,0)J(1,x)}{J(1,0)}-J(y,x).
```

All minors are nonnegative. Adjoin the row at 1 last and the column at 0 first to the corresponding $J$ minor. Moving the first column to the end and taking a Schur complement at $J(1,0)$ gives two cancelling signs for a minor of order $k$, each $(-1)^k$. The bordered determinant is thus $J(1,0)$ times the $D$ minor. For $0\lt x_1\lt\cdots\lt x_k\lt1$, the principal minor is exactly

```math
 \det D[x_1,\ldots,x_k]=J(1,0)^{-1}
 J(x_1,0)J(x_2,x_1)\cdots J(1,x_k),
```

since the bordered matrix is lower triangular. Here $J(x,x)=0$.

On a uniform grid of interior midpoints $t_i$ of mesh $\delta$, let $A$ have entries $D(t_i,t_j)v(t_j)^c\delta$. This is totally nonnegative, with positive determinant since the weights are positive inside. Its eigenvalues are real and nonnegative. One short proof is to multiply on both sides by $E_\epsilon=(e^{-(i-j)^2/\epsilon})$. This matrix has strictly positive minors by positive diagonal scaling of the generalized Vandermonde matrix $((e^{2i/\epsilon})^j)$. The sign of each such determinant follows from Descartes' rule (it cannot vanish on strictly increasing positive nodes) and taking widely separated nodes. Every order of minors of $A$ has at least one positive member. Cauchy–Binet thus makes $E_\epsilon A E_\epsilon$ strictly totally positive. Apply Perron–Frobenius to each exterior power. The eigenvalues of the exterior power are products of distinct indexed eigenvalues, counting algebraic multiplicity. Uniqueness and positivity of the leading product at every order force strictly decreasing moduli and positive eigenvalues in that order. Now let $\epsilon\downarrow0$.

By the principal minor expansion, $\det(I+zA)$ converges to $G(z)$ locally uniformly as $\delta\to0$. Indeed each coefficient is the Riemann sum for (3), and the bound by a constant to the power $k$ divided by $k!$ is uniform in the mesh for fixed parameters. For $R>0$ the coefficients of $G(Rz)/G(R)$ therefore give a limit of laws of sums of independent Bernoulli variables, by factoring the finite determinants.

Consequences used below are as follows.

* The $G_n$ are positive and log-concave. For the finite products this follows also by composing their nonnegative bidiagonal Toeplitz matrices, which have nonnegative minors.
* Write $B(t)=\log G(R e^t)$ for real $t$, $\mu=B'(0)$, $V=B''(0)$. These are the mean and variance at tilt $R$. We have $|B'''(t)|\le B''(t)$ for real $t$ and

```math
 \left|\frac{G(Re^{i\theta})}{G(R)}\right|
 \le e^{-V(1-\cos\theta)},\qquad
 \frac{G(Re^{i\theta})}{G(R)}
 =\exp(i\mu\theta-V\theta^2/2+O(V|\theta|^3))\quad (|\theta|\le1/2). \tag{K1}
```

Indeed the second and third derivatives for one tilted Bernoulli law of success probability $r$ are $r(1-r)$ and $r(1-r)(1-2r)$. For characteristic functions use $|1-r+re^{i\theta}|^2=1-2r(1-r)(1-\cos\theta)$. The third derivative of the logarithm of this characteristic function for $|\theta|\le1/2$ is bounded by an absolute constant times $r(1-r)$, since the denominator stays away from zero. These estimates add and pass to the limit, with convergence of all derivatives at real tilts by local uniform convergence.

## 2. Growth estimates with absolute constants

For all $q>0$, $|\theta|\le\pi$,

```math
 \begin{aligned}
 \log G(R(q))&=cq+O(c\log W(q)),
 \\ |G(R(q)e^{i\theta})|&\le W(q)^{O(c)}\exp(cq\cos(\theta/c)).
 \end{aligned} \tag{K2}
```

To see this, $G(z)=Y(1)/J(1,0)$ where $Y^{(c)}=zv^c Y$, with derivatives through order $c-2$ zero at 0 and $Y^{(c-1)}(0)=1$. This follows by iteration with the free kernel $J$. Let $\lambda=cq$, $\zeta=\lambda e^{i\theta/c}$, $U=v+1/\lambda$. In the coordinates $Z_j=Y^{(j)}/(\zeta U)^j$ for $0\le j\lt c$, the main matrix is $\zeta U P$, with $P$ the cyclic shift towards index zero. The error consists of diagonal entries $-jU'/U$ and a last-row first-column entry $\zeta U((v/U)^c-1)$ of modulus at most $c$. The integral of $|U'|/U$ is at most $2\log(1+\lambda\max v)$ by unimodality. Since $P$ is normal, the largest eigenvalue of the Hermitian part of $\zeta P$ is $\lambda\cos(\theta/c)$. Differentiating the squared norm gives the upper bound, including $\lambda\int U=\lambda+1$, initial norm at most one, and $(c-1)!\le W(q)^{O(c)}$.

For the lower bound it suffices to consider $q\ge2$, as $G(R)\ge1$. For positive real tilt the ordinary derivative vector has nonnegative entries and each is nondecreasing throughout. On the interval $[l,r]$ where $v\ge1/\lambda$, use $U=v$ instead. The last-row error vanishes. Comparison of the nonnegative system after adding a scalar to its diagonal, or direct iteration, gives a transfer matrix entrywise at least

```math
 \exp\left(-c\int_l^r |v'|/v\right)
 \exp(\lambda' P),\qquad
 \lambda'=\lambda\int_l^r v\in[\lambda-1,\lambda].
```

The first factor is at least $W(q)^{-O(c)}$. The last coordinate of the initial vector on this interval is at least $(\lambda\max v)^{-(c-1)}$. In the entry from that coordinate to zero of the second factor take the term $(\lambda')^j/j!$ with $j\le\lambda'$ the largest integer congruent to $c-1$ modulo $c$. It is at least $e^{\lambda'}W(q)^{-O(c)}$ by Stirling's inequalities, since $\lambda'-j\lt c$. This proves (K2).

## 3. Coefficients and saddle location

First,

```math
 G_n=\frac{[p(n+2)]^{O(c)}}{(cn)!}\qquad(n\ge0). \tag{K3}
```

The upper bound for $n\ge1$ follows at $q=n$ by (K2). For the lower bound take $R=G_{n-1}/G_n=R(q)$. By log-concavity the term with index $n$ is maximal at this tilt. Its probability is at least a constant times $1/(1+\mu)$, by applying Markov's inequality at $2(1+\mu)$ and counting the integers below the cutoff. By convexity, $\mu\le B(1)-B(0)=O(q+c\log W(q))$. Thus

```math
 G_n\ge W(q)^{-C c} e^{cq}(cq)^{-cn}.
```

The minimum over $q>0$ of the right side occurs with $n\le q\le n+C$, by taking a logarithmic derivative. Also $e^{cq}q^{-cn}$ is minimized at $q=n$. This gives (K3) by Stirling. The case $n=0$ is immediate. Substitution into (5) proves (8) of [the range theorem](FROM-ZERO.md). In detail, with $r=n+1$, the numerator $\Gamma(dr+2)d^{-dr-2}$ is comparable up to absolute factors to $(dr)^{-1/2}r^{dr+2}e^{-dr}$, and likewise for $p$ in place of $d$. The extra ratio after multiplication by $c^{cn}/(cn)!$ is $[p(n+2)]^{O(c)}$ since $r\log r-n\log n=O(\log(n+2))$ with $0\log0=0$.

For $q\ge N/2$, take $R=R(q)$. Then uniformly in (6),

```math
 |\mu-q|=O(\sqrt{q\log W(q)}),\qquad V\asymp q/c. \tag{K4}
```

Indeed $B(t)=cq e^{t/c}+O(c\log W(q))$ for $|t|\le1$. Bound the derivative at zero by the two one-sided secants of length $c\sqrt{\log W(q)/q}=o(1)$ by (7). For the variance use $B(1)+B(-1)-2B(0)$, which is comparable to $q/c$ by (7). This difference is the integral of $B''$ against the triangular weight $1-|t|$ on $[-1,1]$, where $e^{-1} V\le B''(t)\le e V$ by the bound on the third derivative. This proves (K4).
