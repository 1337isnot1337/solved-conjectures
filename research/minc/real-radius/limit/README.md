# Signed perturbations with a singular value close to one

**Partial theorem for [issue 141](https://github.com/1337isnot1337/solved-conjectures/issues/141), 12 December 2026.** Let $J$ have every entry $1/n$ and $d_n=n!/n^n$. Write

```math
 P_n(X)=\frac{\mathop{\mathrm{per}}(J+X)}{d_n},
 \qquad R(X)=\sum_{k=0}^n\sigma_k(X),
```

where $\sigma_k$ sums the permanents of the $k$ by $k$ submatrices, including $\sigma_0=1$. A real matrix $X$ is centered if all row and column sums vanish. No sign condition is imposed on $J+X$.

**Theorem.** There are absolute $\epsilon,c\gt0$ such that every centered $X$ of every order satisfying

```math
 \|X\|_F\le1,\qquad \|X\|_{\rm op}\ge 1-\epsilon
```

obeys $P_n(X)\ge1+c$ and $R(X)\ge1+c$. Moreover both quantities tend to infinity along any sequence in this ball where the operator norm tends to one and the largest Euclidean row and column norms tend to zero.

**Consequence.** There is an absolute $a\gt0$ such that both inequalities $P_n(X)\ge1$ and $R(X)\ge1$ hold strictly off zero in the whole centered unit Frobenius ball when every row and column has Euclidean norm at most $a$. This version has no spectral gap hypothesis and permits unbounded rank. The constants in these statements are nonexplicit.

[Lavi's Conjecture 1.3](https://hexagonmath.org/pdf/2612.00614v1#page=2) asks whether the sharp radii in [Sinkhorn's problem](https://yair-lavi.com/mincs-list/problem-13/index.html) tend to one. By Lavi's Theorem 6.1 this is equivalent to $R(X)\ge1$ for every centered matrix of Frobenius norm below one. The theorem here excludes one endpoint as a source of counterexamples. A failure would still be possible at intermediate operator norm with a row or column of appreciable size. See the [sources, checks and scope](audit.md).

## A uniform perturbation estimate

Take real centered unit vectors $u,v$, a real centered matrix $E$ with $E^Tu=0$ and $Ev=0$, and $1/2\le s\le1$. Use the ordinary Euclidean vector norm throughout unless a different norm is marked. Put

```math
 L=\min\{\sqrt n,(1-s)^{-1/2},\|u\|_\infty^{-1},\|v\|_\infty^{-1}\}
```

with the second term infinite at $s=1$. For $`\|E\|_F`$ smaller than an absolute positive constant,

```math
 \left|P_n(suv^T+E)-P_n(suv^T)\right|\le C L\|E\|_F .
 \tag{1}
```

The [Gaussian estimate](gaussian.md) proves the following bound. For a real positive semidefinite matrix $Q$ of Frobenius norm at most one annihilating both $\mathbf1$ and $u$, and a sufficiently small absolute $\eta\gt0$,

```math
 P_n(suu^T+\eta Q)\le
 C\min\{\sqrt n,(1-s)^{-1/2},\|u\|_\infty^{-1}\}.
 \tag{2}
```

We use in fact the pointwise estimate in that proof to keep the smaller of the two localization bounds in (1).

If $E\ne0$, take a singular value decomposition $`E/\|E\|_F=U D V^T`$ on its positive singular values. The columns of $U$ are orthogonal to $\mathbf1,u$, those of $V$ to $\mathbf1,v$. Set $Q_u=U D U^T$, $Q_v=V D V^T$. Define the polynomial

```math
 p(t)=P_n(suv^T+t U D V^T).
```

For $|t|=\eta$ take independent standard complex Gaussian variables $a,b$ and an independent vector $g$ of such variables. The two lists

```math
 \begin{aligned}
 Z&=a\mathbf1/\sqrt n+\sqrt s\,b u+(t/\sqrt\eta) U D^{1/2}g,
 \\ W&=a\mathbf1/\sqrt n+\sqrt s\,b v+\sqrt\eta\,V D^{1/2}g
 \end{aligned}
```

have cross covariance $J+suv^T+t U D V^T$. Complex Gaussian pairing gives $p(t)=d_n^{-1}\mathbb E\prod_i Z_i\overline{W_i}$. Apply Cauchy–Schwarz **conditional on** $a,b$. For each list the transverse covariance is $\eta Q_u$ or $\eta Q_v$. The geometric mean of the two bounds in [the integration argument](gaussian.md#two-leading-coordinates) retains the full form of either angular loss with its exponent halved. In particular choosing the vector of larger maximum norm gives $|p(t)|\le C L$. For $`\|E\|_F\le\eta/2`$, Cauchy's estimates and the geometric series give (1), absorbing $2/\eta$ into $C$.

## Proof of the theorem

Choose a top singular term $suv^T$ of $X$ and take $E=X-suv^T$. As $s\to1$,

```math
 \|E\|_F\le\sqrt{1-s^2},\qquad
 L\|E\|_F\le\sqrt2.
```

If either maximum coordinate norm is bounded below by a positive constant the error in (1) tends to zero. The [signed rank-two monotonicity theorem](../signed_rank_two_unit_ball.md) gives

```math
 P_n(suv^T)\ge P_n((3/8)uv^T)>1+(3/8)^2/1000
```

by [Lavi, Theorem 1.1](https://hexagonmath.org/pdf/2612.00614v1#page=2).

If both maximum coordinate norms tend to zero, then $n\to\infty$. For every fixed $0\lt r\lt1$, the same monotonicity and the [Hilbert–Schmidt limit](../hilbert_schmidt_limit.md) give

```math
 \liminf P_n(suv^T)\ge \lim P_n(ruv^T)=(1-r^2)^{-1/2}.
```

Letting $r$ increase to one proves divergence. The bounded error in (1) preserves it. This proves the claimed divergence for $P_n$ because the top singular vectors have coordinates bounded by the corresponding row or column norms divided by $s$. It also proves the first assertion for $P_n$, say with $c=(3/8)^2/2000$. Otherwise choose failures with $s\to1$ and pass to one of the two subsequences just treated.

For a fixed $X$ of order $n$, pad with zero rows and columns to order $N$. Write $X^{(N)}$ for the new centered matrix. It has the same operator and Frobenius norms, and

```math
 P_N(X^{(N)})=\sum_{k=0}^n\frac{N^k(N-k)!}{N!}\sigma_k(X)
 \longrightarrow R(X).
```

This expansion follows by specifying which entries use the perturbation. Thus the uniform gap holds for $R$ as well. For the divergence statement pad each matrix far enough that the difference is at most one. Padding preserves the largest row and column norms.

## Proof of the consequence

For $`\|X\|_F\le3/8`$, Lavi's bound gives $`P_n(X)\ge1+\|X\|_F^2/1000`$. For $`\|X\|_F\ge3/8`$ there is a uniform gap above one if all the row and column norms are sufficiently small. Otherwise take a sequence with those norms tending to zero and with $\limsup P_n(X)\le1$. Its order must grow. By the theorem we can assume $`\|X\|_{\rm op}\lt 1-\epsilon`$. The Hilbert–Schmidt limit gives

```math
 P_n(X)=\det(I-X^TX)^{-1/2}+o(1)
 \ge \exp(\|X\|_F^2/2)+o(1),
```

a contradiction. Padding again gives the result for $R$.

## A complementary reduction

The [matching formulation](matching.md) removes both line sum constraints from the limit problem. It gives the sharp bound for a rectangular matrix of nonpositive edge weights and a centered example showing why arbitrary signed rays need not be monotone.

### A one-sided extension

The [one-sided theorem](one-side.md) removes the column hypothesis entirely when the row norms tend uniformly to zero, and vice versa. Its [Gaussian inequality](phase.md) treats any covariance of trace at most one. A counterexample must have both a large row and a large column.

### A uniform entry bound

The [block approximation and entry theorem](entries.md) allow large row and column norms simultaneously. The sharp limiting radius still holds under one fixed absolute bound on the magnitude of each perturbation entry. A violation of the unrestricted limit criterion requires a single large entry.
