# The exact order on the random path examples

For [Bandeira's Open Problem 11](https://ems.press/content/serial-article-files/49476#page=12), the [random path construction](paths.md) has, with probability tending to one, cost ratio

```math
 \frac{\gamma_+(A)}{\sum_{u,v}|A_{uv}|}
 \asymp\frac{n}{(\log n)^3\log\log n}
 \tag{1}
```

over both fields. Here $n=(T+1)bN$, $N=2^p$ and $T=3m+1\asymp p$ as in that construction. The assertion concerns the particular distribution of examples there. The [general upper bound](README.md) is still $O(n/(\log n)^2)$.

The lower estimate in (1) is [already proved](paths.md). We give a matching upper bound. The previous elimination at fixed times lost a factor of $\log T$. Instead use independent random times in short windows. Averaging spreads the difficult part of the matrix across many bases. A nonlinear function of a Gaussian reduces the cost by the logarithmic factor. A small diagonal set aside at the start pays for the covariance error.

## A Gaussian estimate

Write $B\succeq0$ for a real matrix, $v_i=B_{ii}$, and $\rho_{ij}=B_{ij}/\sqrt{v_i v_j}$ on the positive diagonal, with zero elsewhere. Take an odd positive integer $k$ and put $K=2^{k+1}/k$. If

```math
 K\max_i \sum_j \sqrt{v_i v_j}\,|\rho_{ij}|^3\le d,
 \tag{2}
```

then, in dimension $n$,

```math
 \gamma_+(B+dI)
 \le \frac{(\sum_i\sqrt{v_i})^2}{k}
       +K\sum_{i,j}\sqrt{v_i v_j}\,|\rho_{ij}|^2+2nd .
 \tag{3}
```

Let $\mu_j$ be the $`j`$th moment of a standard real Gaussian. Use

```math
 f(z)=\frac{z^k}{\mu_{k+1}},\qquad
 g(z)=\frac{\sqrt k\,z^{k-1}+z^{k+1}/\sqrt k}{2\mu_{k+1}} .
```

Then $|f|\le g$, $\mathbb E[Z f(Z)]=1$ and $\mathbb E g(Z)=1/\sqrt k$, since $\mu_{k+1}=k\mu_{k-1}$. Also $\mathbb E g(Z)^2\le K$. Indeed $g$ is $1/\sqrt k$ times the average of two even monomials divided by their means. For such a monomial of degree $2a$, the second moment after normalization is

```math
 \frac{\mu_{4a}}{\mu_{2a}^2}
 =\binom{4a}{2a}\bigg/\binom{2a}{a}\le 2^{2a},
```

by expanding the numerator as a sum of squares of binomial coefficients of order $2a$.

For standard Gaussians $Z,W$ of correlation $\rho$, the moment $\mathbb E[f(Z)f(W)]$ is an odd polynomial in $\rho$ with nonnegative coefficients. Its linear coefficient is $k^2\mu_{k-1}^2/\mu_{k+1}^2=1$. Similarly $\mathbb E[g(Z)g(W)]$ is an even polynomial with nonnegative coefficients and constant term $1/k$. These statements follow by extracting moments from $\exp((s^2+t^2)/2)\exp(\rho st)$. At $\rho=1$ both polynomials are at most $K$. Thus

```math
 \left|\mathbb E[f(Z)f(W)]-\rho\right|\le K|\rho|^3,\qquad
 \mathbb E|f(Z)f(W)|\le 1/k+K|\rho|^2 .
```

Use jointly standard Gaussians of correlations $\rho_{ij}$ on the positive diagonal and take $X_i=\sqrt{v_i} f(Z_i)$, setting other entries to zero. Write $\mathbb E XX^T=B+R$. Its cost $`\mathbb E\|X\|_1^2`$ is bounded by the first two terms in (3). By (2) every absolute row sum of $R$ is at most $d$, so $dI-R$ has nonnegative diagonal and is diagonally dominant. Factor each off-diagonal pair with a multiple of $e_i\pm e_j$ and use singleton factors for the remaining diagonal. Their total cost is at most twice the trace, at most $2nd$ because $R_{ii}\ge0$. The latter follows from Cauchy–Schwarz and $\mathbb E[Z f(Z)]=1$.

This argument permits finite decompositions. For any random vector with finite positive expected cost, divide it by its $\ell_1$ norm where nonzero and weight its law proportionally to that norm squared. The normalized second moment belongs to the convex hull of the rank-one matrices from the unit $\ell_1$ sphere. This hull is compact in finite dimensions and each point is a finite convex combination. Rescaling recovers the original second moment and cost. Zero cost is immediate.

## A spreading property

Use the [notation of the construction](paths.md#parameters-and-changes-of-basis), including $O_t$ for the block diagonal map of the $b$ copies from original to transported coordinates at time $t$. Assume the endpoint angle bound in (1) of that proof. Also assume that on each mixing arm, $0\le t\le m$ and $2m+1\le t\le T$, for every vector $u$ of norm at most one,

```math
 \sum_t \|O_t^T u\|_3^3\le C .
 \tag{4}
```

Both hypotheses hold with probability tending to one. For (4), the transposed partial products on an arm, ordered from its identity or sign end, have independent steps in reverse order, transposed. These have the same law as the original steps. A fixed diagonal sign at the input is harmless by uniformity. Apply [the uniform count (4)](mixing.md#uniform-spreading-and-a-cut-with-independent-signs) to each copy. For entries of magnitude between $1/\sqrt r$ and $\sqrt{2/r}$ the contribution to the cube sum is at most $C(r^{-1/2}+m/\sqrt N)$ for each dyadic $1\le r\le N$. Sum over scales and add at most $m/\sqrt N$ for the smaller entries and one for the last time. This is bounded since $m=O(p)$ and $N=2^p$.

## Moving the retained times

Write $\lambda=1/(100T^2)$. Reserve the diagonal $\lambda I$ of our positive definite matrix $A$. In transported coordinates $A-\lambda I$ has form

```math
 E(y)=\sum_{t=0}^{T-1}\|y_{t+1}-y_t\|^2+
 \frac{\|(I-P)y_0\|^2+\|(I-Q)y_T\|^2}{T}
 -2\lambda\sum_{t=0}^T\|y_t\|^2 .
```

Write $E_0$ for this form without the negative term. The [coercivity estimate](paths.md#a-positive-definite-matrix-of-small-entrywise-norm) gives $`\sum_t\|y_t\|^2\le20T^2 E_0(y)`$ and $`\max_t\|y_t\|^2\le20T E_0(y)`$. In particular $E\ge(3/5)E_0$.

Choose a fixed number of interior times on each arm, dividing the arm into nearly equal lengths between $cT$ and $p/10$ for a sufficiently small fixed $c>0$. This is possible since $m/p$ tends to a fixed large constant. There are $q=O(1)$ chosen times in total, with knot positions denoted by $s_1,\ldots,s_q$. Allow each to move to the right independently by any integer from zero to $h-1$, where

```math
 h=\lfloor T^{7/8}\rfloor .
```

For sufficiently large $p$ the windows are disjoint and contained in the mixing arms. All gaps including the two end gaps have length at least $cT/2$. Between successive knots, including the long central gap, and from an endpoint to its nearest knot, there are at most $p/2$ steps that mix pairs. The central gap crosses a long stretch with only identities or diagonal signs.

For positions $s$ let $S(s)$ be the Schur complement on those times in transported coordinates. Its form is the minimum of $E$ with the retained values fixed. We have, with constants uniform in all choices,

```math
 \frac{c_1}{T}I\preceq S(s)\preceq\frac{C_1'}{T}I,\qquad
 \|S(s)-S(s')\|\le C_2'\frac h{T^2}.
 \tag{5}
```

The lower bound follows from the maximum estimate and bounded $q$. For the upper bound linearly interpolate the prescribed vectors, continuing constantly in the outer gaps, and drop the negative term.

For the variation bound first retain both endpoints as well. On a gap of length $l$ with values $a,b'$ at its ends, give half weight to the two end masses in the negative term. Write $\cos\theta=1-\lambda$, $0\lt\theta\lt\pi/2$. Minimization on this gap gives

```math
 \sin\theta\left(\cot(l\theta)(\|a\|^2+\|b'\|^2)
             -2\csc(l\theta)\langle a,b'\rangle\right).
```

Indeed the interior recurrence is $`y_{j-1}+y_{j+1}=2\cos\theta\,y_j`$ with solution $(\sin((l-j)\theta)a+\sin(j\theta)b')/\sin(l\theta)$. In the energy only the two end terms remain after applying the recurrence. Add the original boundary penalties and the remaining half masses at times zero and $T$. Since $\theta\asymp 1/T$ and $l\theta$ is bounded away from zero and $\pi$, all coefficients are $O(1/T)$ with derivatives in $l$ of order $O(1/T^2)$. The enlarged form has the same lower bound up to a constant, by the maximum estimate. Its minimizing endpoint values thus have norm bounded by a constant times the norm of the fixed data, using also the upper bound. Testing each form on the other's minimizer proves (5). The formula also shows that all diagonal blocks of $S(s)$ are scalar identities except at the first and last knot, where they are linear combinations of $I,P$ and of $I,Q$ respectively, by eliminating the endpoints.

Fix the initial positions $s^0$ and put $S_0=S(s^0)-C_2'h I/T^2$. For large $p$,

```math
 \frac{c_1}{2T}I\preceq S_0\preceq S(s),\qquad
 \|S(s)-S_0\|\le 2C_2'h/T^2 .
 \tag{6}
```

Embed retained data into the original coordinates by $V_s$, placing the $`j`$th vector at time $s_j$ after applying $O_{s_j}^T$. Take the uniform independent choices of positions, and let $U=\mathbb E V_s$. Thus $U$ spreads each vector across its window with weight $1/h$ in the indicated bases.

## Separating the cheaper terms

For fixed $s$ write $A-\lambda I=M_s+V_s S(s)V_s^T$ by Schur elimination. As in [the fixed-time proof](paths.md#an-upper-bound-specific-to-these-examples), $M_s$ is positive semidefinite. Averaging gives the exact identity

```math
 \begin{aligned}
 A={}& \mathbb E M_s
 +\mathbb E V_s(S(s)-S_0)V_s^T
 \\ &+\mathbb E(V_s-U)S_0(V_s-U)^T
 +U S_0 U^T+\lambda I .
 \end{aligned}
 \tag{7}
```

1. $M_s$ splits over the eliminated gaps. In coordinates at one end of a gap the interior block and its couplings separate over spatial indices. In an outer gap use coordinates at the original endpoint. There the boundary projection averages copies and only couples the $b$ copies of each spatial index. Thus the factors on each gap can be taken on at most $b(T+1)2^{p/2}$ coordinates after rotating back. This follows by factoring the positive term $`A'_{:,I}(A'_{I,I})^{-1} A'_{I,:}`$ for each eliminated block $I$ of $A'=A-\lambda I$, with the rotations just described.
2. By (6), the second term before averaging has rank at most $qbN$, trace at most $C N h/T^2$ and is supported on $qbN$ coordinates. Its cost is $O(N^2 h/T^2)$.
3. The third term has no contributions between different windows, by independence and centering. For a single window only the corresponding diagonal block of $S_0$ is used. Factor a scalar block in the standard transported basis. At the first and last windows use bases at the original endpoints, where the exceptional projections average copies. In those bases the block splits over spatial indices, as each projection acts only on the $b$ copies. After applying $V_s-U$, each such factor has support at most $bh2^{p/2}$.

All terms in (7) are positive semidefinite. The first and third have total trace $O(NT)$. A factor on at most $a$ positions costs at most $a$ times its squared Euclidean norm. Consequently the total cost of the first three terms is

```math
 O(N T^2 2^{p/2}+N^2 h/T^2)=o(N^2/(T\log T)).
```

## The spread covariance

Apply (3) with $B=US_0U^T$ and $d=\lambda$. On the $qbNh$ active coordinates, $v_i\asymp 1/(Th^2)$ by (5) and (6). For fixed $i$ and any one target window, the correlations with that window are, up to uniformly bounded coordinate multipliers, the vectors $O_t^T u$ for a **single** bounded vector $u$ over all times of the window. Indeed if $i$ is at time $l$ in window $a$, its column restricted to time $t$ in window $j$ is

```math
 h^{-2} O_t^T (S_0)_{ja} O_l e_i ,
```

where $e_i$ here denotes the spatial unit vector in its slice. Multiply the middle block by $T$ to get a bounded operator and use the two diagonal normalizations. Thus (4) and orthogonality give

```math
 \max_i\sum_j|\rho_{ij}|^3=O(1),\qquad
 \max_i\sum_j|\rho_{ij}|^2=O(h).
```

Choose odd $k\asymp\log T$ with $K\le\sqrt T$. The left side of (2) is $O(\sqrt T/(Th^2))=o(T^{-2})$, so the reserved diagonal suffices. Formula (3) gives

```math
 \gamma_+(B+\lambda I)
 \le O\left(\frac{N^2}{T\log T}+\frac{N}{\sqrt T}+\frac NT\right).
```

Together with (7) this gives $\gamma_+(A)=O(N^2/(T\log T))$. The entrywise norm is of order $NT$, and $n\asymp NT$. This proves (1). The upper bound uses real factors and therefore applies to complex decompositions too.

This [research note](https://github.com/1337isnot1337/solved-conjectures/issues/1513) has author checks only. No Lean verification or independent review. The argument uses the uniform spreading event of the particular path distribution. An arbitrary positive semidefinite matrix need not have this structure.
