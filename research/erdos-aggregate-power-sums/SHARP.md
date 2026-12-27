# Exact weighted minimum for prefix limsups

OpenAI Codex and Cinna Davis

## The extremal problems

For any infinite sequence $`z=(z_j)_{j\ge1}`$ on the unit circle, let $`S_m(k)=\sum_{j=1}^m z_j^k`$, including $`S_0(k)=0`$. Put

```math
L_k=\limsup_{m\to\infty}|S_m(k)|,\qquad
C_k=\inf_{b\in\mathbb C}\sup_{m\ge0}|S_m(k)-b|,\qquad
B_k=\sup_{m\ge1}|S_m(k)|.
```

Here $`C_k`$ is the least radius of a disk containing all the prefixes at frequency $`k`$. A finite radius is attained since the empty prefix bounds the possible centers on each sublevel set, and the constraints are closed. Repetitions of the points are allowed.

For every integer $`q\ge2`$, define

```math
w_k=1-\frac{k}{q}\quad(1\le k\lt q),\qquad
D_q=\frac14\sum_{r=1}^{q-1}\frac{1}{\sin(\pi r/q)}.
```

**Theorem.** For each $`q`$,

```math
\min_z \sum_{k=1}^{q-1}w_k L_k
=\min_z \sum_{k=1}^{q-1}w_k C_k
=D_q. \tag{W}
```

For $`X=L`$ or $`X=C`$ the unweighted infimum satisfies

```math
\lim_{n\to\infty}\frac{1}{n\log n}
\inf_z\sum_{k=1}^n X_k=\frac{1}{2\pi}. \tag{U}
```

The logarithm is natural. The sequence may depend on the cutoff in both formulas. In (W) only frequencies below $`q`$ enter the objective. Our example attaining the first minimum has $`B_q=\infty`$. We give no formula for the minimum with Erdős’s original $`B_k`$.

## A polynomial for the regular polygon

We need a real trigonometric polynomial

```math
P(t)=\sum_{|d|\le q-2} p_d e^{idt},\qquad p_{-d}=p_d\ge0,
```

such that $`0\le |1-e^{it}|P(t)\le1`$, with equality at the upper end for $`t=2\pi r/q`$, $`1\le r<q`$. The role of these sample values will be to evaluate the diagonal contribution of a kernel exactly.

This is the circle case of an interpolation method for potential energies. H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, sections 5–6, credit V. A. Yudin for the Hermite interpolation method. See <https://arxiv.org/pdf/math/0607446#page=24> and <https://arxiv.org/pdf/math/0607446#page=26>. We give the details for the potential $`(2-2x)^{-1/2}`$ because the operator estimate below uses pointwise nonnegativity as well as nonnegative Fourier coefficients.

For $`q\ge3`$ the interpolation data here are the circle specialization of (24)–(25) in P. Boyvalenkov, P. Dragnev, D. Hardin, E. Saff and M. Stoyanova, <https://arxiv.org/pdf/1503.07228#page=12>. See also the proof of their Theorem 3.1, <https://arxiv.org/pdf/1503.07228#page=13>, and, for odd polygons, Cohn and Kumar, Lemma 9.7, <https://arxiv.org/pdf/math/0607446#page=45>. The two positivity properties enter at different steps in the prefix estimate.

Let $`T_j`$ be the Chebyshev polynomial given by $`T_j(\cos t)=\cos(jt)`$. The recurrence $`T_{j+1}(x)=2xT_j(x)-T_{j-1}(x)`$ starting from $`1,x`$ also gives $`T_j(\cosh v)=\cosh(jv)`$. Put

```math
W(x)=q+2\sum_{j=1}^{q-1}(q-j)T_j(x),\qquad
W(\cos t)=\left|\sum_{j=0}^{q-1}e^{ijt}\right|^2.
```

Thus $`0\le W(x)\le q^2`$ for $`-1\le x\le1`$, while $`W(a)>W(1)=q^2`$ for $`a>1`$. The divided difference

```math
F_a(x)=\frac{W(a)-W(x)}{(a-x)W(a)}
```

is a polynomial in $`x`$ of degree at most $`q-2`$. On the interval it lies between zero and $`1/(a-x)`$ and reaches the upper bound whenever $`W(x)=0`$.

To see the coefficient signs, take $`a=\cosh v>1`$ with $`v>0`$, and write $`U_s(a)=\sinh((s+1)v)/\sinh v`$. For $`j\ge1`$,

```math
\frac{T_j(a)-T_j(\cos t)}{a-\cos t}
=U_{j-1}(a)+2\sum_{d=1}^{j-1}U_{j-1-d}(a)\cos(dt).
```

To verify this, multiply by $`y^j`$ and sum over $`j\ge1`$ as formal power series. Using $`\sum_{s\ge0}U_s(a)y^s=(1-2ay+y^2)^{-1}`$ and the geometric series for the cosines, both sides give

```math
\frac{y(1-y^2)}{(1-2ay+y^2)(1-2y\cos t+y^2)}.
```

All the $`U_s(a)`$ are positive, so the Fourier coefficients of $`F_a(\cos t)`$ are nonnegative. Set

```math
P(t)=\frac1{\pi\sqrt2}\int_0^\infty F_{1+s}(\cos t)\,\frac{ds}{\sqrt s}.
```

The quotient $`(W(a)-W(x))/(a-x)`$ is polynomial in both variables. Hence $`F_{1+s}`$ is uniformly bounded for $`0\le s\le1`$ on the interval, and for $`s\ge1`$ it is at most $`1/s`$. We may integrate the finitely many Fourier coefficients term by term. The integral of $`s^{-1/2}/(s+b)`$ over the positive half-line is $`\pi/\sqrt b`$ for $`b>0`$, by $`s=bu^2`$. Taking $`b=1-\cos t`$ gives

```math
0\le P(t)\le\frac1{|1-e^{it}|}\quad(e^{it}\ne1),\qquad
P(2\pi r/q)=\frac1{2\sin(\pi r/q)}\quad(1\le r\lt q).
```

The product bound at $`e^{it}=1`$ follows from finiteness of $`P(0)`$.

## The weighted lower bound

Take $`N\ge2q-3`$ and arbitrary complex centers $`b_k`$. Extend $`u^{(k)}_m=S_m(k)-b_k`$ from $`0\le m\le N`$ by zero elsewhere on the integers. Define

```math
(Vu)_i=\sum_{d=2-q}^{q-2}p_d(u_{i+d}-u_{i+d-1}).
```

With the Fourier transform $`\widehat u(t)=\sum_m u_m e^{-imt}`$ the multiplier is $`(1-e^{-it})P(t)`$. Hence $`\|Vu\|_2\le\|u\|_2`$ by Parseval, which here follows by integrating the finite sums of exponentials. For $`i\in I=\{q-1,\ldots,N-q+2\}`$ all the differences lie inside the original interval. Thus

```math
(Vu^{(k)})_i=\sum_{d=2-q}^{q-2}p_d z_{i+d}^k.
```

On the unit circle $`K(\xi)=q^{-1}|1+\xi+\cdots+\xi^{q-1}|^2=1+2\mathop{\mathrm{Re}}\sum_{k=1}^{q-1} w_k \xi^k`$. At each such $`i`$, nonnegativity of the coefficients and of $`K`$ gives

```math
q p_0\le\sum_d p_d K(z_{i+d}\overline{z_i})
=P(0)+2\mathop{\mathrm{Re}}\sum_{k=1}^{q-1}w_k\overline{z_i}^{\,k}(Vu^{(k)})_i.
```

The diagonal term is $`q p_0`$, where $`p_0`$ is the constant coefficient. The constant term of the kernel contributes $`P(0)=\sum_d p_d`$. Summing $`P`$ on the $`q`$ equally spaced angles kills every nonconstant mode, since its degree is less than $`q`$. Consequently

```math
q p_0-P(0)=\sum_{r=1}^{q-1}P(2\pi r/q)=2D_q.
```

Average over $`I`$ and apply Cauchy–Schwarz to each frequency. As $`|I|=N-2q+4`$, this yields

```math
D_q\le\sum_{k=1}^{q-1} w_k\frac{\|Vu^{(k)}\|_2}{\sqrt{|I|}}
\le\sqrt{\frac{N+1}{N-2q+4}}\sum_{k=1}^{q-1}w_k
\left(\frac1{N+1}\sum_{m=0}^N |S_m(k)-b_k|^2\right)^{1/2}. \tag{T}
```

Hold $`q`$ fixed. With zero centers, if all $`L_k`$ in range are finite, the tail moduli are eventually bounded by $`L_k+\varepsilon`$ simultaneously for these finitely many frequencies. Each fixed initial segment contributes a vanishing amount to its mean square. Sending $`N`$ to infinity and then $`\varepsilon`$ to zero proves the first lower bound in (W). Taking minimizing disk centers bounds the root mean squares by $`C_k`$ directly and gives the second lower bound. Any infinite term makes its corresponding inequality immediate.

## Attainment

Let $`\lambda=\exp(2\pi i/q)`$. For the sequence $`z_j=\lambda^j`$ we have for $`1\le k<q`$

```math
S_m(k)=c_k(1-\lambda^{mk}),\qquad
c_k=\frac{\lambda^k}{1-\lambda^k},\qquad
r_k=|c_k|=\frac1{2\sin(\pi k/q)}.
```

All prefixes lie at distance $`r_k`$ from $`c_k`$. Since $`r_k=r_{q-k}`$ and $`w_k+w_{q-k}=1`$, we get $`\sum_{k=1}^{q-1} w_k r_k=\tfrac12\sum_{k=1}^{q-1}r_k=D_q`$. This includes the middle term for even $`q`$. It proves attainment for $`C_k`$.

For $`L_k`$ we need the circles centered at zero in the tail. Prepend a finite list of unit points having power sums $`-c_k`$ for $`1\le k<q`$. Such a list exists for any prescribed finite vector of positive-order moments. Correct the moments in increasing order. A regular $`k`$-gon rotated by angle $`\theta`$ has lower positive moments zero and moment $`k`$ equal to $`ke^{ik\theta}`$. Two such vectors with symmetric arguments give any vector of length at most $`2k`$. Split a larger correction into finitely many pieces. This also works for $`k=1`$ and leaves earlier corrections intact. M. A. Komarov’s Theorem 1.1, <https://arxiv.org/pdf/1807.06499#page=2>, gives the stronger possibility of choosing distinct points for this finite list. Take the prescribed moments as the coefficients in his notation, followed by zeros. The analytic function is then a fixed polynomial, and one may take his length parameter sufficiently large.

If the prepended list has length $`J`$, the prefix at $`J+m`$ now equals $`-c_k\lambda^{mk}`$ for every $`m\ge0`$. Thus $`L_k=r_k`$, proving (W). The first $`J`$ prefixes need satisfy no bound in this construction. At order $`q`$ each new term is one, giving $`B_q=\infty`$. If all $`B_k`$ must be finite, use nearby irrational rotations. At each fixed cutoff the corresponding radii approach the polygon radii. For $`L_k`$ use each rotation’s own initial correction. For $`C_k`$ use the rotation alone. The geometric series is bounded separately at every positive order for each such rotation.

## Unweighted asymptotics

The function

```math
g(x)=\frac1{\sin(\pi x)}-\frac1{\pi x}-\frac1{\pi(1-x)}
```

is bounded on $`0<x<1`$ by cancellation at each endpoint. Thus $`D_q=(q/(2\pi))H_{q-1}+O(q)`$, where $`H_j=\sum_{h=1}^j 1/h`$ and $`H_0=0`$. For $`q=n+1`$, (W) and $`w_k\le1`$ give an unweighted lower bound of $`(n/(2\pi))\log n+O(n)`$.

For the upper bound take $`q=n+\lceil n/\log n\rceil`$ for large $`n`$. This keeps the last included frequency away from the second singularity at $`k=q`$. Using the constructions above and summing the two singular terms gives

```math
\begin{aligned}
\sum_{k=1}^n X_k
&\le\sum_{k=1}^n r_k
\\ &=\frac{q}{2\pi}\left(H_n+H_{q-1}-H_{q-n-1}\right)+O(n)
\\ &=\frac{n}{2\pi}(\log n+\log\log n)+O(n).
\end{aligned}
```

Indeed $`H_{q-1}-H_{q-n-1}=\log\log n+O(1)`$ and $`(q-n)\log n=O(n)`$. This proves (U). In particular no larger constant than $`1/(2\pi)`$ can hold uniformly in the limsup version of the aggregate inequality. For the uncentered supremum, the unprepared rotation gives only $`B_k\le2r_k`$ through frequency $`n`$. Discarding the initial list when bounding a supremum would be invalid.
