# An oscillating tail ratio with Brownian noise

[Rivero, equation (3)](https://www.numdam.org/item/AIHPB_2012__48_4_1081_0.pdf#page=2) · [Issue 195](https://github.com/1337isnot1337/solved-conjectures/issues/195) · [Two-sided bound](comparison.md) · [Sources and checks](audit.md)

Let $X$ be an unkilled real Lévy process starting at zero, drifting to
minus infinity, with unbounded positive jumps. Put
```math
 M=\sup_{s>0}X_s,\qquad I=\int_0^\infty e^{X_s}\,ds,\qquad
 R(x)=\frac{\mathbb P(I>e^x)}{\mathbb P(M>x)} .
```
Rivero conjectured that $R(x)$ tends to a constant in $`(0,\infty)`$.

**Theorem.** For every integer $`d\ge8`$ the process below has a
nonzero Gaussian part, an everywhere positive smooth density for the
jump law, finite absolute moments of all orders for $X_1$, and
```math
 0\lt\liminf_{x\to\infty}R(x)
   \lt\limsup_{x\to\infty}R(x)\lt\infty .
```
The quotient of the upper and lower limits can be made arbitrarily
large by increasing $d$.

The [general bound](comparison.md) gives the outside inequalities.
We prove the strict separation and quantify it. A single exceptionally
large jump puts a fresh process near the level being tested. The two
statistics of this fresh process have different distributions. The
difference remains visible at arbitrarily high levels.

## 1. The process

Take a rate-one Poisson process, a standard Brownian motion divided by
$d$, and independent identically distributed jumps of the form
$`J+G/d`$, where $G$ is standard normal and independent of the mark $J$.
All sources of randomness are independent. Add the jumps at the Poisson
times to the scaled Brownian motion. Use
```math
 b_n=2^{n^2},\qquad a_n=2^{-d}/b_n,\qquad
 p_n=a_n e^{-b_n/2}\quad(n\ge1).
```
The mark $J$ equals $b_n$ with probability $p_n$ for each $n$, and
equals $-d$ with the remaining probability. This is a probability law
since $`\sum_{n\ge1}1/b_n\le1`$. Gaussian convolution gives the
claimed density, and the exponential factor gives all polynomial
moments. Moreover
```math
 \mathbb E X_1=\mathbb E J
 \le -d(1-2^{-d})+2^{-d}\sum_{n\ge1}e^{-b_n/2}<0 ,
```
using $`b_n\ge 2n`$. Thus $X$ drifts to minus infinity by the strong
law. Every positive-time marginal has a density.

Use independent copies indexed by $i=1,2,\ldots$ of an interval of
length $`T\sim\mathrm{Exp}(1)`$, its independent standard Brownian
motion $B$, and the independent variables $G,J$. On one interval write
```math
 A=\sup_{0\le u\le T} B_u/d,\quad
 K=\int_0^T e^{B_u/d}\,du,\quad
 L=(B_T+G)/d,\quad Z=J+L.
```
The consecutive intervals concatenate to give the law just described.
Put $`S_j=Z_1+\cdots+Z_j`$ and $`S_0=0`$. Then
```math
 M=\sup_{j\ge0}(S_j+A_{j+1}),\qquad
 I=\sum_{j\ge0}e^{S_j}K_{j+1}.                             \tag{1}
```
A left limit at a jump can be included in a supremum. We use
independence between intervals, allowing dependence within each one.

## 2. Two exponential estimates

For $`0\le z\le1`$,
```math
 \mathbb E e^{zL}=\frac{e^{z^2/(2d^2)}}{1-z^2/(2d^2)}\le2,\qquad
 \mathbb E e^{zA}\le2,\qquad
 \mathbb E K^z\le1+\mathbb E K=1+\frac1{1-1/(2d^2)}\le3.
```
The first and last follow by Gaussian integration and the exponential
survival function. For the middle estimate $A$ has exponential law of
rate $`\sqrt 2 d`$. Indeed the reflection principle at fixed time and
mixing over $T$ identify it with $`|B_T|/d`$, and $B_T$ has characteristic
function $`(1+u^2/2)^{-1}`$.

Write $`\alpha=1/2`$, $`z_n=\alpha+1/b_{n-1}`$ for $`n\ge2`$, and
$`\rho_d=2(e^{-d/2}+e\,2^{-d})<1/8`$. Then
```math
 m_d=\mathbb E e^{\alpha Z}\le\rho_d,\qquad
 \mathbb E[e^{z_n Z}\mathbf1_{\{J\lt b_n\}}]\le\rho_d .      \tag{2}
```
In the second expectation each positive mark $`b_k\lt b_n`$ contributes
a factor $`e^{b_k/b_{n-1}}\le e`$ beyond the cancellation of
$`e^{-b_k/2}`$. This small increase in exponent makes the earlier
levels negligible. By (1), subadditivity of the power $\alpha$ and
independence of the next interval,
```math
 \mathbb E e^{\alpha M}\le\frac2{1-m_d},\qquad
 \mathbb E I^\alpha\le\frac3{1-m_d}.                        \tag{3}
```

## 3. Limiting profiles of both tails

For $`W=M`$ or $`W=\log I`$ define
```math
 H_W(t)=\sum_{j=0}^{\infty}\mathbb P(S_j+L+W>t),             \tag{4}
```
with **independent** copies of $S_j,L,W$ in each probability. We claim
that for every real $t$,
```math
 \lim_{n\to\infty}\frac{\mathbb P(W>b_n+t)}{p_n}=H_W(t).    \tag{5}
```
The series is positive and continuous. Each term is positive and
continuous by the independent Gaussian in $L$. By (2)–(3) it is
bounded above by $`2e^{-\alpha t}m_d^j\mathbb E e^{\alpha W}`$,
summable locally uniformly in $t$.

Let $\tau$ be the first jump index with $`J_\tau\ge b_n`$. It is finite
almost surely. Split (1) into the part before that jump (intervals
through $\tau$) and the part starting immediately after the jump.
Denote the two maxima by $`M_-,M_+`$ and the two integrals by
$`I_-,I_+`$. Thus $`M=\max(M_-,M_+)`$ and $`I=I_-+I_+`$.
In term $j$ of the early part the first $j$ marks must be below $b_n$.
Applying (2) as in (3), with $`z_n\le1`$, gives
```math
 \mathbb E e^{z_n M_-}\le\frac2{1-\rho_d},\qquad
 \mathbb E I_-^{z_n}\le\frac3{1-\rho_d}.
```
Consequently either early log tail at $`b_n+t`$ is $`o(p_n)`$, since
```math
 \frac{e^{-z_n b_n}}{p_n}
    =2^d b_n\exp(-b_n/b_{n-1})\longrightarrow0
```
by $`b_n/b_{n-1}=2^{2n-1}`$.

For the late part, $`W_+=M_+`$ or $`\log I_+`$ is $`S_\tau`$ plus a
fresh independent copy of $W$. The event with $`\tau=j+1`$ and
$`J_\tau=b_k`$ contributes to $`\mathbb P(W_+>b_n+t)`$ exactly
```math
 p_k\,\mathbb P(J_1,\ldots,J_j\lt b_n,
                \ S_j+L+W>t+b_n-b_k),\qquad k\ge n,           \tag{6}
```
where the first condition means that each of the $j$ marks is below
the cutoff. Here $L,W$ are independent of the first $j$ intervals and
of each other. For $k=n$, divide by $p_n$ and sum over $j$. The
sum tends to (4) by monotone convergence as the restrictions disappear.
For $k>n$, apply the exponential bound from (4) at the shifted argument.
After division by $p_n$ the sum of all such terms is bounded by
```math
 \frac{2e^{-\alpha t}\mathbb E e^{\alpha W}}{1-m_d}
 \sum_{k>n}\frac{a_k}{a_n}=o(1),
```
as $`a_{k+1}/a_k=2^{-2k-1}`$. This allows arbitrarily many subsequent
large jumps, all included in the fresh copy of $W$.

This proves (5) for the late part. For the maximum we may add the
negligible early tail as an upper error. For the integral and any
$`0<\delta<1`$, the full tail at $`u=e^{b_n+t}`$ is between
$`\mathbb P(I_+>u)`$ and
$`\mathbb P(I_+>(1-\delta)u)+\mathbb P(I_->\delta u)`$.
Take limits with fixed $\delta$, then let it decrease to zero and use
continuity of (4). This proves (5).

## 4. Why the limiting profiles cannot be proportional

If $R$ had a positive finite limit $c$, then (5) would imply
$`H_{\log I}(t)=cH_M(t)`$ for every real $t$. For $`0<z<\alpha`$
we have $`\mathbb E e^{zZ}\le m_d^{z/\alpha}<1`$ by concavity.
Integrating (4) by Tonelli gives
```math
 \int_{\mathbb R} z e^{zt}H_W(t)\,dt
   =\frac{\mathbb E e^{zL}}{1-\mathbb E e^{zZ}}\,
                      \mathbb E e^{zW}.
```
This yields $`\mathbb E I^z=c\,\mathbb E e^{zM}`$ throughout this
interval. Sending $z$ down to zero using (3) shows $c=1$. Equality of
the transforms implies equality in distribution of $`\log I`$ and
$M$. To see this, tilt each law by $`e^{z_0 x}`$ at an interior
$z_0$ and normalize. The tilted laws have equal moment generating
functions near zero, so coincide by uniqueness, and the tilt can be
removed.

Yet $`M\ge0`$ almost surely, while $`\mathbb P(I<1)>0`$. Indeed,
in $`I=K_1+e^{Z_1}I'`$ take an independent finite $I'$ below some
fixed bound with positive probability, $`T_1<1/4`$, and the Brownian
part in $`[-1/2,1/2]`$ up to time $1/4$. These events give $`K_1<1/2`$.
The independent first mark can be $-d$ and its Gaussian perturbation
as negative as necessary. This contradiction proves the strict
separation for every $d$.

## 5. Two explicit levels and the size of the oscillation

For $`d\ge512`$ set $`v=d^{-2}`$. Then $`m_d\le v`$ by (2) since
$`\rho_d\le8\cdot 2^{-d/2}`$ and $`8d^2 2^{-d/2}`$ decreases from
a value below one on this range. We show
```math
 \lim_{n\to\infty}R(b_n-1)<13,\qquad
 \lim_{n\to\infty}R(b_n+1)>\frac{d^2}{2000}.                \tag{7}
```
Here $`\mathbb E L^2=2v`$ and $`\mathbb E A^2=v`$. At $t=-1$, use the
$j=0$ term and $`M\ge0`$ for the denominator, and (3)–(4) for the
numerator. This gives
```math
 H_M(-1)\ge1-2v,\qquad
 H_{\log I}(-1)\le 6 e^{1/2}/(1-v)^2.
```
The quotient is below 13. At $t=1$ the $j=0$ event for the maximum
requires $`L>1/2`$ or $`M>1/2`$. The latter requires $`A_1>1/2`$
or a later interval above $1/2$. Markov's inequality and the sum
of the terms after the first in (1), using exponent $\alpha$, bound
this last probability by $`2m_d/(1-m_d)`$. Add the terms of (4)
with $`j\ge1`$ using (3). Altogether
```math
 H_M(1)\le 8v+4v+\frac{2v}{1-v}+\frac{4v}{(1-v)^2}<20v.
```
For $`H_{\log I}(1)`$ keep only $j=0$. Require $`L\ge-1/8`$ and in
the independent copy of $I$ require $`T_1\ge4`$ with $`B_u/d\ge-1/8`$
through this first interval. Then $`e^L I\ge4e^{-1/4}>e`$ since
$`e^5<3^5<4^4`$. The negative Brownian excursion has the same
second moment as $A$. By a union bound,
```math
 H_{\log I}(1)\ge e^{-4}-128v-64v>1/100 .
```
The two quotients now give (7) by (5), with the elementary constant
checks reproduced [here](check.py). For example $d=512$ gives a
second limit above 131. The estimates hold for each fixed $d$ before
we let $d$ grow. This proves arbitrarily large oscillation across the
family.
