# A linear index threshold in the Lyzzaik–Styer inequalities

[Goodman project](README.md) · [Quadratic estimate](quadratic.md) · [Issue 1516](https://github.com/1337isnot1337/solved-conjectures/issues/1516)

## Theorem

Suppose $`f(z)=z+\sum_{i\ge2}a_i z^i`$ is univalent in the unit disk,
$`P`$ is a polynomial of degree at most $`p`$, and
$`P(f(z))=\sum b_i z^i`$. For $`n>p\ge2`$ with $`n\ge20(p-1)`$,

```math
 |b_n|\le\sum_{k=1}^p
 \frac{2k(n+p)!}{(p+k)!(p-k)!(n-p-1)!(n^2-k^2)}\,|b_k|.
\tag{1}
```

Each weight is sharp. The [quadratic theorem](quadratic.md) covers
all $`n>2`$ at degree two. Together these improve the ranges in the
[earlier proof](https://github.com/1337isnot1337/solved-conjectures/blob/e9b836673b84184da19f6e468d6adcf34fb24ab0/research/goodman-multivalent/large-indices.md). This is a partial result toward
[Goodman's conjecture](audit.md), which concerns all indices and all
analytic functions of valence at most $`p`$.

The main step is to keep a cancellation between two adjacent powers
of $`f`$. An inverse coefficient can be separated into a multiple
of the preceding one and a remainder with a sharp bound. On the
direct side, it is possible to split one part of a composition of
$`n`$ while paying for the change of phase.

## 1. Removing the first term of the inverse recurrence

Write $`K=z/(1-z)^2`$ and set

```math
 H(v)=-f^{-1}(-v),\qquad Q(v)=1-v/H(v),\qquad
 D_{p,k}=[v^p]H^k .
```

A superscript $`K`$ denotes the value for the Koebe function. Each
coefficient of $`H`$ is bounded in modulus by its Koebe value by the
[inverse estimate](inverse.md). We claim the same for $`Q`$, including
$`Q_1=a_2`$, where $`Q_i=[v^i]Q`$.

In the radial convention there, let $`s=1-x`$ and
$`h_x(v)=-w_s^{-1}(-sv)`$. The transport equation
$`\partial_x h_x=2\lambda_s v^2 h_x'/(1-\lambda_s s v)`$
holds with $`h_x`$ replaced by its reciprocal, by the chain rule.
With $`q_l(x)=[v^l](1-v/h_x(v))`$ it gives

```math
 q_l'=2\lambda_s^l s^{l-1}
 +2\sum_{i=2}^{l-1}(i-1)s^{l-i-1}\lambda_s^{l-i}q_i,
 \qquad q_l(0)=0,\qquad l\ge1 .
```

The Laurent term $`v^{-1}`$ supplies the positive first term and the
constant term differentiates to zero. All weights apart from the
directions are nonnegative. Induction under the integral and passage
to the endpoint prove the claim. At Koebe,
$`H^K=v(1+H^K)^2`$, so $`Q^K=2v+vH^K`$.

For $`p>k\ge1`$, the identity $`H^k=vH^{k-1}+Q H^k`$ gives

```math
 D_{p,k}-a_2D_{p-1,k}
 =[v^{p-1}]H^{k-1}+\sum_{i=2}^{p-k}Q_i D_{p-i,k}.
\tag{2}
```

Thus the modulus of the left side is bounded by
$`D^K_{p,k}-2D^K_{p-1,k}`$. This exact subtraction is why a direct
comparison for two powers of $`f`$ suffices.

## 2. The estimate for splitting one part

Rotate $`f`$ so $`a_2=2A\ge0`$. As in the quadratic proof set
$`a_1=1`$, $`u_j=a_j/j`$, $`\delta=2-2A`$, $`d(v)=1-\Re v`$
and $`d_j=j\,d(\zeta u_j)`$. For any $`|\zeta|\le1`$ and $`m\ge2`$
we prove

```math
 d_m\le \lambda\sum_{i=1}^{m-1}i(m-i)d(\zeta A u_i u_{m-i}),
 \qquad \lambda=\frac23+\frac{12}{m-1}.
\tag{3}
```

It suffices to consider unit $`\zeta`$ by affinity. For $`m=2`$
the multiplier two works by equality. For $`3\le m\le10`$ it works
by (7) of the [quadratic proof](quadratic.md), and $`\lambda\ge2`$
there. Suppose $`m\ge11`$. Put

```math
 W=m(m^2-1)/6,\quad D=4m/(\lambda W),\quad a=1-D/2,\quad
 t=\max(1/3,31/10-2\lambda a),\quad L=8\lambda a.
```

If $`\delta\ge D`$, the right side of (3) is at least
$`\lambda W\delta/2\ge2m`$. Otherwise $`A\ge a`$. We have
$`a>47/50`$ since $`D=36/((m+17)(m+1))`$.
Also $`2\lambda a=2\lambda-24/(m^2-1)\ge4/3`$. Thus
$`t\le53/30`$, $`L\ge16/3`$ and

```math
 31/10-t\le2\lambda a,\qquad (31/10)t-3\le4\lambda a^2 .
\tag{4}
```

### Two third differences

For $`j=m,m-1`$ put $`N=j-1`$, $`S_N=\sum_{i=1}^N1/(2i-1)`$,
$`\rho=(2N-3)/(2N+1)`$, and take $`C_N`$ from (4) of the
[quadratic proof](quadratic.md). Define

```math
 E_j=2N-1+2C_N+2N\sqrt{\frac{S_N}{2N-1}}
   +\frac{20}{N(2N-1)}+3\sqrt{N-1}+N\sqrt{D S_N^3}.
```

We have

```math
 d_j\le \frac{31}{10}d_{j-1}-3d_{j-2}+d_{j-3}+E_j\delta .
\tag{5}
```

Indeed in the third-difference identity (9) there, bound
$`U\le N\sqrt{S_N}`$ and $`V\le N S_N^{3/2}`$ directly in the
defining sums. Absorb the phase term
$`2\sqrt{2d_{j-1}\delta/(N(2N-1))}`$ by
$`d_{j-1}/10+20\delta/(N(2N-1))`$. This derivation only uses
$`\delta\le D`$ and does not require the cutoff for $`\delta`$
in Section 3 of that proof.

Substitute (5) for a portion $`t d_{m-1}`$ of the first term of
(5) at $`j=m`$. The resulting coefficient of $`d_{m-3}`$ is
$`1-3t\le0`$. By (4),

```math
 d_m\le 2\lambda a\,d_{m-1}+4\lambda a^2 d_{m-2}
 +t d_{m-4}+(E_m+tE_{m-1})\delta .
\tag{6}
```

### Paying for the remaining shift

We need $`d(u_4)\le9\delta/2`$. Multiplying the reciprocal series
in [Section 1 of the quadratic proof](quadratic.md) by $`f`$ gives
$`a_4=a_2^3-2a_2 B_1-B_2`$. The two reciprocal coefficients satisfy

```math
 \Re B_2\le\delta+2(1-\Re B_1).
```

Indeed, for $`|\lambda|=1`$ and $`x=\Re\lambda`$,

```math
 (1-\Re\lambda)+2(1-\Re\lambda^2)-(1-\Re\lambda^3)
 =4(1-x)(1-x^2)\ge0.
```

The first integral for $`B_2`$, including its prefactor, has
modulus at most $`2/3`$. Thus $`\Re B_2`$ is at most
$`2\int_0^1 s^2(1-\Re\lambda_s^3)\,ds`$. Apply the identity
above, using $`s^2\le1`$ in the first term and $`s^2\le s`$
in the second, to obtain the claimed estimate.

If $`a_2\ge1`$, it follows that

```math
 \begin{aligned}
 4-\Re a_4
 &= (a_2^2+2a_2+2)\delta-2a_2(1-\Re B_1)+\Re B_2
 \\ &\le 11\delta .
 \end{aligned}
```

If $`a_2\lt1`$, Bieberbach gives $`4-\Re a_4\le8\lt8\delta`$.
Dividing by four proves the required bound in both cases.

The right side of (3) contains a baseline $`\lambda W\delta/2`$.
After extracting that baseline, the pairs with a part of size one
or two contribute at least

```math
 2\lambda a\,d_{m-1}+4\lambda a^2 d_{m-2}
       +2\lambda a(m-2)\delta .
```

Those with a part of size four contribute at least
$`L(m-4)d(\zeta u_4 u_{m-4})`$. The comparison rule in Section 3
of the quadratic proof with multiplier $`L/t>1`$ bounds this below
by $`t d_{m-4}-(9/2)t(m-4)L\delta/(L-t)`$. The indicated pairs are
disjoint since $`m\ge11`$. By (6), it remains to check

```math
 E_m+tE_{m-1}+\frac92 t(m-4)\frac L{L-t}
 \lt \lambda\big(W/2+2a(m-2)\big).
\tag{7}
```

For $`m\ge128`$, use $`2C_N\le3m^2/2`$ as in the quadratic proof,
$`S_N\le N`$ and $`\sqrt D\le6/m`$. Both $`E_j`$ are at most
$`3m^2/2+4m+3\sqrt m+6m^{3/2}\le(21/10)m^2`$.
Since $`t\lt9/5`$ and $`L/(L-t)\lt8/5`$, the left side is less than
$`6m^2`$ whereas $`\lambda W/2\ge W/3>6m^2`$.
For $`11\le m\le127`$ the [rational check](check_linear.py) rounds
each square root upward to within $`1/1000`$ before comparing the
two sides. All 117 comparisons are strict, with the largest ratio
bounded by $`9/10`$. This proves (3).

## 3. Comparing adjacent powers

Write $`K_j(n)=[z^n]K^j`$. We show that for $`p\ge2`$ and
$`n\ge20(p-1)`$,

```math
 \left|[z^n](a_2 f^p-f^{p-1})\right|
 \le 2K_p(n)-K_{p-1}(n).
\tag{8}
```

For an ordered composition $`x=(x_1,\ldots,x_j)`$ of $`n`$ into
positive parts write $`w(x)=\prod x_i`$ and $`u(x)=\prod u_{x_i}`$.
Put $`j=p-1`$ and fix a unit complex number $`\eta`$. It suffices to
prove

```math
 \sum_{x} w(x)d(\eta u(x))
 \le 2\sum_{y} w(y)d(\eta A u(y)),
```

where $`y`$ ranges over the ordered compositions into $`p`$ parts.
Indeed these are the losses from the Koebe bounds for the two
terms after multiplying by $`\eta`$ and taking real parts.

In each summand on the left, select a slot of size $`m`$ with
probability $`(m-1)/(n-j)`$. Apply (3) with $`\zeta`$ equal to
$`\eta`$ times the product of the other normalized coefficients.
This splits the selected slot into an ordered pair. Conversely, for
a fixed $`y`$ every possible splitting is recovered by merging one
of its $`j`$ consecutive pairs. Hence the multiplier of
$`w(y)d(\eta A u(y))`$ on the resulting upper bound is

```math
 \frac{1}{n-j}\sum_{i=1}^j
 \left(\frac23(y_i+y_{i+1}-1)+12\right).
```

The other factors in this summand are invariant under all permutations
of $`y`$. We can therefore replace this multiplier by its permutation
average

```math
 \frac{j}{n-j}\left(\frac23(2n/p-1)+12\right)\le2 .
```

Indeed the last inequality is equivalent to $`n(p+2)\ge20pj`$.
This proves (8).

## 4. Reassembling the determinant

For $`n>p\ge k`$ let

```math
 J_{p,k}=[z^n]\sum_{i=k}^p (-1)^{p-i}D_{i,k} f^i .
```

Set $`J_{q,k}=0`$ for $`q\lt k`$. The coefficient of $`b_k`$ in
the formula for $`b_n`$ is $`(-1)^{p-k}J_{p,k}`$, by composing the
initial segment of the series with $`f^{-1}`$ and truncating the
polynomial at degree $`p`$. At Koebe, write $`C_q`$ for the weight in (1) with
$`p=q`$, and set $`C_{k-1}=0`$. The [inverse formula](inverse.md) gives

```math
 D^K_{q,k}K_q(n)=\frac{k}{q}\binom{2q}{q-k}\binom{n+q-1}{2q-1}
 =C_q+C_{q-1}.
```

The last equality follows by cancellation of factorials. Thus
the alternating sum telescopes to $`J^K_{p,k}=C_p`$.

For $`k=p`$, the inverse diagonal is one and the Bieberbach bound
and convolution suffice. Otherwise, separate two terms:

```math
 J_{p,k}= [z^n]\left((D_{p,k}-a_2D_{p-1,k}) f^p
             +D_{p-1,k}(a_2 f^p-f^{p-1})\right)+J_{p-2,k}.
```

Each term is bounded in modulus by its Koebe value, by (2), (8),
the inverse estimate, Bieberbach and induction on $`p`$. The
threshold persists at the smaller degree, and degree one uses
Bieberbach. All summands have nonnegative Koebe values. This proves
(1). As in the earlier argument the first $`p`$ coefficients can be
prescribed freely at Koebe, proving sharpness separately in every
column.

This is a written proof with exact arithmetic checks. The finite
checks do not verify the analytic estimates or the induction.
No independent review or Lean verification is claimed.
