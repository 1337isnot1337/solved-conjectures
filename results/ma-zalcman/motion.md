# Excluding mass at a single moving frequency

[Finite-exception theorem](bounded.md) · [Neighbor comparison](neighbors.md)

We use the radial chain $`f_u`$ and driving probability measures
$`\mu_u`$ of [Zhang, Lemma 2.4](https://arxiv.org/pdf/2612.08910#page=7).
Write $`t_j(u)`$ for the logarithmic coefficients of $`f_u`$ in the
[main convention](README.md#plan-and-dependencies), so $`t_j(0)=t_j`$.
Use $`d\beta(u,\xi)=du\,d\mu_u(\xi)`$ and put

```math
 R_j=1+2\sum_{i=1}^{j-1}t_i(u)\bar\xi^i+t_j(u)\bar\xi^j,
 \qquad D_j=\xi^j R_j,\qquad R_0=D_0=0,\quad t_0(u)=1.
```

Then [Zhang (2.14)–(2.16)](https://arxiv.org/pdf/2612.08910#page=8)
and finite summation give, almost everywhere,

```math
 \begin{aligned}
 t_j'(u)&=j\int D_j\,d\mu_u,\qquad
 D_j-\xi D_{j-1}=t_j(u)+\xi t_{j-1}(u),
 \\ \frac{d}{du}\sum_{j=1}^l\frac{|t_j(u)|^2}{j}
 &=\frac12\int\left(|D_l+t_l(u)|^2-1\right)d\mu_u.
 \end{aligned}
 \tag{1}
```

All quantities in the following argument are allowed to depend
on $`m\to\infty`$. Let $`d=1-|a_m|/m\gt0`$ as in the
[bounded-index argument](bounded.md), with $`d\le(\log m)^{-3}`$.
Use its fitted rotation. Thus

```math
 \sum_{j\le7m}\frac{|t_j-1|^2}{j}\lesssim d
 \tag{2}
```

by [radial estimate (1)](radial.md), whose weight is bounded below
through $`7m`$. We use two versions of the following lemma.

* In the full version, $`\chi_j(u)=1`$ for every $`j`$, and
  $`\Delta\ge d`$ tends to zero.
* In the odd version, $`m`$ is odd, $`\Delta=d`$, and $`\chi_j=1`$
  for even $`j`$, $`\chi_j=\min(1,m^2u)`$ for odd $`j`$.

**Lemma.** Fix $`A\gt0`$. Suppose

```math
 \int_{0\le u\le A/m}\frac1m\sum_{j=1}^{7m}
 \chi_j(u)|R_j|^2\,d\beta\lesssim_A\Delta.
 \tag{3}
```

Then for $`k=m+O(1)`$,

```math
 \int_{0\le u\le A/m}\chi_k(u)|R_k|^2\,d\beta=o(m\Delta).
 \tag{4}
```

Thus no fixed number of frequencies near the moving index can carry
a significant part of the available bound. We give the proof in three
steps. The start time in Step 1 is zero in the full version. Step 3
constructs a slightly later start in the odd version.

## 1. Propagation after the start time

Suppose $`u_0\in[0,2/m^2]`$ is such that all weights in (3) are
one after $`u_0`$ and

```math
 \sum_{j\le7m}|t_j(u_0)-1|^2/j\lesssim_A\Delta\log m .
 \tag{5}
```

Put $`\mathcal B=m^{-1}\sum_{j=1}^{7m}|R_j|^2`$ and choose a
large absolute constant $`K`$. Use the moving weights

```math
 w_j(u)=\max(0,\min(1,6-j/m-K(u-u_0))),\qquad
 \mathcal E(u)=\min_{|\lambda|=1}
 \sum_{j\ge1} w_j(u)|t_j(u)\bar\lambda^j-1|^2/j .
```

On $`[u_0,A/m]`$ for large $`m`$, $`w_j=1`$ through $`4m`$ and
$`w_j=0`$ from $`6m`$ onward. These are finite sums.
The minimum is absolutely continuous since the objective has an
integrable derivative bound uniform in the rotation. At a point
of differentiability we may bound its derivative above by freezing
any minimizing rotation there. Use the rotated values of $`t_j(u)`$
and $`\xi`$ for this calculation, suppressing the rotation from the
notation. This leaves $`R_j`$ unchanged and rotates $`D_j`$ with
$`t_j(u)`$. Put $`v_j=t_j(u)-1`$, $`v_0=0`$. Stationarity gives

```math
 \Im\sum_j w_j t_j(u)=0 .
 \tag{6}
```

Work first while $`\mathcal E`$ is smaller than a sufficiently
small absolute constant. Here are two pointwise bounds in the
driving point.

* If $`|1-\xi|\ge1/(100m)`$, then
  $`|(1+\xi)/(1-\xi)|^2\lesssim\mathcal B+\mathcal E`$.
  Indeed, for $`m\le l\le2m`$, summing the recurrence in (1) gives

```math
 (1-\xi)\sum_{j=1}^l D_j
 =(1+\xi)\sum_{j=1}^l t_j(u)-\xi(D_l+v_l).
 \tag{7}
```

  The middle sum has modulus at least $`m/2`$, because
  $`\sum_{j\le2m}|v_j|\lesssim m\sqrt{\mathcal E}`$.
  Choose $`l`$ in this range with
  $`|D_l|+|v_l|\lesssim\sqrt{\mathcal B}+\sqrt{\mathcal E}`$
  by averaging. Divide (7) by $`1-\xi`$ and use
  $`\sum_{j\le2m}|D_j|\lesssim m\sqrt{\mathcal B}`$.
* If $`|1-\xi|\lt1/(100m)`$, then $`\mathcal B\gtrsim m^2`$.
  Indeed, through $`2m`$ the powers $`\bar\xi^j`$ differ from one
  by at most $`1/50`$ and the total error from $`v_j`$ is
  $`O(m\sqrt{\mathcal E})`$. In particular
  $`|R_j|\gtrsim m`$ on $`m\le j\le2m`$.

For fixed $`l`$, equations (1) give the derivative of
$`\sum_{j\le l}|v_j|^2/j`$, with rotation frozen, as the integral of

```math
 \tfrac12|D_l+v_l|^2+\Re(D_l+v_l)-2\Re\sum_{j=1}^l D_j.
 \tag{8}
```

Average (8) over $`l`$ with probabilities $`p_l=w_l-w_{l+1}`$,
each at most $`1/m`$. For $`|1-\xi|\ge1/(100m)`$ the linear part
of (8) is, by (7),

```math
 \Re\left(\frac{1+\xi}{1-\xi}
 \left(D_l+v_l-2\sum_{j=1}^l t_j(u)\right)\right).
```

The last sum contributes zero after averaging by (6), since the
fraction is purely imaginary. The first pointwise bound above
and $`2|ab|\le |a|^2+|b|^2`$ now bound the average of (8) by

```math
 C\left(\mathcal B+\mathcal E+\sum_l p_l|v_l|^2\right).
 \tag{9}
```

For $`|1-\xi|\lt1/(100m)`$, use (8) directly. The sum of the $`D_j`$
has modulus $`O(m\sqrt{\mathcal B})=O(\mathcal B)`$ by the second
pointwise bound. This gives (9) again.

The terms with $`w_l\ge1/2`$ in the last sum of (9) cost
$`O(\mathcal E)`$. Where $`0\lt w_l\lt1/2`$ the weight derivative
adds $`-K|v_l|^2/l`$ to the derivative of the objective. As
$`l\le6m`$ and $`p_l\le1/m`$, choose $`K`$ large enough to absorb
those terms. Where $`w_l=0`$ we have $`p_l=0`$.
Integration in $`\xi`$ gives

```math
 \mathcal E'(u)\lesssim \mathcal E(u)+\int\mathcal B\,d\mu_u .
```

The resulting integral bound, (3) and (5) give
$`\mathcal E(u)\lesssim_A\Delta\log m`$.
In the full version, where we use (2) at $`u_0=0`$, this improves to
$`O_A(\Delta)`$. In both cases it tends to zero
since $`d\log m\to0`$ in the odd version. By continuity the estimates
hold throughout the interval.

## 2. A bound for individual frequencies

Continue with the fitted rotation at each time from Step 1.
Set $`R_j^0=(1+\bar\xi)\sum_{i=0}^{j-1}\bar\xi^i`$, the value with
$`t_i(u)=1`$, and $`X_j=R_j-R_j^0`$, $`X_0=0`$. The same two
pointwise bounds show
$`\max_{j\le2m}|R_j^0|^2\lesssim\mathcal B+\mathcal E`$.
Also $`X_j-X_{j-1}=v_{j-1}\bar\xi^{j-1}+v_j\bar\xi^j`$.
Thus

```math
 \sum_{j\le2m}|X_j-X_{j-1}|^2\lesssim m\mathcal E,\qquad
 \sum_{j\le2m}|X_j|^2\lesssim m(\mathcal B+\mathcal E).
```

Telescope $`|X_j|^2`$ from zero and use Cauchy–Schwarz.
This bounds each $`|R_j|^2`$ through $`2m`$ by a constant times

```math
 \mathcal B+\mathcal E +m\sqrt{(\mathcal B+\mathcal E)\mathcal E}.
```

Only the minimum value $`\mathcal E`$, independent of the choice of
minimizer, occurs here. Its time integral is
$`O_A(\Delta\log m/m)`$. By (3) and another Cauchy–Schwarz
inequality the displayed majorant has integral
$`O_A(\Delta(1+\sqrt{m\log m}))=o(m\Delta)`$.
This proves (4) from the start time onward and completes the full
version of the lemma.

## 3. The initial interval with odd control

Assume the odd version, so $`\Delta=d`$. In this step use the
original fixed rotation in (2). Let $`T=2/m^2`$ and write
$`\|x\|^2=\sum_{j\le7m}|x_j|^2/j`$,
$`v_j(u)=t_j(u)-1`$ for these coordinates.
By (1), the triangle inequality for the norm and Cauchy–Schwarz,
for $`0\lt a\lt b\le T`$,

```math
 \|v(b)-v(a)\|\lesssim
 \left(\int_a^b\int\sum_{j\le7m}j\chi_j|R_j|^2d\mu_u\,du\right)^{1/2}
 \left(\int_a^b\frac{du}{\min(1,m^2u)}\right)^{1/2}
 \lesssim \sqrt{d(1+\log(b/a))}.
 \tag{10}
```

For the even coordinates the time weight is one throughout, so
$`\|v_{\rm even}(u)\|\lesssim\sqrt d`$ on $`[0,T]`$, using (2).
We claim that one can choose $`u_0\in[1/m^2,T]`$ with

```math
 \|v(u_0)\|\lesssim\sqrt{d\log m},\qquad
 \int_0^{u_0}\|v(u)\|^2du\lesssim m^{-2}d\log m .
 \tag{11}
```

The second estimate follows from the first by (10) and
$`\int_0^1\log(1/x)\,dx=1`$.

If $`d\ge m^{-8}`$, take $`u_0=T`$.
The Milin inequalities for $`f_u`$ at $`14m`$ yield
$`\sum_{j\le7m}|t_j(u)|^2/j\lesssim\log m`$, hence
$`|D_j|\lesssim m\sqrt{\log m}`$ there.
So $`\|v'(u)\|\lesssim m^2\sqrt{\log m}`$ by (1).
Through time $`m^{-8}`$ the change in norm is $`o(\sqrt d)`$.
Use (2) and then (10) from $`m^{-8}`$ to $`T`$ to prove (11).

Suppose now $`d\lt m^{-8}`$. On the odd coordinates we first isolate
a possible linear term. Define

```math
 Z(u)=\int_{0\le x\le u}(1+\xi)\,d\beta(x,\xi),\qquad
 v^\#_j(u)=v_j(u)-\mathbf 1_{j\ {\rm odd}}\,jZ(u).
```

For odd $`j`$, (1) reads
$`D_j=1+\xi+v_j+\xi(v_{j-1}+D_{j-1})`$.
It follows that

```math
 \|v^\#(u)\|\lesssim\sqrt d+m\int_0^u\|v(x)\|\,dx
 \quad (0\le u\le T).
 \tag{12}
```

Indeed the even-coordinate bound already applies. In the odd
equation the $`v`$ terms, after multiplication by $`j`$, have norm
$`O(m\|v\|)`$. The time integral of the term with $`D_{j-1}`$
has norm at most a constant times
$`(T m\int_{0\le x\le T}\sum_{i\le7m,\ i\ {\rm even}} |D_i|^2\,d\beta)^{1/2}
 =O(\sqrt d)`$ by (3).

Solving the $`j=1`$ equation in (1) with bounded $`t_1(u)`$ gives
$`t_1(0)=-\int e^{-u}\xi\,d\beta`$. Thus

```math
 \int e^{-u}|1+\xi|^2d\beta=2(1-\Re t_1(0))\lesssim\sqrt d
```

by (2). Cauchy–Schwarz gives
$`m\sup_{u\le T}|Z(u)|\lesssim d^{1/4}`$.
Since $`\|v(u)-v^\#(u)\|\lesssim m|Z(u)|`$ and $`mT=2/m`$,
(12) implies $`\sup_{u\le T}\|v(u)\|\lesssim d^{1/4}=o(1/m)`$.

By (3), choose a time $`u_0\in[1/m^2,T]`$ and a driving point
there with $`\mathcal B\lesssim m^2d`$.
From (1), averaging the squared recurrence over $`m\le j\le2m`$,

```math
 |1+\xi|\lesssim m\sqrt d+\|v(u_0)\|=o(1/m).
 \tag{13}
```

We now work at this time and point.
For even $`l\in[m,2m]`$ the sum
$`\sum_{1\le j\lt l,\ j\ {\rm odd}}j\bar\xi^j`$ has modulus
$`\gtrsim m^2`$ since all the powers differ from $`-1`$ by $`o(1)`$.
Choose one such $`l`$ with $`|R_l|\lesssim m\sqrt d`$.
In $`R_l`$, the constant-coefficient model $`R_l^0`$ has modulus
$`O(|1+\xi|)`$ by the geometric sum, and the contribution from
$`v^\#`$ is $`O(m\|v^\#\|)`$. The remaining term is twice
$`Z`$ times the sum just bounded. Hence

```math
 m^2|Z(u_0)|\lesssim
 m\sqrt d+\|v(u_0)\|+m\|v^\#(u_0)\|.
```

It follows by absorption that
$`\|v(u_0)\|\lesssim\sqrt d+\|v^\#(u_0)\|`$.
On the other hand (10) integrated backwards from $`u_0`$ gives
$`\int_0^{u_0}\|v(x)\|dx\lesssim m^{-2}
 (\|v(u_0)\|+\sqrt d)`$. Use this in (12) and absorb the
$`O(1/m)`$ multiple of $`\|v(u_0)\|`$. This proves (11), in fact
with $`\|v(u_0)\|=O(\sqrt d)`$.

Finally we check the contribution to (4) before $`u_0`$.
Pointwise through $`2m`$,
$`|R_j-R_j^0|\lesssim m\|v\|`$. The maximum of $`|R_j^0|^2`$
on either parity through $`2m`$ is bounded by a constant times
the average of $`|R_j^0|^2`$ over that parity through $`7m`$.
To see this for $`\xi\ne1`$, remove the common factor in
$`R_j^0=(1+\bar\xi)(1-\bar\xi^j)/(1-\bar\xi)`$.
For even $`j`$, write $`1-\bar\xi^j`$ as the difference of
$`1-\bar\xi^{j+l}`$ and $`1-\bar\xi^l`$ up to a unit factor,
and average over even $`l\le2m`$. For odd $`j`$, the same argument
with odd $`l`$ uses an even exponent $`j+l\le4m`$.
Each such even exponent is itself bounded in squared difference
by the odd average through $`7m`$ by shifting it by odd
$`l'\le2m`$. For $`\xi=1`$ the values are $`2j`$, so the
claim holds there too.

The weights $`\chi_j`$ are constant on each parity. Applying the
maximal bound and then (3), (11), the integral in (4) through $`u_0`$
is $`O(d)+O(m^2\int_0^{u_0}\|v\|^2)=O(d\log m)=o(md)`$.
This and Steps 1–2 prove the lemma.
