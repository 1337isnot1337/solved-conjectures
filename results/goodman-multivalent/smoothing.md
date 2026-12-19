# Finite differences of the normalized coefficient products

[Goodman project](README.md) · [All sufficiently large degrees](large-degrees.md)

This note supplies the uniform estimates for the alternating sum.
The two relevant coefficients are those of a large power of a
univalent function and of a power of its inverse. The inverse
exponent may stay equal to one. We split its radial evolution at
an interior time so that only coefficients of **large** powers need
a circle estimate.

## 1. Statement

Let $`p`$ tend to infinity and let positive integers $`n,j,k`$
satisfy

```math
 j,\ n-j,\ j-k\ge c p,\qquad n\le C p,\qquad k\ge1
\tag{1}
```

for fixed $`c,C>0`$. In estimates involving a fixed number of
shifts we can enlarge this range slightly. Write
$`\Delta a_j=a_{j+1}-a_j`$, keeping $`n,k,p`$ fixed.
Take a slit map $`f`$ in the [radial convention](inverse.md),
rotated so its second coefficient is $`2A\ge0`$.
Set $`x=1-A`$, $`K=z/(1-z)^2`$, $`H=-f^{-1}(-v)`$, and

```math
\begin{aligned}
 B(j,k)&=\frac{k}{j}\binom{2j}{j-k},
 &\xi_j&=\frac{[v^j]H^k}{B(j,k)},
 \\ K_j(n)&=\binom{n+j-1}{2j-1},
 &u_j&=\frac{[z^n]f^j}{K_j(n)} .
\end{aligned}
```

Both normalized coefficients belong to the closed unit disk by
the inverse estimate and Bieberbach. For $`|\eta|=1`$ put

```math
 d(v)=1-\Re v,\qquad z_j=d(\eta\xi_j u_j),\qquad
 h=\frac{\log p}{\sqrt p}.
```

Fix $`B_0>0`$. For $`0\le x\le B_0(\log p)/p`$ we claim

```math
\begin{aligned}
 |\Delta z_j|&\le O(h)(z_j+p x),
 \\ |\Delta^m z_j|&\le O_m(h^m)\big(d(\eta)+p^3 x\big)
          \qquad(m\ge0\text{ fixed}).
\end{aligned}
\tag{2}
```

Constants may depend on $`c,C,B_0`$ and the difference order
only. We also have

```math
 d(\eta)\le O(z_j+p^3 x).
\tag{3}
```

An important feature of (2) is the first estimate's smaller cost
$`px`$ at an endpoint. The larger cost in the second estimate will
be used only after many differences.

## 2. Two circle estimates

We treat the following sequences together. In the second one take
$`\tau=1/2`$. Use $`H_b`$ for the signed inverse of the normalized
slit map with directions $`\lambda_{\tau s}`$, $`0\lt s<1`$.

1. The direct coefficient $`u_j`$ above.
2. The coefficient $`v_{ji}=[v^j]H_b(v)^i/B(j,i)`$, where $`i`$
   stays fixed in differences in $`j`$, and $`i,j-i`$ are bounded
   above and below by fixed positive multiples of $`p`$.

In the second case all constants can depend on those multiples.
For either sequence $`a_j`$ we will show

```math
\begin{aligned}
 |\Delta^m a_j|&=O_m(h^m),
 \\ |\Delta^m(a_j-1)|&=O_m(h^m p\sqrt x),
 \\ |\Delta^m\Re(a_j-1)|&=O_m(h^m p^2 x),
 \\ |\Delta d(\zeta a_j)|&\le O(h)(d(\zeta a_j)+p x)
          \quad (|\zeta|\le1).
\end{aligned}
\tag{4}
```

In the last line $`\zeta`$ is the same at both indices. No alignment
of its phase with the function is assumed.

### Estimates on compact disks

Write $`G=f`$ or $`H_b`$, with the corresponding Koebe function
$`G_0=K`$ or $`-K^{-1}(-v)`$, and write
$`G^\#(z)=\overline{G(\overline z)}`$. On compact subdisks of
radii one and $`1/4`$ respectively we have, including one derivative,

```math
 G-G_0=O(\sqrt x),\qquad G+G^\#-2G_0=O(x).
\tag{5}
```

For the inverse this follows directly from the ordered integral
representation. At degree $`l`$ each product has $`l-1`$ directions,
each with time density at most $`l-1`$, as in the [proof for
deletion](deletion.md) or by adding auxiliary uniforms below each
block time. Since
$`\int_0^1 |1-\lambda_{\tau s}|^2 ds\le 2x/\tau`$,
the expected squared difference of the product from one is at most
$`2(l-1)^3 x/\tau`$. This gives (5) by absolute convergence of the
Koebe inverse series with any fixed polynomial weights.

For clarity, the direct estimate also follows on every compact
disk from the radial flow, without a boundary regularity assumption.
Write $`g_s=w_s/s`$. Then
$`-\partial_s g_s=2\lambda_s g_s^2/(1+\lambda_s s g_s)`$.
On $`|z|\le r<1`$, Schwarz's lemma gives $`|s g_s|\le r`$ and
Bieberbach gives $`|g_s|\le K(r)`$ because $`g_s`$ is normalized
univalent. The same bounds hold for the reference flow with all
directions one. On the line segments between the respective values
of the flow and between the directions, the right side has bounded
first and second derivatives in both variables, since the denominator
has modulus at least $`1-r`$. The integral equation and Gronwall's
inequality bound the flow difference by
$`O(\int_0^1|1-\lambda_s|ds)=O(\sqrt x)`$. Taylor expansion at
the reference flow and addition of the equation with conjugate
directions cancel the imaginary linear change of direction. The
remaining forcing has integral $`O(x)`$, from
$`2(1-\Re\lambda_s)=|1-\lambda_s|^2`$ and the squared flow
difference. A second application of Gronwall gives the other
estimate. At the endpoint the reference flow is $`K`$. Cauchy's
formula on a slightly larger disk gives the derivative estimates.

### Fixed circles for the differences

Use a common positive radius for the coefficient at $`j`$ and for
all the finitely many shifts in the difference. Choose

```math
 r=\frac{n-j}{n+j}\quad\text{in case 1},\qquad
 r=\frac{j^2-i^2}{4j^2}\quad\text{in case 2}.
```

These radii stay in compact subintervals of $`(0,1)`$ and
$`(0,1/4)`$. Put $`W(t)=G(r e^{it})/G_0(r)`$, and use $`W_0`$
for its reference value. Write $`a_l=N_l/D_l`$ near $`j`$, where
$`N_l`$ is the normalized circle integral over $`[-\pi,\pi]`$ of

```math
 W(t)^l e^{-int}\quad\text{in case 1},\qquad
 W(t)^i e^{-ilt}\quad\text{in case 2},
```

and $`D_l`$ is the same expression integrated with $`W_0`$.
Cauchy's coefficient formula gives this quotient. At $`l=j`$,
$`D_j`$ is respectively $`K_j(n)r^n/K(r)^j`$ and
$`B(j,i)r^j/G_0(r)^i`$. Stirling's bounds give
$`D_j\asymp p^{-1/2}`$. In the first formula use
$`K_j(n)=(2j/(n+j))\binom{n+j}{n-j}`$ and in the second use
$`G_0(r)=(j-i)/(j+i)`$. In both formulas the powers cancel
the exponential part of the binomial.

The coefficients of $`G`$ are dominated in modulus by those of
$`G_0`$. The first two terms in the series for $`W`$ have moduli
bounded below by a fixed positive constant, by (5) and the choice
of radius. Their relative phase is $`t+\theta`$, where
$`|\theta|=O(\sqrt x)`$. Bounding all other terms absolutely gives

```math
 |W(t)|\le\exp\{-c_1\,\mathrm{dist}(t+\theta,2\pi\mathbb Z)^2\}
\tag{6}
```

for a uniform $`c_1>0`$. Indeed the loss in the triangle inequality
for two vectors of lengths $`a,b`$ at angle $`u`$ is at least
$`ab(1-\cos u)/(a+b)`$. The reference has the same estimate at
$`\theta=0`$.

A difference of order $`m`$ inserts the factor $`(W-1)^m`$ in
case 1 and $`(e^{-it}-1)^m`$ in case 2. Their moduli are at most
$`O_m((|t|+\sqrt x)^m)`$. Integrating (6) to a power comparable
to $`p`$ gives $`|\Delta^m N_j|=O_m(p^{-1/2}h^m)`$, since the
shift is $`O(\sqrt{\log p/p})`$. At the reference it gives
$`|\Delta^m D_j|=O_m(p^{-(m+1)/2})`$. These upper bounds hold at
all fixed shifts, so $`D_l\asymp p^{-1/2}`$ there too. By the
finite difference product rule applied to $`D_l a_l=N_l`$, we get
the first line of (4). Explicitly we use

```math
 \Delta^m(ab)_j=\sum_{q=0}^m\binom mq
          (\Delta^q a)_j(\Delta^{m-q}b)_{j+q}.
\tag{7}
```

For $`p x\ge1`$ the other lines of (4) now follow directly.
It remains to retain the small factors of $`x`$ when $`p x\le1`$.

### Retaining the loss at arbitrarily small perturbations

Let $`p x\le1`$. Remove the constant phase
$`b=G(r)/|G(r)|`$, writing $`\widetilde W=\overline b W`$.
By (5), $`|1-b|=O(\sqrt x)`$. With
$`\widetilde W^\#(t)=\overline{\widetilde W(-t)}`$ we have

```math
\begin{aligned}
 |\widetilde W-W_0|&=O(x+|t|\sqrt x),
 \\ |\widetilde W+\widetilde W^\#-2W_0|&=O(x).
\end{aligned}
\tag{8}
```

The first follows at zero from $`|G(r)|-G_0(r)=O(x)`$, and then
from the derivative bound in (5). The second follows by expanding
$`\overline b W+b W^\#`$ and using $`1-\Re b=O(x)`$.

Let $`\widetilde a_l`$ denote the ratio of integrals with the phase
removed. Put $`e=\sqrt{px}`$. We claim

```math
 |\Delta^m(\widetilde a_j-1)|=O_m(e p^{-m/2}),\qquad
 |\Delta^m\Re(\widetilde a_j-1)|=O_m(e^2 p^{-m/2}).
\tag{9}
```

To see this, Taylor expand the integrand of the differenced
numerator in its argument $`w`$ at $`W_0`$. The polynomial being
expanded is $`w^j(w-1)^m`$ in case 1 and
$`w^i(e^{-it}-1)^m`$ in case 2, apart from a unit factor.
On the segments from $`W_0`$ to $`\widetilde W`$ and
$`\widetilde W^\#`$, the derivatives of orders $`a=0,1,2`$ are
bounded by

```math
 O_m\left(p^{a-m/2}(1+\sqrt p\,|t|)^m
                      \exp(-c_2 p t^2)\right)
```

for some $`c_2>0`$. Indeed $`|w-1|=O(|t|+p^{-1/2})`$ and
each power of order comparable to $`p`$ is bounded by a constant
times the displayed Gaussian by (6), convexity of the disk and
$`\theta=O(p^{-1/2})`$. Each differentiation of $`(w-1)^m`$
loses at most a factor $`\sqrt p`$ in this bound.

By (8) each argument change costs at most
$`O(e(1+\sqrt p\,|t|)/p)`$. For the real part, average the two
expansions, since after integration the reflected expression is the
conjugate. The linear terms now use an argument change $`O(e^2/p)`$.
The two quadratic remainders are bounded using the squared first
estimate. Integration gives the bounds of (9) times $`p^{-1/2}`$
for the difference from the reference numerator. Dividing by the
real denominator sequence via (7) proves (9).

To restore the phase write
$`a_l=b^{q_l}\widetilde a_l`$, with $`q_l=l`$ or $`q_l=i`$
respectively. For the geometric sequence in case 1, differences
of positive order $`m`$ insert $`(b-1)^m`$, and in case 2 they
vanish. At order zero the difference from one is $`O(p\sqrt x)`$
and its real part is $`O(p^2 x)`$. At order one use
$`|\Re((b-1)b^j)|\le O(x)+O(\sqrt x)|b^j-1|=O(px)`$.
At orders $`m\ge2`$ use
$`|b-1|^m=O_m(x p^{-(m-2)/2})`$. Together with (7) and (9)
these give the second and third lines of (4), including the cross
term in the real part.

For the endpoint estimate put $`\omega=\zeta b^{q_j}`$,
$`b_1=b^{q_{j+1}-q_j}`$ and
$`D=b_1\widetilde a_{j+1}-\widetilde a_j`$. By (9) with orders
zero and one,

```math
 |D|=O(\sqrt x),\qquad |\Re D|=O(\sqrt p\,x).
```

Also $`|\Im\omega|\le\sqrt{2d(\zeta a_j)}+O(e)`$ by (9) and
$`|\Im v|\le\sqrt{2d(v)}`$ in the disk.
Thus $`|\Re(\omega D)|\le O(p^{-1/2})(d(\zeta a_j)+p x)`$
by the arithmetic-geometric mean inequality. This completes (4).

## 3. Splitting the inverse at a fixed time

Write $`H_a`$ for the signed inverse of $`w_\tau/\tau`$.
The flow from time $`\tau`$ to zero, rescaled to start at one,
has directions $`\lambda_{\tau s}`$. Inverting the composition gives

```math
 H(v)=H_a(H_b(\tau v)/\tau).
\tag{10}
```

Let $`A_i`$ be the coefficient of degree $`i`$ in $`H_a^k`$
when all directions are one, and write the actual coefficient
as $`A_i\alpha_i`$. The ordered integrals over times in
$`[\tau,1]`$ give $`A_i>0`$ for $`i\ge k`$,
$`|\alpha_i|\le1`$ and

```math
 d(\alpha_i)=O((i-k)^3 x).
\tag{11}
```

Indeed as in (5), add auxiliary uniforms below each time to replace
its power in the integral. Condition also on which uniforms lie
above $`\tau`$. For those above, only rank constraints remain on
that interval, giving density at most $`(i-k)/(1-\tau)`$
for every block time. The case $`i=k`$ is exact.

At the reference map, (10) shows that the following are probabilities
on $`k\le i\le j`$:

```math
 P_j(i)=\frac{A_i\,\tau^{j-i} B(j,i)}{B(j,k)}.
```

Extend them by zero elsewhere. The same expansion for general
directions gives

```math
 \xi_j=\sum_i P_j(i)\alpha_i v_{ji}.
\tag{12}
```

This distribution has a particularly simple ratio on common support:

```math
 \frac{P_{j+1}(i)}{P_j(i)}
  =\frac{\tau((j+1)^2-k^2)}{(j+1)^2-i^2}.
\tag{13}
```

### Concentration and differences of the probabilities

Put $`b_j=\sqrt{(1-\tau)j^2+\tau k^2}`$.
Both $`b_j`$ and $`j-b_j`$ are comparable to $`p`$ by (1).
Outside $`|i-b_j|\le\sqrt p\log p`$ the total probability
is smaller than $`p^{-D}`$ for every fixed $`D>0`$ once $`p`$
is sufficiently large. This holds also for any fixed shifts of
$`j`$ with the same central set.

Here are details allowing for the changing support.
The ratio in (13) minus one is
$`(i^2-b_{j+1}^2)/((j+1)^2-i^2)`$.
Put $`t=\sqrt p\log p`$. The center increases by at most one
per step. On the upper tail, for the next $`\lfloor t/4\rfloor`$
steps the ratios are at least $`1+c_3 t/p`$, for a uniform
$`c_3>0`$, since the numerator of the difference is bounded
below by a positive multiple of $`pt`$ and the denominator is
at most $`O(p^2)`$. Compare to the probability at the last step.
On the lower tail $`i`$ stays in support for the same number of
steps backwards, since $`j-b_j`$ is comparable to $`p`$.
The forward ratios there are at most $`1-c_3 t/p`$. In either
direction the original probabilities are bounded by a multiple of
$`\exp(-c_4(\log p)^2)`$ times a probability distribution.
Fixed shifts only change the initial separation by a bounded amount.

In the central set the ratio is $`1+O(h)`$, and for any fixed
positive order $`m`$,

```math
 |\Delta^m P_j(i)|\le O_m(h^m)P_j(i).
\tag{14}
```

Indeed the rational ratio as a function of $`j`$ has derivatives
of order $`a\ge1`$ bounded by $`O_a(p^{-a})`$ on all fixed shifts,
by scaling all indices by $`p`$ and using the separation of $`i`$
from $`j`$. This also bounds the differences of order $`a`$ by
iterated integration. The ratio minus one therefore has differences
of order $`a\ge0`$ bounded by $`O_a(h^{a+1})`$.
Induct in (7) using $`\Delta P_j(i)=P_j(i)`$ times the ratio
minus one and the comparability at bounded shifts.

## 4. Combining the estimates

In the central set use (4) for both $`u_j`$ and $`v_{ji}`$.
For fixed $`i`$ write

```math
 F_j(i)=\alpha_i v_{ji} u_j,\qquad L_j(i)=d(\eta F_j(i)).
```

By changing one of the two varying factors at a time in the last
line of (4),

```math
 |\Delta L_j(i)|\le O(h)(L_j(i)+p x).
\tag{15}
```

At all fixed orders, (4), (7) and (11) give

```math
 |\Delta^m L_j(i)|\le O_m(h^m)(d(\eta)+p^3 x).
\tag{16}
```

To spell out the small-perturbation bound, when $`p^3 x\ge1`$
just use the absolute estimates. Otherwise, each of the three
factors minus one has differences of order $`a`$ bounded by
$`O_a(h^a p^{3/2}\sqrt x)`$, with real part bounded by
$`O_a(h^a p^3 x)`$. Expand their product about one. Products of
at least two differences from one already have the smaller real
bound in modulus. For the linear terms take real parts after
multiplying by $`\eta`$ and use
$`|\Im\eta|\le\sqrt{2d(\eta)}`$. This proves (16).

Even outside the central set, at each supported index we have
$`d(F_j(i))=O(p^3 x)`$. Indeed for the inverse factors use the
ordered integral bound of (11) and its counterpart over the full
interval for $`H_b^i`$, of cost $`O((j-i)^3x/\tau)`$.
For the direct factor use (4) at order zero.
Here and below $`d(uv)\le2d(u)+2d(v)`$ in the disk, by representing
$`u,v`$ as means of independent unit variables and applying the
squared triangle inequality. Thus
$`L_j(i)=O(d(\eta)+p^3x)`$ at all supported indices. Conversely
$`d(\eta)\le O(L_j(i)+p^3x)`$ by the same unit-variable
argument applied to the factors $`\eta V`$ and $`\overline V`$,
where $`V`$ has mean $`F_j(i)`$. Averaging this last inequality
proves (3).

Finally $`z_j=\sum_i P_j(i)L_j(i)`$. The contribution of the
noncentral set at any fixed shift is at most
$`O_D(p^{-D})(d(\eta)+p^3 x)`$ for every fixed $`D`$.
In the central set, (14), (16) and (7) prove the higher difference
bound of (2). For the first difference, use (15) and the ratio
$`1+O(h)`$ inside the sum. The omitted terms are absorbed by
(3) with $`D`$ large. This gives both assertions of (2).
