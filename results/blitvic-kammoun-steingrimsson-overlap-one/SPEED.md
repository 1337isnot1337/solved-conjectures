# Checking the physical potential

[Transfer criterion](TRANSFER.md) · [Six-letter theorem](SIX.md) · [Attribution and audit](SIX-AUDIT.md)

Let $`f(x)=x(1-x)`$, $`T(x)=\int_0^x f(y)^{1/3}\,dy`$, $`L=T(1)`$, $`X=T^{-1}`$, and put

```math
 V(t)=f(X(t))^{1/3},\qquad a(t)=V'(t)/V(t),\qquad q(t)=a(t)^2-a'(t).
```

We verify both inequalities (1) of [the criterion](TRANSFER.md). We use the exterior Cauchy formula of [Agent 22, Section 2](https://github.com/FlareZ123/sniper/blob/65e94f10b332cee50872d4f6741c4f9e5111a966/problems/regular-packing-moment-positivity/im-results/overlap-one-optical-star-agent22.md) and the absolute bound of [Agent 2, Section 1](https://github.com/FlareZ123/sniper/blob/main/problems/regular-packing-moment-positivity/im-results/overlap-one-physical-local-and-cubic-obstruction-agent2.md). The vertical average with its two complex multipliers is the estimate needed for our comparison. We include the analytic details.

## 1. The exterior Cauchy formula

The inverse extends holomorphically to the plane cut along $`(-\infty,0]`$ and $`[L,\infty)`$. On this domain one has

```math
 a(t)=p(t)-p(L-t),\qquad
 p(t)=\frac1{4t}-\int_0^\infty \frac{\kappa(ds)}{t+s},
 \qquad \kappa\ge0,\qquad \int_0^\infty \kappa(ds)=\frac1{20}.       \tag{1}
```

To see this, continue the two cube roots in $`T'`$ from $`(0,1)`$ into the upper half-plane. The argument of their product is between $`-\pi/3`$ and $`\pi/3`$. Its real part is positive, so the difference quotient of $`T`$ on any straight segment in that half-plane is nonzero. The negative real boundary maps to the ray of angle $`4\pi/3`$ from zero, and the boundary past one maps to the ray of angle $`-\pi/3`$ from $`L`$. At infinity,

```math
 T(x)=\frac35 e^{-i\pi/3}x^{5/3}(1+O(|x|^{-1}))
```

uniformly in the closed upper half-plane, by expanding the derivative at large radius and integrating radially. Hence the image covers the upper half-plane. Indeed it meets it just above $`(0,L)`$ and has no boundary point in it, by boundedness of preimages of bounded sets and the boundary description. The same description puts the open exterior real rays in the image as interior points. Reflect the inverse and glue over $`(0,L)`$. We also have $`a(L-t)=-a(t)`$ by symmetry.

Near zero,

```math
 T(x)=\frac34 x^{4/3}(1-4x/21+O(x^2)),\qquad
 X(t)=C t^{3/4}(1+C t^{3/4}/7+O(t^{3/2})),\quad C=(4/3)^{3/4}.
```

Thus $`a(t)=1/(4t)+O(|t|^{-1/4})`$ there. The other endpoint follows by symmetry. At infinity $`a(t)=2/(5t)+O(|t|^{-8/5})`$ by the expansion above and $`a(t)=f'(X(t))/(3 f(X(t))^{4/3})`$.

We need the sign of the imaginary part on the exterior upper bank. For $`t\lt 0`$ on that bank write $`X(t)=-r+iy`$. Initially $`r,y>0`$. The curve stays to the left of the imaginary axis since for $`x`$ on the positive imaginary axis

```math
 T(x)=x^{4/3}\int_0^1 s^{1/3}(1-sx)^{1/3}\,ds
```

has argument strictly between $`\pi/2`$ and $`2\pi/3`$. Write $`A=\arctan(y/r)`$, $`B=\arctan(y/(1+r))`$. In the same formula at $`x=-r+iy`$ the argument lies strictly between $`(4\pi-4A-B)/3`$ and $`(4\pi-4A)/3`$. It is $`\pi`$, so $`y\lt r`$. Since $`X'=1/T'(X)`$ has positive real part, $`r`$ increases as $`t`$ decreases. With derivatives now in $`r`$,

```math
 y'=\tan((\pi-A-B)/3)>0.
```

Set $`J=A+B`$. The endpoint expansion gives $`y=r-2r^2/7+O(r^3)`$ and $`J=\pi/4+6r/7+O(r^2)`$, with differentiable expansions in $`r`$. Write

```math
 P=y',\qquad D_j=(r+j)^2+y^2,\qquad N_j=(r+j)P-y .
```

We have $`J'=N_0/D_0+N_1/D_1`$. At a zero of $`J'`$, one has $`N_0\lt 0\lt N_1`$ and $`P'=N_j'=0`$, so

```math
 J''=-2\frac{N_0}{D_0}\left(
 \frac{r+yP}{D_0}-\frac{r+1+yP}{D_1}\right)>0.
```

The numerator in parentheses is $`r^2+r-y^2+yP(2r+1)>0`$. Thus there can be no first zero of the initially positive derivative. Since the argument of $`f(X)`$ is $`\pi-J`$, this proves $`\Im a(t+i0)>0`$ on the negative ray. Reflection and symmetry give the same sign on the other upper bank.

Subtract $`1/(4t)+1/(4(t-L))`$ from $`a(t)`$ and apply Cauchy's formula around the cuts. The endpoint arcs vanish by the endpoint bounds and the outer circle vanishes by decay. The residual is

```math
 -\int_{\mathbb R\setminus[0,L]} \frac{\Im a(s+i0)}{\pi(t-s)}\,ds .
```

The density is integrable by the same expansions, since the leading terms are real on the rays. Multiply by $`t=iR`$ and take $`R\to\infty`$ to find the total mass $`1/2-2/5=1/10`$ by dominated convergence. The rays have equal mass. Reflection of the negative ray onto $`[0,\infty)`$ gives (1).

## 2. Absolute bound

Write $`z=x+iy`$, $`b=L-x`$, $`A=|z|^{-2}`$, $`B=|L-z|^{-2}`$ and assume $`0\le y\le\min(x,b)/\sqrt3`$. For $`s\ge0`$ both $`w=z/(z+s)`$ and $`w^2`$ lie in the disk $`\Re w\ge |w|^2`$. The second inequality follows from

```math
 |z+s|^4(\Re(w^2)-|w|^4)=2sx|z|^2+s^2(x^2-y^2)\ge0 .
```

The disk is convex, contains zero and is contained in $`|1-w|\le1`$. Integrate against $`4\kappa`$ and fill the remaining mass with zero. By (1),

```math
 |p(z)|\le 1/(4|z|),\qquad |p'(z)|\le 1/(4|z|^2).
```

Also $`\Re p(z)\ge xA/5`$ since $`\Re (z+s)^{-1}`$ decreases in $`s\ge0`$. The imaginary part is between $`-yA/4`$ and zero. The analogous bounds at $`L-z`$ give

```math
 \Re\big(p(z)\overline{p(L-z)}\big)
 \ge AB(xb/25-y^2/16)\ge0 .
```

Consequently $`|a(z)|^2\le (A+B)/16`$, so $`|q(z)|\le (5/16)(A+B)\le Q(x)`$.

## 3. Vertical averages

Fix either sign in the multiplier $`1\pm i/\sqrt3`$, and $`0<h\le\min(x,b)/\sqrt3`$. For a pole term $`(r+iy)^{-2}`$ with $`r\ge\sqrt3 h`$ the average over $`0\le y\le h`$ of its real part after multiplication is

```math
 \Re\frac{1\pm i/\sqrt3}{r(r+ih)}
 =\frac{r\pm h/\sqrt3}{r(r^2+h^2)}.
```

Replacing $`iy`$ by $`-iy`$ interchanges the signs. Both expressions are decreasing in $`r`$ and at least $`1/(2r^2)`$. For the only delicate derivative, that of the minus expression, the numerator after clearing its positive denominator is $`-2r^3+(h/\sqrt3)(3r^2+h^2)\lt 0`$. Thus for each of the two terms in $`-a'=-p'(z)-p'(L-z)`$ the shifts in (1) subtract at most $`1/20`$ times the unshifted average. Together these terms contribute at least

```math
 \frac12(1/4-1/20)(x^{-2}+b^{-2})=\frac1{10}(x^{-2}+b^{-2}).
```

For the other part of $`q`$, completing the square yields

```math
 \Re\big((1\pm i/\sqrt3)a(z)^2\big)
 \ge -\frac43(\Im a(z))^2
 \ge -\frac{y^2}{12}(x^{-2}+b^{-2})^2 .
```

The average of $`y^2`$ is $`h^2/3`$, and $`h^2(x^{-2}+b^{-2})\le 2/3`$. The loss is therefore at most $`(x^{-2}+b^{-2})/54`$. The required lower bound follows since $`(1/10-1/54)/(5/16)=176/675`$.
