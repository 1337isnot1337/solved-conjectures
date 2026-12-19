# A positive contour for Gaussian minima on the root lattice of type A

For $`N\ge2`$, let $`x\in\mathbb R^N`$ have coordinate sum zero and set

```math
 P_\alpha(x)=\sum_{m\in\mathbb Z^N,\ \sum m_i=0}
             e^{-\alpha\|m-x\|^2},\qquad \alpha>0.
```

**Theorem.** The only minimizing classes modulo $`A_{N-1}`$ are those
with common coordinate residue $`k/N`$ for $`k`$ nearest to $`N/2`$.

These are precisely the deep holes, as checked in the
[companion proof](UNIVERSAL.md). That argument gives the conclusion
for $`N\ge4`$ and $`\alpha\ge16/5`$. Here we prove it for all even
$`N`$ at every scale and for odd $`N\ge5`$ whenever
$`a=\pi^2/\alpha\ge3`$. These ranges overlap since
$`\pi^2>48/5`$. The triangular case $`N=3`$ is classical.

The main idea is to adjust the radius on the coefficient contour so
that the phases cancel pointwise. Even $`N`$ then allows every factor
to attain its minimum at the same time. For odd $`N`$, the phase
constraint leaves a discrepancy of at least $`\pi`$ in suitable
coordinates. A supporting inequality shows that distributing exactly
$`\pi`$ equally is optimal, including the cost of changing the radius.

## 1. Positive integral

For real $`y`$ put

```math
 F_y(z)=\sum_{m\in\mathbb Z} e^{-\alpha(m-y)^2}z^m .
```

This is holomorphic for $`z\ne0`$. For $`0\lt\theta\lt\pi`$ write
$`d_\theta(y)=\arg F_y(e^{i\theta})/\theta`$, with the argument
continued in $`\theta`$ from zero at zero. Indeed the
[Jacobi triple product](https://dlmf.nist.gov/20.5) gives

```math
 F_y(z)=e^{-\alpha y^2}\prod_{k\ge1}(1-e^{-2\alpha k})
 (1+e^{2\alpha y-(2k-1)\alpha}z)
 (1+e^{-2\alpha y-(2k-1)\alpha}z^{-1}).
```

There are no zeros on this arc. Each variable factor contributes
$`2\alpha r\sin\theta/|1+r e^{i\theta}|^2>0`$ to the derivative of
the argument in $`y`$, with $`r`$ the corresponding positive
exponential. The products and the differentiated sums converge
locally uniformly. Thus $`d_\theta`$ has positive derivative. It is
odd and satisfies $`d_\theta(y+1)=d_\theta(y)+1`$, by conjugation
and $`F_{y+1}(z)=zF_y(z)`$. In particular it fixes half-integers
and $`|d_\theta(y)-y|\le1`$.

Choose the unique real $`q=q(\theta)`$ such that

```math
 \sum_i d_\theta(x_i+q)=0 .
```

It is smooth on the open arc and $`|q|\le1`$. On
$`z=e^{2\alpha q+i\theta}`$ we have

```math
 F_{x_i}(z)=e^{2\alpha q x_i+\alpha q^2} F_{x_i+q}(e^{i\theta}).
```

The product over all coordinates is positive real. Consequently

```math
 P_\alpha(x)=\frac1\pi\int_0^\pi e^{\alpha N q^2}
                  \prod_i|F_{x_i+q}(e^{i\theta})|\,d\theta .
```

To see this, integrate $`\prod_i F_{x_i}(z)\,dz/z`$ on the upper
unit semicircle. Its imaginary part is $`\pi P_\alpha(x)`$ by taking
the constant Laurent coefficient and using real coefficients. On
$`[\epsilon,\pi-\epsilon]`$ deform to the new curve with radial
segments at the ends. Cauchy's theorem applies in the upper half-plane.
The imaginary parts on the segments tend to zero since the product
is real on the real axis, the radii stay in a compact subinterval of
$`(0,\infty)`$ and the lengths in log radius are bounded. On the new
curve the imaginary part of $`dz/z`$ is $`d\theta`$. All displayed
integrands of the resulting real integral are bounded up to the
ends. We need no limit of the derivative of $`q`$ there.

## 2. Coordinates for the phase and the modulus

Fix $`0\lt\theta\lt\pi`$. Write $`s=\theta/\pi`$, $`a=\pi^2/\alpha`$,
$`u=a(1-s)`$. Put $`y=1/2+z/(2\pi)`$, now using $`z`$ as a real
angle in $`[-\pi,\pi]`$. Poisson summation gives

```math
 F_y(e^{i\theta})
 =\sqrt{\pi/\alpha}\ e^{-\theta^2/(4\alpha)+i\theta y}
   \sum_{m\in\mathbb Z}e^{-a m^2+as m-2\pi i m y}.
```

For $`w>0`$ define

```math
 f_w(z)=\tfrac12\log\frac{\cosh w-\cos z}{\cosh w-1},\qquad
 j_w(z)=\arg(1-e^{-w-iz})
       =\arctan\frac{\sin z}{e^w-\cos z}.
```

With $`w_r^-=u+2ar`$ and $`w_r^+=2a(r+1)-u`$ for $`r\ge0`$, let

```math
 \begin{aligned}
 L(z)&=\sum_{r\ge0}\big(f_{w_r^-}(z)+f_{w_r^+}(z)\big),
\\ J(z)&=\sum_{r\ge0}\big(j_{w_r^-}(z)-j_{w_r^+}(z)\big),
 \qquad G(z)=z+2J(z)/s,\qquad H(z)=G(z)-z .
 \end{aligned}
```

A second use of the triple product gives

```math
 L(z)=\log\frac{|F_y(e^{i\theta})|}{|F_{1/2}(e^{i\theta})|},
 \qquad G(z)=2\pi(d_\theta(y)-1/2).
```

Indeed the variable factors are $`1-e^{-w_r^- - iz}`$ and
$`1-e^{-w_r^+ + iz}`$. For the phase, both lifts agree at $`z=0`$
and are continuous. All the series here and their angle derivatives
converge uniformly for fixed $`a,s`$. Thus $`G`$ is odd with positive
derivative and maps the interval onto itself. Also $`L`$ is even,
nonnegative and zero only at zero.

Write $`x_i+q=m_i+1/2+z_i/(2\pi)`$ with integers $`m_i`$ and
$`z_i\in[-\pi,\pi]`$. The phase constraint and the zero coordinate
sum give

```math
 \sum_i G(z_i)=-2\pi\sum_i m_i-N\pi,\qquad
 \sum_i H(z_i)=-2\pi N q .
```

The log of the integrand relative to $`|F_{1/2}(e^{i\theta})|^N`$
is therefore

```math
 \mathcal E=\sum_i L(z_i)+\frac N{4a}\overline H^{\,2},
 \qquad \overline H=\frac1N\sum_i H(z_i).
```

For even $`N`$ this has minimum zero, attained precisely when all
angles are zero. This forces $`q=0`$ and common residue $`1/2`$.
Conversely those residues give $`q=0`$ and all angles zero.

## 3. Reduction for odd $`N\ge5`$

Assume $`a\ge3`$. Reflect all angles if necessary to have
$`\sum_i G(z_i)\ge\pi`$, possible by parity. Set

```math
 b=\pi/N,\qquad G(t)=b,\qquad c=\frac{b-t}{2a},\qquad
 \ell=\frac{L'(t)-c}{G'(t)},\qquad M(z)=L(z)-cz-\ell G(z).
```

We will prove $`c>0`$, $`\ell\ge0`$, and that $`M`$ is strictly
minimized at $`t`$. By the tangent inequality for the square,
using $`H(t)=b-t`$, this gives

```math
 \mathcal E-N\left(L(t)+\frac{H(t)^2}{4a}\right)
 \ \ge\ \sum_i\big(M(z_i)-M(t)\big)
 +(c+\ell)\left(\sum_i G(z_i)-Nb\right)\ \ge\ 0 .
```

Equality requires all $`z_i=t`$ after the possible reflection.
The unreversed equality case has $`q=(t-b)/(2\pi)`$ and common
original residue $`1/2+b/(2\pi)`$. Conversely this residue gives
precisely that solution of the phase equation at every angle
$`\theta`$. Reflection gives the other class. Thus these pointwise
comparisons give the full assertion on integration, with strict
inequality at every interior $`\theta`$ for every other class.

### Preliminary bounds

For $`0\le z\le\pi`$ put

```math
 \rho=\tanh(u/2),\qquad
 T_w(z)=z+2j_w(z)
       =2\arctan\!\left(\frac{\tan(z/2)}{\tanh(w/2)}\right),
```

with the endpoint interpreted by continuity. Direct differentiation gives

```math
 f_w'(z)=-\partial_w j_w(z)=\frac{\sin z}{2(\cosh w-\cos z)},\quad
 T_w'(z)=\frac{\sinh w}{\cosh w-\cos z},\quad
 2\sinh w\,f_w'(z)=\sin T_w(z).
```

The first kernel decreases in $`w`$. Its integral on the initial
fraction $`s`$ of each block $`[u+2ar,u+2a(r+1)]`$ is at least
$`s`$ times the integral on the whole block. Summing gives
$`J(z)\ge s j_u(z)`$. In particular $`G(z)\ge T_u(z)\ge z`$, with
the second inequality strict in the interior. Hence $`0\lt t\lt b`$,
$`c>0`$, and for $`w\ge u`$,

```math
 T_w(t)\le T_u(t)\le b,\qquad
 t\le2\rho\tan(b/2)\le0.65\rho\le0.325u.
```

We use $`b\le\pi/5`$, $`\tan(\pi/10)\lt0.325`$,
$`\sin(\pi/5)\lt0.588`$ and $`\cos(\pi/5)>0.8`$, for instance by
$`\cos(\pi/5)=(1+\sqrt5)/4`$. All decimal bounds below are rational.

## 4. Supporting inequality when $`u\ge4/3`$

For every $`z\in[0,\pi]`$ the kernel $`1/(\cosh w-\cos z)`$ is
convex in $`w\ge u`$. Indeed the sign of the second derivative is
that of $`\cosh^2 w+\cosh w\cos z-2`$, nonnegative since
$`\cosh w\ge2`$. Thus the trapezoid bound on each interval
$`[w_r^-,w_r^+]`$ of length $`2as`$ gives

```math
 c=J(t)/(as)\le L'(t).
```

In particular $`\ell\ge0`$. Also $`G`$ is concave on $`[0,\pi]`$.
In fact $`j_w''(z)=-\sin z\,\sinh w/[2(\cosh w-\cos z)^2]`$
is increasing in $`w`$ by the same convexity, so each difference
in $`J`$ is concave.

Each $`f_w`$ for $`w\ge u`$ is strictly above its tangent at $`t`$
on $`[0,\pi]`$ except at $`t`$ itself. To verify this, $`f_w''`$ has
the sign of $`\cosh w\cos z-1`$, positive through $`t`$ and changing
sign only once. It suffices to check the far endpoint since the
tangent gap is concave beyond the inflection point. We have
$`f_w(t)\le t f_w'(t)`$ and

```math
 \begin{aligned}
 2\sinh w\, f_w(\pi)
 &=2\sinh w\log\frac{1+e^{-w}}{1-e^{-w}}
 \ge2(1-e^{-2w})\ge 2(1-e^{-8/3})
\\ &>\pi\sin(\pi/5)\ge \pi\sin T_w(t)=2\sinh w\,\pi f_w'(t).
 \end{aligned}
```

For the strict numerical comparison one can use $`e^{8/3}>14`$
and $`\pi\lt22/7`$. Summing the tangent bounds and using concavity
of $`G`$ proves that $`M`$ lies strictly above its horizontal tangent
at $`t`$ elsewhere on $`[0,\pi]`$. Thus $`M(t)\lt M(0)=0`$. On the
negative half, $`M(z)\ge0`$ since $`G`$ is increasing and odd.

## 5. Supporting inequality when $`0\lt u\le4/3`$

Write $`C=\cosh u`$, $`S=\sinh u`$, $`v=\cos z`$, $`D=C-v`$.
Here $`C\lt2.03`$, $`\rho\lt7/12`$ and $`s\ge5/9`$.
Separate the first factor from all the others, putting

```math
 \begin{aligned}
 P(v)&=\sum_{m\ge1}\sum_{w=2ma\pm u}\frac1{\cosh w-v},
\\ R(z)&=\sum_{m\ge1}\big(j_{2ma-u}(z)-j_{2ma+u}(z)\big),
 \qquad Q(v)=R'(z).
 \end{aligned}
```

In particular $`R\ge0`$ for $`0\le z\le\pi`$. We have

```math
 \begin{aligned}
 J&=j_u-R,\qquad sG=T_u-(1-s)z-2R,
\\ 2L'&=\sin z\,(1/D+P),\qquad
 sG'=S/D-(1-s)-2Q .
 \end{aligned}
```

### Uniform tail estimates

On $`[-1,1]`$, where primes on $`P,Q`$ are derivatives in $`v`$,

```math
 \begin{aligned}
 0\le P\le0.022,\quad &|P'|\le0.0005,\quad |P''|\le0.000023,
\\ |Q|\le0.011,\quad &|Q'|\le0.012,\quad |Q''|\le0.0005 .
 \end{aligned}
```

Indeed for each tail parameter write $`r=e^{-w}`$ and
$`A=1-2rv+r^2`$. Then $`r\le e^{-14/3}\lt0.01`$,
$`A\ge0.99^2`$, and the sum of all $`r`$ is
$`2C/(e^{2a}-1)\le4.06/399\lt0.0102`$. For $`P`$ the summand
is $`p=2r/A`$ with derivatives $`p^2,2p^3`$. For $`Q`$ the unsigned
choice of summand, before taking differences, is

```math
 j_w'(z)=\frac{rv-r^2}{A},\qquad
 \frac{d}{dv}j_w'(z)=\frac{r(1-r^2)}{A^2},\qquad
 \frac{d^2}{dv^2}j_w'(z)=\frac{4r^2(1-r^2)}{A^3}.
```

These formulas give all the stated bounds by absolute summation.
Moreover $`Q(\cos t)\ge0`$ because $`2j_w'(t)+1=\sinh w/(\cosh w-\cos t)`$
decreases in $`w`$ for $`\cosh w\cos t>1`$, as holds on all tail
intervals.

### Slopes and endpoints

Put $`D_t=C-\cos t`$. First,

```math
 c=J(t)/(as)\le\frac{\sin t}{(a-u)(e^u-\cos t)}
 \le \frac{\sin t}{2D_t}\le L'(t).
```

The first inequality uses $`R(t)\ge0`$ and $`\arctan h\le h`$ for
$`h\ge0`$. The second follows from

```math
 \frac{2D_t}{e^u-\cos t}\le
 1+\frac{1-\cos t}{e^u-\cos t}\le
 1+\frac{t^2}{2u}\lt1.071\lt5/3\le a-u .
```

Hence $`\ell\ge0`$. Also $`D_t\le1.23`$, and the half-angle formula
with $`T_u(t)\le b`$ gives

```math
 \frac{S}{D_t}
 =\frac{\cos^2(T_u(t)/2)+\rho^2\sin^2(T_u(t)/2)}{\rho}
 \ge\frac{0.9}{\rho}\ge1.54,\qquad
 \frac{\sin t}{S}\le0.325(1-\rho^2).
```

For the latter use $`\sin t\le2\rho\tan(b/2)`$ and
$`S=2\rho/(1-\rho^2)`$. Thus $`1\lt G'(t)\le1/(s\rho)`$, using
the sign of $`Q(\cos t)`$ for the upper bound. We obtain

```math
 0\le K:=2\ell/s \le \frac{2L'(t)}{sG'(t)}
 \le 0.325(1-\rho^2)
 \frac{1+1.23\cdot0.022}{1-(1-s+0.022)/1.54}
 \lt\tfrac12 .
```

Moreover $`L'(t)/G'(t)\le0.175(1-\rho^2)`$, since
$`s/[1-(1-s+0.022)/1.54]\le 1/(1-0.022/1.54)`$.
As $`T_u'(z)\le1/\rho`$ and $`T_u(t)\ge sb`$, we have
$`t\ge\rho sb`$. Therefore $`c\le(\pi/30)(1-s\rho)`$, and

```math
 c+\ell=c(1-1/G'(t))+\frac{L'(t)}{G'(t)}
 \le 0.105(1-5\rho/9)^2+0.175(1-\rho^2)=:B(\rho).
```

On $`0\lt\rho\le7/12`$ we have $`-\log\rho>\pi B(\rho)`$.
Indeed $`-\log\rho-\pi B(\rho)`$ is decreasing since
$`\pi|B'(\rho)|\lt1.02\lt12/7`$, and
$`\pi B(7/12)\lt0.514\lt10/19\le\log(12/7)`$, the last estimate
by $`\log x\ge2(x-1)/(x+1)`$ for $`x\ge1`$. This proves

```math
 M(\pi)=L(\pi)-\pi(c+\ell)\ge f_u(\pi)-\pi(c+\ell)
       =-\log\rho-\pi(c+\ell)>0.
```

### No other minimum

For $`0\lt z\lt\pi`$, regard $`2D M'(z)`$ as a function of
$`v=\cos z`$, and put $`h=\sqrt{1-v^2}`$. Then

```math
 \mathcal D(v)=h(1+DP)-2cD-KS+KD(1-s+2Q).
```

This function is strictly concave. Indeed $`D\le3.03`$, so the
tail bounds give $`|(DP)'|\lt0.024`$, $`|(DP)''|\lt0.0011`$,
$`|(DQ)''|\lt0.026`$. Since $`h''=-1/h^3`$ and $`|h'|\le1/h`$,

```math
 \mathcal D''(v)\le-1/h^3+0.048/h+0.0011+0.026\lt0 .
```

By construction $`\mathcal D(\cos t)=0`$. The derivative there is
negative, as

```math
 \mathcal D'(\cos t)
 \le-\frac{0.8}{0.6}+0.024+0.21+
 \tfrac12(0.445+0.022+2\cdot3.03\cdot0.012)\lt0 .
```

Here the first term bounds $`h'(1+DP)`$, and $`2c\le0.21`$.
Concavity gives $`M'(z)\lt0`$ on $`(0,t)`$. Beyond $`t`$ the
derivative starts positive and can only change sign once, from
positive to negative, because the positive set of $`\mathcal D`$ is
an interval. Thus the only possible competing minimum is at $`\pi`$,
already excluded by $`M(\pi)>0=M(0)>M(t)`$. For negative angles
$`M\ge0`$ as before. This completes the supporting inequality and
the proof for odd $`N\ge5`$.

## 6. The triangular case

For completeness here is a product argument for the classical
[theorem of Baernstein on the hexagonal lattice](https://arxiv.org/pdf/2502.08819#page=3).
Rescale to shortest length one, allowing any inverse temperature
$`\beta>0`$. Put $`B=\sqrt3/2`$. On the triangle
$`0\le X\le1/2`$, $`0\le Y\le X/\sqrt3`$, the lattice sum is

```math
 U(X,Y)=g(X)h(Y)+g(1/2-X)h(B-Y),
 \qquad g=g_1,\quad h=g_{2B},\quad
 g_d(v)=\sum_{m\in\mathbb Z} e^{-\beta(v-md)^2}.
```

Indeed the lattice is the union of two rectangular translates.
These triangles cover the plane under lattice symmetries, by
subdividing the equilateral faces at their centers and side midpoints.

By Poisson summation and the triple product,
$`g_d(v)=A_d(\cos(2\pi v/d))`$, with $`A_d`$ a positive constant
times the product of $`1+2r_j z+r_j^2`$ in its argument $`z`$,
where $`r_j=\exp(-(2j-1)\pi^2/(\beta d^2))`$, $`j\ge1`$.
On $`[-1,1]`$ all factors are positive with positive derivative.
Product differentiation gives $`A_d',A_d''>0`$. In particular
$`g_d`$ decreases on $`(0,d/2)`$, and

```math
 D_d(v)=\frac{g_d'(v)}{g_d'(d/2-v)}
 =\frac{A_d'(\cos(2\pi v/d))}{A_d'(-\cos(2\pi v/d))}
```

has strictly negative derivative there and extends continuously to
the endpoints. At $`p=(1/2,B/3)`$, rotation by $`120`$ degrees
fixes the lattice as a set, so the gradient vanishes and the Hessian
is scalar. On $`X=1/2`$,

```math
 U_Y=h'(B-Y)\big(g(1/2)D_{2B}(Y)-g(0)\big).
```

The bracket vanishes at $`B/3`$ and has negative derivative. Thus
$`U_Y\lt0`$ for $`0\lt Y\lt B/3`$ on this side, and
$`U_{XX}(p)=U_{YY}(p)>0`$. Now

```math
 U_X=g'(1/2-X)\big(h(Y)D_1(X)-h(B-Y)\big).
```

The bracket is positive at $`p`$ by taking the limit from the left,
since $`U_{XX}(p)>0`$ and $`g''(0)\lt0`$. It stays positive when
$`X`$ or $`Y`$ decreases in the triangle. Hence $`U_X\lt0`$ for
$`0\lt X\lt1/2`$ there. Moving first horizontally to the right side
and then up to $`p`$ proves strict minimality at the face center.
These centers are exactly the deep holes.
