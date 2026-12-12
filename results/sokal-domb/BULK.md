# Interior coefficients of arbitrary little Domb and Domb minors

**Partial theorem for [Sokal's P1.4 and P1.5](https://bishaldeb.com/positivity/themes/SMSCHTP/hankel.html).** December 12, 2026. [Issue #167](https://github.com/1337isnot1337/solved-conjectures/issues/167).

## Theorem

Use $H=L$ or $D$, where

```math
 L_n(x)=\sum_{k=0}^n\binom nk^2\binom{2k}k x^k,\qquad
 D_n(x)=\sum_{k=0}^n\binom nk^2\binom{2k}k\binom{2n-2k}{n-k}x^k .
```

Let $I,J$ be strictly increasing lists of $m$ nonnegative integers each, and let $`N=\sum I+\sum J`$. Fix $`\epsilon\gt0`$. For all sufficiently large $N$, uniformly in $m,I,J$,

```math
 [y^k]\det[H_{i+j}(1+y)]_{i\in I,j\in J}\gt0
```

whenever $`\epsilon\le k/N\le1-\epsilon`$ for $H=L$. For $H=D$ the same assertion holds with the additional restriction $`|k/N-1/2|\ge\epsilon`$.

This allows gaps of any size in the two index sets. The conjectures ask for every coefficient at every size. Two subsequent arguments cover [the lower end](LOW.md) and [the Domb midpoint](MIDDLE.md). The combined theorem for both families leaves the upper end and possible finite exceptions open.

## The integral

Write $b=1/2$ for $L$ and $b=1$ for $D$. Put $`h_n(y)=4^{-n}H_n(1+y)`$ and $`A(y)=\det[h_{i+j}(y)]`$, so the determinant of the theorem is $`4^N A(y)`$. For real $`r\gt0`$ write

```math
 s=\sqrt{1+r},\qquad C(r)=(s+b)^2,\qquad
 X_r=\frac{|s e^{i\gamma}\cos\beta+B|^2}{C(r)},\qquad
 B=\begin{cases}1/2& (L),\\ \cos\delta &(D).\end{cases}
```

The angles are independent and uniform on their circles, with $\delta$ omitted for $L$. Then $`h_n(r)=C(r)^n\mathbb E X_r^n`$. Indeed the average of two independent unit phases has the law $`e^{i\gamma}\cos\beta`$, since the sum and difference of independent uniform angles are jointly uniform modulo $`2\pi`$. Rotate to remove the phase of the last step or pair. Expanding the power, the angle kills unequal holomorphic and antiholomorphic counts and $`\mathbb E\cos^{2k}\beta=4^{-k}\binom{2k}k`$. This also proves the constant term formula in [the complex estimate](CUTS.md) by polynomial identity.

Use $m$ independent copies of the angles, denoted by $x_i$ with joint probability $dx$, and put $`u_i=X_r(x_i)`$. The product of the two alternants is the squared Vandermonde times two Schur polynomials. Expanding those into monomials gives

```math
 \begin{aligned}
 P_\nu(u)&=\prod_{i\lt j}(u_j-u_i)^2\prod_i u_i^{\nu_i},\qquad
 M_\nu=\max_{[0,1]^m}P_\nu,
 \\ A(r)&=\frac{C(r)^N}{m!}\sum_\nu d_\nu\int P_\nu(u)\,dx,
 \qquad d_\nu\ge0,\quad m(m-1)+\sum_i\nu_i=N.
 \end{aligned} \tag{1}
```

The second equality follows by expanding the determinants and permuting the independent samples. The distribution of $X_r$ has support the whole unit interval, since it attains zero and one and the torus is connected. Level sets have measure zero, for example by successively using the finiteness of the zero set of a nonzero one-variable trigonometric polynomial. In particular $A(r)\gt0$.

Uniformly on compact positive $r$ intervals,

```math
 M_\nu e^{-O(m\log(N+2))}\le\int P_\nu\,dx\le M_\nu. \tag{2}
```

Indeed $P_\nu$ in the angle variables is a nonnegative trigonometric polynomial of degree at most $2N$ in each of at most $3m$ variables. Every Fourier coefficient is bounded in modulus by the constant term, and its maximum equals $M_\nu$.

## A transport of small energy

Choose $r$ uniquely by

```math
 \frac kN=\frac{d}{d\log r}\log C(r)=\frac{r}{s(s+b)}.
```

This last function increases from zero to one with positive derivative, since the derivative with respect to $s$ has numerator $`bs^2+2s+b`$. The second derivative $`V(r)=(r\partial_r)^2\log C(r)`$ is strictly positive. The theorem confines $r$ to a compact subset of $`(0,\infty)`$, excluding $r=3$ for Domb.

For $z$ near zero write $`r_z=r e^z`$. We construct real diffeomorphisms $G_z$ of the angle torus, for small real $z$, and increasing maps $`T_z:[0,1]\to[0,1]`$, starting at the identity and satisfying

```math
 X_{r_z}(G_z(x))=T_z(X_r(x)). \tag{3}
```

The maps and their first spatial derivatives have bounded holomorphic extensions in $z$ on a common disk, locally uniformly in the base point $r$. Write $`f=\partial_z T_z|_{z=0}`$, $`d_f(u,v)=(f(u)-f(v))/(u-v)`$. For any prescribed $`\tau\gt0`$ the construction gives

```math
 \iint d_f(u,v)^2\,d\alpha(u)d\alpha(v)\lt\tau,\qquad
 d\alpha(u)=\frac{du}{\pi\sqrt{u(1-u)}}. \tag{4}
```

### Critical values

The nonzero critical values of $X_r$ are
$`b^2/C(r),\ (s-b)^2/C(r),\ 1`$ and, in the Domb case, also $`s^2/C(r)`$. Indeed for the original phases, at a nonzero critical point all steps are parallel or antiparallel to their sum. After removing the common rotation the pair coordinates used here are finite local covers of these angle coordinates. All these critical points are nondegenerate. With signed step lengths $a_j$ and $`S=\sum a_j\ne0`$, the quadratic part before normalization is

```math
 \left(\sum a_j t_j\right)^2-S\sum a_j t_j^2.
```

Its kernel is precisely the common rotation, by the equations $`a_j(\sum a_i t_i-S t_j)=0`$. The listed positive values are distinct for $s\gt1$ except for the Domb collision at $s=2$, corresponding to $k/N=1/2$.

### Prescribing the values

Near zero take $`T_z(u)=u C(r)/C(r_z)`$. Near one take $`T_z(u)=u`$. Near an interior critical value $p=p(r)$ take $`T_z(u)=u+p(r_z)-p(r)`$. Extend these prescriptions by multiplying each displacement from the identity by a smooth cutoff, one on a neighborhood of its designated value and supported in disjoint small intervals. This gives increasing maps for small real $z$ and the stated boundedness for small complex $z$. We use real analytic continuation of $C$ and the critical values from the base point.

At zero the displacement derivative is a constant times $`u\chi(u/h)`$ for a fixed smooth cutoff $\chi$ equal to one near zero and supported in $(-1,1)$. The divided differences are bounded independently of $h$ and tend to zero off a null set as $`h\downarrow0`$. For an interior value use

```math
 \chi_{p,n}(u)=\frac1n\sum_{j=1}^n\chi((u-p)/h_j),\qquad h_j=h\,2^{-j}.
```

The divided-difference energy of this cutoff is $O(1/n)$. Indeed for two radii $`a\le b'`$ the product of the absolute divided differences vanishes unless at least one variable is within $a$ of $p$. With $`t=|u-v|`$ it is bounded by a constant times $`\min(a^{-1},t^{-1})\min((b')^{-1},t^{-1})`$. In a fixed interior neighborhood where the arcsine density is bounded the integral is $`O((a/b')(1+\log(b'/a)))`$ by splitting at $a,b'$. If one variable is near an endpoint the integral is $O(a)$ by separation. Summation over the scales gives the claim. This proves (4) since the number of values is bounded. The choices can be made uniformly for $r$ in a sufficiently small closed neighborhood of any allowed base point.

### Lifting to the angles

On a neighborhood of the full zero level, preserve the unnormalized sum by replacing $\beta$ by the nearby angle with cosine $`s\cos\beta/\sqrt{1+r_z}`$ and leaving the other angles fixed. This is analytic since near that level $`|\cos\beta|\le (b+o(1))/s\lt1`$. On a sufficiently small such neighborhood this realizes (3).

At each positive critical point, whose phase coordinates are fixed as $r$ varies, local analytic changes of variables preserve the difference from the critical value. To see this directly, in local coordinates $t$ centered at the point write the difference as $`t^\top B_z(t)t`$ with $B_z$ symmetric analytic by Taylor's formula. Here and for complex continuation take the real trigonometric polynomial expression of $X$ before extending its arguments. The matrix $B_0(0)$ is invertible. Set $`R_z(t)=(B_0(0)^{-1}B_z(t))^{1/2}`$ by the power series near the identity. This matrix is self-adjoint for the bilinear form $B_0(0)$, so $`R_z(t)^\top B_0(0)R_z(t)=B_z(t)`$. The coordinates $`t\mapsto R_z(t)t`$ are locally invertible and give the claimed changes by keeping those coordinates fixed. This realizes (3) in smaller neighborhoods of all positive critical points.

Finally multiply the small local angle displacements by smooth cutoffs in the **original** angles equal to one on smaller neighborhoods of the critical set. Extend by zero elsewhere. The provisional map solves (3) near that set. On the compact regular remainder correct it by adding a scalar multiple of $`\nabla X_r(x)`$ at the original point. The derivative of (3) with respect to this scalar at $z=0$ is $`|\nabla X_r(x)|^2`$, bounded below there. The implicit function theorem gives a unique small correction holomorphic in $z$ and smooth in $x$, zero on the overlap where (3) already holds. Compactness gives a common disk with bounded first spatial derivatives, also for nearby $r$. These perturbations of the identity are diffeomorphisms for real small $z$, for instance by inversion by contraction on the periodic lift. This completes the construction.

## Curvature

Use probability on $(\nu,x)$ proportional to $`d_\nu P_\nu(u)\,dx`$ in (1). Change variables by (3) for real $z$. Then, with $J_z(x)$ the angle Jacobian determinant of $G_z$,

```math
 \begin{aligned}
 e^{-kz}\frac{A(r e^z)}{A(r)}&=\mathbb E e^{F(z)},
 \\ F(z)&=-kz+N\log\frac{C(r e^z)}{C(r)}
 +\log\frac{P_\nu(T_z(u))}{P_\nu(u)}
 +\sum_i\log J_z(x_i).
 \end{aligned} \tag{5}
```

Take the logarithms term by term from zero, ignoring null sets of repeated or zero coordinates. Each difference ratio and each single-coordinate ratio differs from one by $`O(|z|)`$ uniformly because of the spatial derivative bound and the fixed endpoint zero. Thus (5) extends holomorphically to a fixed disk and $F$ and its first three derivatives are $O(N)$ on a smaller disk. All estimates can be made uniformly by a finite cover of the permitted base points.

Consider any sequence with $`P_\nu(u)\ge M_\nu e^{-o(N)}`$. For smooth $g$ vanishing at the endpoints put

```math
 S_g=2\sum_{i\lt j}d_g(u_i,u_j)+\sum_i\nu_i g(u_i)/u_i,\qquad
 Q_f=2\sum_{i\lt j}d_f(u_i,u_j)^2+\sum_i\nu_i(f(u_i)/u_i)^2 .
```

We use [the real maximizer lemma and identity (7) from the Boros–Moll comparison](https://github.com/1337isnot1337/solved-conjectures/blob/325a0b03ef52e45cad9acc9aed2b7643b4817600/research/sokal-boros-moll/weighted-comparison.md). First $`S_g=o(N)`$ for any uniformly Lipschitz such family, by varying $u$ by a small real multiple of $g$ of either sign. The linear term of the log change is that multiple times $S_g$ and the error is bounded by a constant times $N$ times its square. Also, with $`g(t)=f(t)^2/t`$ extended at zero,

```math
 Q_f-S_g=2\sum_{i\lt j}u_i u_j
  \left(\frac{f(u_i)/u_i-f(u_j)/u_j}{u_i-u_j}\right)^2 .
```

Every subsequential weak limit of $`N^{-1/2}\sum_i\delta_{u_i}`$ is dominated by the arcsine law by that lemma. The kernel above is bounded, continuous and nonnegative. We may pass to a subsequence on which the cutoffs and $f$ converge smoothly, using a single member of the finite cover. Thus $`\limsup Q_f/N\le\tau`$. Indeed the integral of the kernel against two arcsine laws equals the integral of $`d_f^2`$ in (4), since their difference is $d_g$ whose arcsine double integral is zero. One way to see the last fact is to sample a point uniformly between two independent arcsine points. Its expectation of $`(z-u)^{-2}`$ for $z\gt1$ is the square of the arcsine Cauchy transform, $`1/(z(z-1))`$, by the cosine substitution. Expanding at infinity gives the moments of the uniform law on $[0,1]$. Averaging $g'$ therefore gives zero.

Now take $`\tau\lt\frac12\min V(r)`$ over the allowed compact range. At zero the first two terms of $F$ have cancelling first derivatives. The Jacobians contribute $`O(m)=o(N)`$ to either derivative. The polynomial ratio contributes $S_f$ and $`S_{\partial_z^2 T_z|_{z=0}}-Q_f`$, respectively. Hence

```math
 F'(0)=o(N),\qquad F''(0)\ge N(V(r)-\tau-o(1)). \tag{6}
```

## Extracting the coefficient

Here the individual slopes need only be $o(N)$. To allow slopes larger than $`\sqrt N`$, use the [individual contour shift from the Boros–Moll proof](https://github.com/1337isnot1337/solved-conjectures/blob/325a0b03ef52e45cad9acc9aed2b7643b4817600/research/sokal-boros-moll/lower-half.md#moving-the-individual-contours), as follows.

Fix small constants $`c,a,\gamma\gt0`$ so on the good configurations $`P_\nu(u)\ge M_\nu e^{-\gamma N}`$ we have $`F''(t)\ge cN`$ throughout the real interval $[-2a,2a]$ and $`|F'(0)|\le caN/2`$. Such choices follow for all sufficiently large $N$ from (6) and the uniform third derivative bound, by contradiction along a sequence with $`\gamma\downarrow0`$. Each good configuration has a unique stationary point $`t_*\in[-a,a]`$. Between zero and this point $`F(t)\le0`$. For sequences with $`P_\nu(u)\ge M_\nu e^{-o(N)}`$ we have $`t_*=o(1)`$ and $`F(t_*)=-o(N)`$.

Take a sufficiently small fixed $`\eta\gt0`$. For good configurations, $`|t|\le a`$, $`|\theta|\le\eta`$,

```math
 \Re F(t+i\theta)\le F(t)-cN\theta^2/4
```

by Taylor's theorem. On all configurations $`\Re F(i\theta)\le C_1N\theta^2`$ by reality of the first derivative. Require $`C_1\eta^2\lt\gamma/2`$. By (2) the bad configurations then make an exponentially small contribution to the integral of (5) over this arc.

For each good configuration shift the segment from $`-i\eta`$ to $`i\eta`$ to real part $`t_*`$. The horizontal connecting segments cost $`O(e^{-cN\eta^2/4})`$. The integral of $`e^{F(z)}\,dz/i`$ on the new vertical segment equals

```math
 e^{F(t_*)}\sqrt{\frac{2\pi}{F''(t_*)}}\,(1+o(1))
```

uniformly. Indeed scaling the imaginary part by $`\sqrt{F''(t_*)}`$ gives Gaussian convergence on bounded intervals by the third derivative estimate and an integrable Gaussian majorant everywhere. The integral is real by conjugation and is positive for large $N$. Its average over good configurations, with their original probability weights, is at least $`e^{-o(N)}`$. In fact the configurations with $`P_\nu(u)\ge M_\nu e^{-N^{3/4}}`$ have probability tending to one by (2), and on them $`F(t_*)=-o(N)`$ uniformly.

The rest of the circle contributes only $`e^{-\Omega(N)}`$ by [the complex moment estimate (1)](CUTS.md) and (1)–(2) here. Cauchy's formula gives $`r^k[y^k]A(y)/A(r)\gt0`$, proving the theorem.

## Dependencies and scope

The [earlier research on P1.6](https://github.com/1337isnot1337/solved-conjectures/tree/325a0b03ef52e45cad9acc9aed2b7643b4817600/research/sokal-boros-moll) supplied the real weighted comparison, the single-slit estimate and the individual saddle method. The present argument lifts the missing measure by modulus, combines several slits, follows the critical values by changes of angle variables and gives the cutoffs of arbitrarily small energy. The fixed-parameter moment representation is in the [November checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/345e8901b3094f0de444f0b987387945eb4d7a01/research/2026-11-21-special-functions-domb/CHECKPOINT.md). The new conclusion concerns individual coefficients.

This AI-assisted written proof for Cinna Davis's collection has author checks only. No independent review or Lean verification is claimed.

The [bounded source screen](https://github.com/1337isnot1337/solved-conjectures/issues/167#issuecomment-7651551267) distinguishes the two statements from the Apéry and Boros–Moll questions. [Sokal's 2023 slides](https://rtca2023.github.io/pages_Paris/DocM6/Sokal.pdf#page=166) name the problem family. [Deb's catalogue](https://bishaldeb.com/positivity/themes/SMSCHTP/hankel.html) gives the exact shifts and normalizations. [J. W. Davis's exclusions](https://doi.org/10.5281/zenodo.24431203) concern continued fractions and finite checks. [Cumulant lifting](https://arxiv.org/abs/2611.01172) requires additional hypotheses, and [Narayana interpolation](https://arxiv.org/abs/2610.19548) treats different sequences. The December 12 search included the repository history, public solution registries and the venues in the linked screen. It found no earlier resolution. Some citation queries were rate limited and several author links unavailable.
