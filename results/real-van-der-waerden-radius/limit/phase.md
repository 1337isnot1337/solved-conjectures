# A Gaussian product with covariance of trace at most one

For real $`y`$ put $`H(y)=\prod_j(1+i y_j)e^{-i y_j}`$, with its entire extension to complex arguments. Let $`Y`$ be a mean-zero real Gaussian vector of covariance $`C`$ in any finite dimension. Write $`G(C)=\mathbb E H(Y)`$, real by symmetry.

**Theorem.** If $`\mathrm{tr}\,C\le1`$, then
```math
 G(C)\ \ge\ 1+\frac{\mathrm{tr}\,C}{200}.
```

This gives a [one-sided signed permanent bound](one-side.md). The proof below includes a [rational certificate](one_side.py). There is no assumption on the eigenvectors. In particular the coordinates of $`Y`$ can be strongly dependent.

## Modulus and argument

Write $`s=\|y\|_2^2`$, $`d(t)=t-\log(1+t)`$ for $`t\gt-1`$, and put
```math
 D=\sum_j d(y_j^2),\qquad
 w=\sum_j\frac{y_j^4}{1+y_j^2},\qquad
 \theta=\sum_j(\arctan y_j-y_j).
```
Then
```math
 H(y)=\exp((s-D)/2+i\theta),\qquad
 \frac w2\le D\le s,\qquad
 |\theta|\le\min\{\kappa s,\sqrt{sw}/3\},\quad \kappa=4/17.
 \tag{1}
```

Indeed $`d(t)\ge t^2/(2(1+t))`$ for nonnegative $`t`$ by integration. For $`x\ge0`$, differentiation gives $`x-\arctan x\le x^3/(3\sqrt{1+x^2})`$. Sum and use Cauchy–Schwarz. Also $`\kappa x^2-x+\arctan x\ge0`$. By the derivative it suffices to check zero and the larger root $`x_*=(17+\sqrt{33})/16`$ of $`8x^2-17x+8=0`$. Here $`1.42\lt x_*\lt1.422`$. Use $`\arctan x_*\ge\pi/4+b-b^3/3`$ with $`b=0.42/2.42`$ by the addition formula. Substitution gives the claim.

## Covariance norm at most 81/100

Set $`a=20/3`$ and $`c=\pi/(2a)\gt\kappa`$. Define
```math
 g(s)=
 \begin{cases}
 \sqrt{1+s}\cos(cs)&0\le s\le a,
 \\ -\frac{33}{50}(s-a)&s\ge a,
 \end{cases}
 \qquad
 f(s)=g(s)-e^{s/2}\frac{(s-a)_+}{s+2}.
```
The function $`f`$ is concave. The first piece of $`g`$ has nonpositive second derivative and $`c\sqrt{1+a}\lt33/50`$. The subtracted term is convex. For $`s\gt a`$ the rational factor $`q=(s-a)/(s+2)`$ satisfies $`q'+q''\ge0`$, and the derivative jumps upwards at $`a`$.

We claim $`\Re H(y)\ge f(s)`$. For $`s\le a`$ use (1) and $`\prod_j(1+y_j^2)\ge1+s`$. For larger $`s`$ we need only consider $`p=|\theta|\ge\pi/2`$. By (1), $`D/2\ge9p^2/(4s)`$. It suffices to check
```math
 \min(1,p-\pi/2)\, e^{-9p^2/(4s)}
 \le\frac{s-a}{s+2}.
 \tag{2}
```
For $`p\gt\pi/2`$, take logs and put $`t=1/s`$. The right log minus the left log is concave on $`[0,\kappa/p]`$ by $`a\ge2`$. At zero the inequality is immediate. At the other endpoint the right side is at least $`(p-\pi/2)/(p+2\kappa)`$. Now
```math
 (p+2\kappa)e^{-9\kappa p/4}
 \le\frac4{9\kappa}\exp(-1+9\kappa^2/2)\lt1.
```
This proves (2).

Let $`\lambda_j`$ be the eigenvalues of $`C`$ and $`Z_j`$ independent standard real Gaussians. The lower bound
```math
 \mathbb E f\left(\sum_j\lambda_j Z_j^2\right)
```
is concave in the eigenvalues on the polytope $`0\le\lambda_j\le81/100`$, $`\sum_j\lambda_j\le1`$. The expectation is finite since every eigenvalue is strictly below one. At a vertex there is at most one coordinate strictly between its two bounds and if present it must exhaust the trace. Thus it suffices to compare with $`1+\sum_j\lambda_j/200`$ for zero and the lists $`(81/100,0)`$, $`(81/100,19/100)`$, ignoring zeros. The zero case is equality. The [planar calculation](#two-planar-integrals) bounds the other two expectations below by $`201/200`$.

## One Gaussian direction

For every real unit vector $`u`$ and $`0\le r\lt1`$ we have
```math
 G(ruu^T)\ge (1+r)e^{-r/2}.
 \tag{3}
```

First consider a vector of coordinate sum zero. Pad it with zeros to arbitrarily high dimension. At each dimension the expectation is the restriction of the real symmetric multiaffine polynomial $`\mathbb E\prod_j(1+i\sqrt r\,Z u_j)`$ for a standard real $`Z`$. A minimum on the centered unit sphere occurs with at most two coordinate values. Indeed choose a minimizer maximizing the sum of cubes. On a triple with all values distinct and fixed sum and squared sum, the elementary symmetric functions of degrees one and two are fixed and the product can move in either direction by perturbing the constant term of a cubic with distinct real roots. The objective is affine in that product, hence constant on the triple at an interior minimum. Increase the product to increase the sum of cubes, a contradiction. This is the [two-value argument](https://github.com/1337isnot1337/solved-conjectures/blob/d574b61d678ee87399ef10fd6bfb94bb1adb0aa1/research/minc/real-radius/rank_one_envelope.md) also used in [Lavi, Section 4.1](https://hexagonmath.org/pdf/2612.00614v1).

Take a subsequence of minimizing vectors along which the smaller multiplicity either tends to infinity or equals a fixed $`m`$. For real $`t`$ all products $`H(tu)`$ have modulus at most $`e^{t^2/2}`$, integrable for $`t=\sqrt r\,Z`$. In the first case both coordinate values tend to zero and the product tends to $`e^{t^2/2}`$ by the quadratic term in its logarithm. Its expectation $`(1-r)^{-1/2}`$ is at least the proposed bound, as is seen by logarithmic differentiation. In the second case change the overall sign if needed. The smaller group tends to $`m`$ equal coordinates $`1/\sqrt m`$ and the squared norm of the rest tends to zero. Thus it remains to treat this equal-coordinate vector. For arbitrary $`u`$ without the centering condition append $`N`$ copies of $`-\sum u_j/N`$ and renormalize. The appended squared norm tends to zero. Dominated convergence again yields the same bound.

For the equal-coordinate vector, completing the Gaussian exponential or differentiating its characteristic function gives
```math
 \begin{aligned}
 G_m
 &=e^{-mr/2}\mathbb E(1+r+i\sqrt{r/m}\,Z)^m
 \\ &=e^{-mr/2}(1+r)^m
   \prod_{j=1}^m\left(1-\sqrt{\frac{r}{m(1+r)^2}}\,b_j\right),
 \end{aligned}
```
where $`b_j`$ are the zeros of the monic Hermite polynomial $`P(x)=\mathbb E(x+iZ)^m`$. The case $`r=0`$ is immediate. The exponential generating function $`e^{xt-t^2/2}`$ gives the three-term recurrence $`P_{m+1}=xP_m-mP_{m-1}`$ and $`P''-xP'+mP=0`$. In particular the roots are the eigenvalues of the symmetric tridiagonal matrix with zero diagonal and successive off-diagonal entries $`\sqrt j`$, $`1\le j\lt m`$. They have absolute value at most $`2\sqrt m`$ by the row sums, and are symmetric about zero.

Put $`S_j=\sum b_i^j`$ including $`S_0=m`$. Expanding $`P'/P`$ at infinity in the differential equation gives
```math
 S_{j+2}=\sum_{\ell=0}^j S_\ell S_{j-\ell}-(j+1)S_j.
```
For the Catalan numbers $`A_0=1`$, $`A_{j+1}=\sum_{\ell=0}^j A_\ell A_{j-\ell}`$, this gives
```math
 S_{2j}\le (m-1)m^j A_j\quad(j\ge1).
```
Indeed $`S_2=m(m-1)`$. In each nonzero product for the induction step at least one even exponent is positive, so use the factor $`m-1`$ there and allow $`m`$ in the other factor. Dropping the subtracted term is safe.

For $`v=r/(1+r)^2`$ we have $`\sum A_j v^j=1+r`$ by the generating function equation with the branch at zero. Hence $`\sum_{j\ge1} A_j v^j/j=2\log(1+r)-r`$ by differentiation in $`r`$. Taking logarithms of the positive product above and using the moment bounds gives
```math
 \log G_m\ge m\log(1+r)-mr/2
   -\frac{m-1}{2}\big(2\log(1+r)-r\big)
 =\log(1+r)-r/2 .
```
This proves (3).

## Estimates in orthogonal directions

Here $`y,v`$ are real, $`v`$ is a unit vector perpendicular to $`y`$, and $`s,w,D`$ are as in (1). Write $`D_v`$ for directional differentiation and $`q_j=1/(1+i y_j)`$. Direct differentiation gives
```math
 D_v^2H(y)=H(y)\left(\ell^2+\sum_j v_j^2 q_j^2\right),
 \qquad \ell=\sum_j v_j y_j q_j.
```
We will bound the possible loss $`-e^{-s/2}\Re D_v^2 H(y)`$.

For $`s\le1`$, $`|\ell|\le\sqrt s/2`$ by subtracting $`1/2`$ from each $`q_j`$, since $`|q_j-1/2|=1/2`$. Also $`\sum v_j^2y_j^2\le s/2`$. For $`s\gt0`$ this follows from $`v_j^2+y_j^2/s\le1`$ by orthonormality and the arithmetic–geometric mean inequality. The function $`(1-x)/(1+x)^2`$ is convex decreasing on $`[0,1]`$. Apply Jensen to the real parts of $`q_j^2`$. Rotation by $`\theta`$ costs at most $`\kappa s`$ on the sum of these squares with weights $`v_j^2`$. Thus with
```math
 J(s)=\frac{1-s/2}{(1+s/2)^2}-\frac{33}{68}s,
```
the loss is at most $`-J(s)(1-s/2)`$ for $`J(s)\ge0`$ and at most $`-J(s)`$ otherwise. We used $`1-s/2\le e^{-D/2}\le1`$.

For $`s\gt1`$, project the complex vector with entries $`y_j q_j`$ off the real direction $`y`$. Its squared norm before projection is $`s-w`$ and the real part of its inner product with $`y`$ is $`s-w`$. Consequently $`|\ell|^2\le w(1-w/s)`$. For $`0\le\theta\le\pi`$ the minimum of
```math
 \Re(e^{i\theta}(1+i x)^{-2})=\cos^2 t\cos(\theta-2t),
 \qquad t=\arctan x,
```
is $`-\cos^3((\pi-\theta)/3)`$ by differentiation, including the limiting endpoints. The absolute value of this minimum starts at $`1/8`$ with derivative bounded above by $`2/(3\sqrt3)`$ throughout. Conjugation handles negative angles. By (1) and the arithmetic–geometric mean inequality, an upper bound for the negative real part, also valid outside this angle interval, is
```math
 \min\left(1,\frac18+\frac{s}{30}+\frac w8\right),
 \qquad
 \frac{2\sqrt{sw}}{9\sqrt3}\le \frac{s}{30}+\frac w8.
```
For angles larger than $`\pi`$ in absolute value the linear bound in the angle already exceeds one.

Using $`e^{D/2}\ge1+w/4+w^2/32`$, an upper bound on the loss is the smaller of two upper bounds on
```math
 \frac{a_0+b_0w-w^2/s}{1+w/4+w^2/32},\qquad
 (a_0,b_0)\in\{(1,1),(1/8+s/30,9/8)\}.
```
An upper bound $`p`$ is certified for either pair by
```math
 p\ge a_0,\qquad 4(p-a_0)(1/s+p/32)\ge (b_0-p/4)^2.
 \tag{4}
```
This follows by completing the square. The certificate uses the smallest such hundredth between zero and two for either pair. The first pair always allows two. For each pair the test gets weaker as $`p`$ increases in this range and harder as $`s`$ increases. Denote the resulting upper function, with the bound above for $`s\le1`$, by $`U(s)`$. It is nondecreasing, including across 1. Indeed $`U(1)=33/68-2/9\lt0.27`$, whereas (4) fails at $`p=0.27`$ for both pairs just above 1.

### Higher derivatives

For $`k\ge2`$, the coefficient satisfies
```math
 \big|[z^{2k}] H(y+zv)\big|\le
 \frac{11}{20}\left(\frac{e}{2k}\right)^k e^{s/2}.
 \tag{5}
```
We give the angular estimate behind the factor $`11/20`$. On the circle $`|z|=\sqrt{2k}`$, write $`t_j=|1+i y_j+i z v_j|^2-1`$. The modulus of the product divided by $`e^{s/2+k}`$ is exactly $`\prod_j e^{-d(t_j)/2}`$ by orthogonality, with zero factors interpreted by continuity. Drop the factors with $`v_j=0`$, then use Hölder in the uniform angle with powers $`1/v_j^2`$. It suffices to bound each mean of $`\exp(-d(t_j)/(2v_j^2))`$ by $`11/20`$.

After a rotation put $`b=|1+i y_j|\ge1`$, $`h=\sqrt{2k}|v_j|\gt0`$, $`u=(b^2+h^2-1)/(2bh)\ge0`$. The angle $`\phi`$ gives
```math
 t_j=2bh(u+\cos\phi),\qquad h/b\le2u.
```
For $`t\gt-1`$, Jensen's inequality with density $`2x`$ on $`[0,1]`$ gives
```math
 \frac{d(t)}{t^2}=\int_0^1\frac{x}{1+tx}\,dx
 \ge\frac1{2(1+2t/3)}
```
including the limit at zero. Thus, with $`z_0=u+\cos\phi`$,
```math
 \frac{d(t_j)}{2v_j^2}
 =\frac{k\,d(t_j)}{h^2}
 \ge\frac{4 z_0^2}{1+(8/3)u(z_0)_+}.
 \tag{6}
```
The [circle calculation](#one-circle-integral) bounds the mean of the exponential of the negative right side by $`11/20`$ uniformly in $`u`$. The coefficient estimate now follows by Cauchy's formula.

## Covariance norm at least 81/100

Let $`r`$ be the largest eigenvalue with unit eigenvector $`u`$. By continuity we may suppose $`r\lt1`$. Set $`\delta=1-r\le19/100`$ and write
```math
 Y=\sqrt r\,Z u+W,\qquad y=\sqrt r\,Z u,\qquad
 \mathbb E WW^T=\sum_j d_j v_jv_j^T,\quad \sum_j d_j\le\delta.
```
Here $`Z`$ is standard real Gaussian and independent of the Gaussian $`W`$. The $`d_j`$ are nonnegative and $`v_j`$ are unit vectors orthogonal to $`u`$.

Condition on $`Z`$ and expand in $`W`$. Odd degrees average to zero. For degree $`2k`$ the real contribution is
```math
 \frac{1}{2^k k!}\sum_{j_1,\ldots,j_k}d_{j_1}\cdots d_{j_k}
 \Re D_{v_{j_1}}^2\cdots D_{v_{j_k}}^2 H(y),
 \tag{7}
```
by Gaussian pairing. Termwise expectation holds, for example by expanding in a complex scalar multiplying $`W`$. On any fixed disk the polynomial times the exponential is bounded by a polynomial in the Gaussian norms times an exponential of a constant times those norms, which is integrable for each finite dimension.

For $`k\ge2`$ use Banach's diagonal norm theorem on the real symmetric multilinear derivative of $`\Re H`$ restricted to $`u^\perp`$ (as in [Lavi, Lemma 3.1](https://hexagonmath.org/pdf/2612.00614v1#page=4)). Its absolute value on any unit arguments is bounded by the maximum on equal unit arguments. Thus (5) bounds (7) in absolute value by
```math
 \frac{11}{20} e^{s/2}\delta^k (2k-1)!!\left(\frac{e}{2k}\right)^k
 \le \frac{11\sqrt2}{20} e^{s/2}\delta^k .
```
The double-factorial expression increases to $`\sqrt2`$ by Stirling and the inequality $`\int_k^{k+1}\log x\,dx\le\log(k+1/2)`$ for the ratio of successive terms.

At $`k=1`$ the lower bound is $`-e^{s/2}U(s)\sum_jd_j/2`$. Take expectation in $`Z`$ **before** enlarging the sum of the $`d_j`$. Multiplication of its density by $`e^{s/2}`$ gives total mass $`1/\sqrt\delta`$ and changes the variance of $`Z`$ to $`1/\delta`$. Combining (3), (7) and the geometric series gives, with $`T`$ standard real Gaussian,
```math
 G(C)\ge (1+r)e^{-r/2}-
 \sqrt{\delta}\left[
 \frac12\left(\mathbb E U\left(\frac{1-\delta}{\delta}T^2\right)\right)_+
 +\frac{11\sqrt2}{20}\frac{\delta}{1-\delta}
 \right].
 \tag{8}
```
The first term is at least $`1.81e^{-0.405}\gt1.205`$. For $`0\lt\delta\le0.03`$, $`U\le2`$ bounds the loss by less than $`0.18`$. The [last integral calculation](#transverse-loss) bounds the loss on $`[0.03,0.19]`$ by $`1/5`$. This proves the theorem. Continuity up to eigenvalue one follows also from the finite polynomial times the characteristic function in the definition of $`G`$.

## Rational certificate

Run `python3 one_side.py` with assertions enabled in this directory. The [checker](one_side.py) uses integer and rational arithmetic. The following bounds explain all numerical steps. The ranges are inclusive, so the checks concern the continuous domains as well as their endpoints.

For $`x\ge0`$, `decay` uses
```math
 \max(0,1-x/n)^n\le e^{-x}\le(1+x/n)^{-n},\qquad n=2^{16}.
```
It rounds outwards in units of $`10^{-13}`$ at initialization and each squaring. Square roots are rounded down by integer square root in the same units. For $`0\le t\le1`$, `cosine` uses the even Taylor polynomial through degree 20 at $`3.14159265t`$. It subtracts an upper bound on the next term and $`10^{-8}`$ for the lower bound. The argument lies in $`[0,\pi]`$, the cosine is decreasing and 1-Lipschitz, and the alternating tail decreases in magnitude. The familiar enclosure $`3.14159265\lt\pi\lt3.14159266`$ follows, for example, by taking the first eight terms with the next-term error in each arctangent of Machin's formula.

### Two planar integrals

For the eigenvalues $`a_1,a_2`$ the Gaussian squared norm, conditionally on the polar angle, is exponential with mean
```math
 m=a_1+a_2+(a_1-a_2)\cos\phi,
```
where $`\phi`$ is uniform (twice the original angle). Let $`I(m)`$ be the expectation of $`f`$ at this exponential variable, with $`I(0)=1`$. It is concave in $`m\in[0,2)`$ by scaling. The circular average of $`I(m)`$ is bounded below by the average at the vertices of the regular circumscribed 32-gon with one side tangent at $`(1,0)`$. Indeed the dependence of $`m`$ on the first coordinate is affine. Represent each point of the circle by barycentric weights in the polygon, using its decomposition into triangles with the origin and giving the origin equal weights on all vertices. Rotational symmetry makes the average weights uniform. Apply Jensen's inequality. The first coordinates used are
```math
 \cos((2j+1)\pi/32)/\cos(\pi/32).
```
They belong to $`[-1,1]`$. The program uses symmetry across the horizontal axis, encloses each coordinate in a rational interval, and takes the smaller of the two endpoint lower bounds by concavity.

For a given $`m\gt0`$, minorize $`g`$ by chords on 40 equal intervals from 0 to $`a`$, with each ordinate rounded down. Use its exact linear continuation. For the term subtracted from $`g`$, majorize $`(s-a)/(s+2)`$ on $`s\ge a`$ by the minimum of 21 tangent lines, at
$`s+2=(a+2)(6/5)^j`$, $`0\le j\le20`$, and the constant 1. Use zero to the left of $`a`$. Consecutive tangents with parameters $`u,v`$ meet at $`s+2=2uv/(u+v)`$. The last line reaches one at $`s+2=2u`$ for its parameter $`u`$.

Write the piecewise linear functions as their value at zero plus a sum of slope changes times $`(s-x)_+`$ at the corresponding knots $`x`$, including the initial slope at zero. The expectation of this hinge is $`m e^{-x/m}`$. With the additional multiplier $`e^{s/2}`$ it is $`t e^{-x/t}/(1-m/2)`$ for $`t=m/(1-m/2)`$. The checker selects the sign of the exponential bound separately for every coefficient. The two lower bounds obtained are $`1017813/1000000`$ and $`3256/3125`$.

### One circle integral

Use $`0\le\phi\le\pi`$ by symmetry. Partition this interval and $`0\le u\le1`$ each into 32 equal intervals. In each rectangle enclose $`z_0=u+\cos\phi`$. In (6) take its value closest to zero using the upper endpoint of $`u`$ in the denominator. This lowers the bound by monotonicity on either side of zero. For $`u\ge1`$ and fixed cosine the minimum of the right side of (6) is at one or at infinity, with limiting value $`3/2`$. Indeed the derivative has the sign of $`2-(8/3)z_0\cos\phi`$ for $`z_0\gt0`$, precluding an interior minimum. The largest upper bound on the angular mean across the 33 ranges is less than $`0.510`$.

### Transverse loss

Divide $`[0.03,0.19]`$ into 32 intervals of width $`1/200`$. In (8) use the left endpoint in the argument of $`U`$ by monotonicity and the right endpoint elsewhere in the loss. Integrate against $`|T|`$ on $`[0,4]`$ in steps of $`1/100`$. Take the right endpoint for $`U`$ and the upper density at the left endpoint when the bound is positive, the lower density at the right endpoint otherwise. The factor $`\sqrt{2/\pi}`$ lies between $`0.797`$ and $`0.798`$. Beyond 4, bound $`U`$ by 2 and the half-normal tail by the density at 4 divided by 4, by inserting $`t/4`$ in the integral. The maximum loss bound after outward rounding is $`947867/5000000`$. The same calculation checks the scalar lower bound in (8).

These computations ran on homelab. The proof and its [matrix application](one-side.md) have no independent review or Lean verification.
