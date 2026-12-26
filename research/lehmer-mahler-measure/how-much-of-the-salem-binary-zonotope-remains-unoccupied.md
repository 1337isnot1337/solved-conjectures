# How much of the Salem binary zonotope remains unoccupied

Fix a Salem number $`1\lt\beta\lt\sqrt2`$ of degree $`d`$. Put $`H=\ln\beta`$, $`u=d-2`$ and $`s=u/2`$. Embed $`O=\mathbb Z[\beta]`$ in $`\mathbb R^2\times\mathbb C^s`$ using the two real embeddings and one from each conjugate pair on the unit circle. Write $`S_n`$ for the binary sums of consecutive powers with exponents from $`-\lfloor n/2\rfloor`$ through $`\lceil n/2\rceil-1`$. Their convex hull $`B_n`$ is a zonotope, the sum of the line segments from zero to the individual generators. A smaller box inside it eventually contains only represented order points. For the entire convex hull there is an absolute constant $`c>0`$ such that

```math
 \limsup_{n\to\infty}\frac{|S_n|}{|O\cap B_n|}
 \le\left(1-\frac{cH^2}{\ln(2/H)}\right)^{d-2}.                       \tag{1}
```

The limit takes the width to infinity at each fixed source. For all sufficiently large degrees in this entire Salem interval, Dobrowolski's bound $`H\gg(\ln\ln d/\ln d)^3`$ and monotonicity of $`H^2/\ln(2/H)`$ bound the right side by $`\exp[-c' d(\ln\ln d)^5/(\ln d)^6]`$ with an absolute $`c'>0`$. Thus the occupied fraction, with the width limit taken first, tends to zero on every sequence of such sources with degree tending to infinity. [The inner box theorem](a-single-binary-window-covers-every-small-salem-reduction-at-the-volume-threshold.md). [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

## The limiting convex hull

Write the unit-circle embeddings as $`z_1,\ldots,z_s`$. Their powers are equidistributed on the full torus. Indeed, in a multiplicative relation equal to a root of unity, an automorphism of the splitting field can send any chosen $`z_j`$ to $`\beta`$. All the other selected roots still have modulus one because the inverse partner of the chosen root was omitted. Taking the modulus forces its exponent to vanish, and the character criterion gives equidistribution. Write $`U`$ for a vector of independent uniform points of the circle. The symmetric convex body $`Z\subset\mathbb C^s`$ has support function

```math
 h_Z(w)=\frac12\mathbb E|\langle w,U\rangle|,\qquad
 I=[0,\beta/(\beta-1)],\qquad \|w\|_2=1,                              \tag{2}
```

where the inner product is real. This is positive in every direction since $`\mathbb E\langle w,U\rangle^2=1/2`$.

Let $`l=\lfloor n/2\rfloor`$ and $`r=\lceil n/2\rceil-1`$. Divide the expanding, contracting and neutral coordinates respectively by $`\beta^r,\beta^l,n`$. Then the rescaled $`B_n`$ converges in Hausdorff distance to $`I^2\times Z`$. Take $`k\to\infty`$ with $`k=o(n)`$. The first and last $`k`$ segments give independent copies of $`I`$ in the limit. Their other real coordinates have vanishing length and their total normalized neutral length is at most $`2k\sqrt{s}/n`$. The middle has real length $`O_\beta(\beta^{-k})`$ in both coordinates. Its neutral support function is the mean of $`\max(0,\langle w,(z_j^i)_j\rangle)`$ up to an $`o(1)`$ endpoint error, and hence tends to $`h_Z(w)`$. Convergence is uniform on the fixed-dimensional unit sphere by equicontinuity. If $`\Delta`$ is the covolume of $`O`$, it follows that

```math
 |O\cap B_n|\sim \Delta^{-1}\beta^{n-1}n^u\,|I|^2\,\mathrm{vol}(Z).    \tag{3}
```

Indeed the rescaled fundamental cells have diameter tending to zero and volume $`\Delta/(\beta^{n-1}n^u)`$. The rescaled convex bodies eventually contain each compact subset of the limiting interior and lie in arbitrarily small enlargements of the limit. Counting fundamental cells between these boundaries proves (3), also for any fixed interior box and uniformly in lattice translations.

## The exact directional entropy of the binary words

For a single neutral coordinate let $`a_*=1/\pi`$, its limiting maximum normalized real part. The number of binary strings whose first neutral real part before rescaling is at least $`na`$ is $`\exp(n(s_0(a)+o(1)))`$ at each fixed $`0\lt a\lt a_*`$, where

```math
 \psi(t)=\frac1{2\pi}\int_0^{2\pi}\ln(1+e^{t\cos\theta})\,d\theta,
 \qquad s_0(a)=\inf_{t\ge0}\{\psi(t)-ta\}.                             \tag{4}
```

The normalized logarithm of the weighted word count converges to $`\psi(t)`$ by equidistribution, giving the upper bound. The derivative increases strictly from zero to $`a_*`$. To get the lower bound choose $`a'>a`$ below $`a_*`$ and fix $`t`$ with $`\psi'(t)=a'`$. Give digit $`i`$ probability $`e^{tc_i}/(1+e^{tc_i})`$ of being one, independently, where $`c_i`$ is the real part of $`z_1^i`$. Its normalized word projection has mean tending to $`a'`$ and variance at most $`1/n`$. Undo the weights on a small interval about $`a'`$, then shrink the interval and take $`a'\downarrow a`$. This proves (4) with the lower exponent as well.

The unique $`a_H`$ with $`s_0(a_H)=H`$ lies strictly between zero and $`a_*`$. At fixed $`a_H\lt a\lt a_*`$ every positive-volume box strictly inside the limiting body with first neutral real part above $`a`$ has an occupied fraction at most $`\exp[-n(H-s_0(a))+o(n)]`$ by (3) and (4). Such boxes exist, since a full-dimensional convex body has interior points arbitrarily close to every support plane. The width of this cap satisfies

```math
 \frac1\pi-a_H=\frac{3}{2\pi}H^2+O(H^4)\qquad(H\downarrow0).           \tag{5}
```

In fact $`b(t)=\psi(t)-t/\pi=(2/\pi)\int_0^1\ln(1+e^{-tx})(1-x^2)^{-1/2}\,dx`$. Expansion of the weight at zero, with an exponentially small tail away from zero, gives $`b(t)=\pi/(6t)+O(t^{-3})`$ and $`-b'(t)=\pi/(6t^2)+O(t^{-4})`$. Here $`\int_0^\infty\ln(1+e^{-v})\,dv=\pi^2/12`$ by the alternating square sum, and integration by parts gives the differentiated leading constant. Thus $`s_0`$ decreases continuously from $`\ln2`$ to zero. At its level $`H`$ one has $`H=b-tb'`$ and $`a_*-a_H=-b'`$, giving (5).

## Controlling all directions with one absolute constant

In a real unit direction the random variable $`X=\langle w,U\rangle`$ has the law of $`\sum_{j=1}^s a_j\cos\theta_j`$ for independent uniform angles, with $`a_j\ge0`$ and $`\sum_j a_j^2=1`$. We claim

```math
 \mathbb P(|X|\le v)\le C v\ln(2/v)\quad (0\lt v\le1/2),\qquad
 \mathbb E\ln(1+e^{-t|X|})\le C\frac{\ln(2+t)}{t}\quad(t\ge2).          \tag{6}
```

If some $`a_j>1/2`$, consider the radius $`R=|\sum_j a_j e^{i\theta_j}|`$. Conditional on all other phases, a disk of radius $`v`$ intercepts a fraction at most $`Cv`$ of the largest circle, by its chord lengths. Thus $`\mathbb P(R\le v)\le Cv`$. Rotational invariance gives $`\mathbb P(|X|\le v)\le C\mathbb E\min(1,v/R)`$. Splitting at $`v,2v,4v,\ldots,1`$ proves the first bound.

Otherwise omit zero coefficients and put $`p_j=a_j^{-2}\ge4`$. The Bessel function $`J_0(t)=\mathbb E e^{it\cos\theta}`$ satisfies $`\int_\mathbb R |J_0(y)|^p\,dy\le C/\sqrt p`$ for $`p\ge4`$. Its Taylor expansion gives a Gaussian majorant near zero. Away from zero its absolute value is strictly below one, uniformly on compact sets, and it is $`O(|y|^{-1/2})`$ at infinity. The fourth power is therefore integrable, and the integral away from zero decreases exponentially in $`p`$. Hölder's inequality bounds the integral of the absolute characteristic function by $`\prod_j(a_j^{-1}\int |J_0(y)|^{p_j}\,dy)^{a_j^2}\le C`$. Fourier inversion gives a uniformly bounded density. Finally $`\ln(1+e^{-t|X|})\le e^{-t|X|}`$ and integration of the first distribution bound yields the second estimate of (6). [Bessel integral](https://dlmf.nist.gov/10.9). [Large-argument expansion](https://dlmf.nist.gov/10.17).

Take $`t=C_1\ln(2/H)/H`$ with a sufficiently large absolute $`C_1`$ and $`\epsilon=c_1 H^2/\ln(2/H)`$ with a sufficiently small absolute $`c_1`$. Equation (6) makes the pressure remainder $`\mathbb E\ln(1+e^{tX})-t h_Z(w)`$ at most $`H/8`$ and $`t\epsilon\le H/8`$. The exponential bound from (4) in direction $`w`$ then counts at most $`\exp[(H/4+o(1))n]`$ strings whose normalized neutral coordinate $`v`$ satisfies $`\langle w,v\rangle\ge h_Z(w)-\epsilon`$.

Put $`\kappa=cH^2/\ln(2/H)`$, so small that $`\kappa h_Z(w)\le\epsilon/4`$ in every direction, using $`h_Z(w)\le1/(2\sqrt2)`$. Any point outside $`(1-\kappa)Z`$ satisfies $`\langle w,v\rangle>(1-\kappa)h_Z(w)`$ for some unit $`w`$. All normalized neutral sums have norm at most $`\sqrt{s}`$. A finite net of mesh $`\epsilon/[4(1+\sqrt{s})]`$ then gives a direction satisfying the preceding exponential bound. The net is fixed before $`n`$ tends to infinity. In particular at most $`\exp[(H/2)n]`$ strings lie outside this smaller body for all sufficiently large $`n`$ at each fixed source. The remaining distinct sums have scaled real coordinates in $`I^2`$ and neutral coordinate in $`(1-\kappa)Z`$. Counting the lattice points there by the same fundamental cells as in (3) proves (1).

## The actual endpoints in a cyclic group of prime order

Let $`n=\lceil\log_2 p\rceil`$ and let $`x`$ be any root of the minimal polynomial of $`\beta`$ modulo $`p`$. Center the ordinary binary endpoint by multiplying it by $`x^{-l}`$, where $`l=\lfloor n/2\rfloor`$. For every sufficiently large reducing prime and every such root, the resulting endpoints are in bijection with the distinct native values in $`S_n`$. Indeed a nonzero native difference has its real absolute values bounded by $`C_\beta\beta^r,C_\beta\beta^l`$ and its neutral absolute values by $`n`$. Its absolute field norm is at most $`C_\beta^2\beta^{n-1}n^u\lt p`$ for large $`p`$. A difference vanishing at $`x`$ would have norm divisible by $`p`$.

Assign each endpoint the normalized neutral coordinates of its unique centered native value. The count outside $`(1-\kappa)Z`$ is at most $`p^{H/(2\ln2)+o(1)}`$. The total count is $`p^{H/\ln2+o(1)}`$ by (3) and the positive-volume inner box from the [native covering theorem](a-single-binary-window-covers-every-small-salem-reduction-at-the-volume-threshold.md). Thus an endpoint chosen uniformly among the distinct sums falls outside the contracted body with probability at most $`p^{-H/(2\ln2)+o(1)}`$. All three estimates take the prime to infinity at the fixed source, uniformly over its reducing roots.
