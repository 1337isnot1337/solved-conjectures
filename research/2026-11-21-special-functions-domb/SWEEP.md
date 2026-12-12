# Replacing complex points on short vertical segments

This estimate is used at [the Domb midpoint](MIDDLE.md). The aim is a bound at distances tending to zero where a comparison up to an unspecified subexponential factor would be insufficient.

Write $`P_\nu(u)=\prod_{i\lt j}(u_j-u_i)^2\prod_i u_i^{\nu_i}`$ for any $m$ and nonnegative integer powers. Take a density $w$ on $[0,1]$ bounded below by $`c\sqrt{1-u}`$ for fixed $c\gt0$. We allow a fixed number of vertical segments, with either choice of direction, starting at interior real points $t_j$ and having positive heights $h_j$ in absolute value. Suppose $`t_j\to p_j\in(0,1)`$ and $`h_j\to0`$. The limits $p_j$ need not be distinct. For each $j$ fix $`p_j^2\lt a_j\lt p_j`$ and write

```math
 c_j=\frac1{\sqrt{(p_j-a_j)(1-p_j)}}.
```

**Lemma.** Mark any subset $S$ of the coordinates, putting each $`z_i`$ for $`i\in S`$ on one of the segments, with $`\Re z_i=t_j`$ and $`0\lt v_i=|\Im z_i|\le h_j`$. Put all other coordinates in $[0,1]$. For each fixed $`\epsilon\gt0`$, whenever the segments are sufficiently short and their bases sufficiently close to their limits,

```math
 |P_\nu(z)|\le
 \exp\left(\frac{1+\epsilon}4 m^2\sum_j c_j^2 h_j^2+C_\epsilon |S|\right)
 \int P_\nu(x)\prod_{i\in S}
 \frac{v_i w(x_i)\,dx_i}{(x_i-\Re z_i)^2+v_i^2}. \tag{1}
```

The integral is over the unit interval in each marked coordinate, keeping $`x_i=z_i`$ in the others. No bound on the powers is needed. For $`S=\varnothing`$ one may simply use equality without the exponential factor.

## One point

For a single segment abbreviate its data by $p,a,t,h$. Put $`z=t+i v`$, using conjugation for a downward segment. Let $\Phi$ take the exterior of $[a,1]$ to the exterior unit disk by

```math
 \frac{\Phi+\Phi^{-1}}2=\frac{2z-1-a}{1-a},\qquad
 g(z)=\log|\Phi(z)| .
```

Push the exterior disk Poisson probability at $`\Phi(z)`$ on the unit circle back to $[a,1]$ by the inverse map, calling the resulting probability $\mu_z$. For $b$ off the interval set

```math
 G(z,b)=\log\left|\frac{\Phi(z)\overline{\Phi(b)}-1}{\Phi(z)-\Phi(b)}\right|\ge0
```

and for $b$ on the interval put $G(z,b)=0$. We use

```math
 \log|z-b|=\int\log|x-b|\,d\mu_z(x)+g(z)-G(z,b). \tag{2}
```

For $b$ off the interval this is the Poisson formula for the harmonic function on the exterior, including infinity, obtained by subtracting $g$ and adding $G$ on the left. The singularities cancel. For $b$ on the interval take a normal limit, justified by integrability of the logarithm against the arcsine density and the bounded Poisson kernel for fixed $z$.

At $b=0$ the last two terms in (2) have nonpositive sum for all the points in question. In fact as $`t\to p`$ and $`v\to0`$,

```math
 g(z)/v\to \frac1{\sqrt{(p-a)(1-p)}},\qquad
 G(z,0)/g(z)\to \frac{\sqrt a}{p}\gt1. \tag{3}
```

The first follows from the inverse cosine derivative. For the second write $`\Phi(0)=-R`$ where $`R=(1+\sqrt a)/(1-\sqrt a)`$. At a point $`e^{i\theta}`$ over $p$ the radial derivative of $G$ in the disk coordinate equals $`(R^2-1)/(R^2+1+2R\cos\theta)=\sqrt a/p`$. This proves the claim and explains the choice of interval. Every power of the modulus can be replaced by its averaged log without any loss.

We will use the finite measure $`dQ_z(x)=v w(x)\,dx/((x-t)^2+v^2)`$. Uniformly in the indicated range,

```math
 \int\log(d\mu_z/dQ_z)\,d\mu_z\le C . \tag{4}
```

Indeed the Poisson density on the circle is $`(|\Phi(z)|^2-1)/|e^{i\theta}-\Phi(z)|^2`$ relative to normalized angle. Its numerator is $O(v)$ by (3). The denominator is at least a constant times $`|x-z|^2`$ by the Lipschitz bound for the inverse map near the circle. After the cosine substitution this gives

```math
 \frac{d\mu_z}{dx}\le
 \frac{C v}{((x-t)^2+v^2)\sqrt{(x-a)(1-x)}}.
```

Thus the positive part of the log ratio in (4) is bounded away from the endpoints and grows at most logarithmically at them. On fixed small endpoint neighborhoods the last density is bounded by a constant times the arcsine density, proving (4).

## Interaction on one segment

When both points are on the same vertical segment, with heights $v,u$, we have uniformly

```math
 G(t+iv,t+iu)\ge(1-o(1))\,\log\frac{v+u}{|v-u|}. \tag{5}
```

To verify this, follow $\Phi$ by a fractional linear transformation to a half plane, sending the boundary near the chosen side of $p$ to a finite real segment. The resulting map $\psi$ continues analytically through that side with nonzero real derivative. The formula for $G$ becomes

```math
 \frac12\log\left(1+
 \frac{4|\Im\psi(t+iv)|\,|\Im\psi(t+iu)|}
      {|\psi(t+iv)-\psi(t+iu)|^2}\right).
```

Each imaginary part is the height times the absolute derivative at $p$ up to relative $o(1)$, and the distance has the same estimate using $|v-u|$. Concavity of the logarithm gives (5).

For $0\lt x,y\le1$ set $`K(x,y)=\log((x+y)/|x-y|)`$. We claim for any finite list $x_i$ of length $l$, any $B\ge0$ and fixed $`\delta\gt0`$,

```math
 2B\sum_i x_i-\sum_{i\ne j}K(x_i,x_j)
 \le (1+\delta)\frac{B^2}{4}+C_\delta l. \tag{6}
```

Use the measure $`d\beta(y)=y\,dy/(\pi\sqrt{1-y^2})`$. Its potential is

```math
 \int K(x,y)\,d\beta(y)=x,\qquad \int x\,d\beta(x)=1/4.
```

Indeed the first integral equals minus the integral of $`y\log|x-y|`$ against the arcsine law on $[-1,1]$, by reflection. Its value is the first cosine coefficient computed in [the log calculation](DENSITY.md#domb-near-zero).

Use the partial sums $K_L$ over positive odd $n\le L$ of

```math
 K(x,y)=2\sum_{n\ \mathrm{odd}}\frac{\exp(-n|\log x-\log y|)}n .
```

Each term is positive semidefinite. For real arguments $s,t$ the kernel $`e^{-n|s-t|}`$ is the integral over $`u\le\min(s,t)`$ of $`2n e^{-n(s-u)}e^{-n(t-u)}`$. Given small $\eta\gt0$, for sufficiently large fixed $L$,

```math
 \int K_L(x,y)\,d\beta(y)\ge(1-\eta)x
 \qquad (0\lt x\le1).
```

To see uniformity, divide by $x$. The quotient is continuous for positive $x$, and extends to value one at zero. The first term has this limit by $`2\int y^{-1}\,d\beta(y)=1`$ and all later terms have limit zero by domination by the first. The quotients increase pointwise to one on the compact interval. Apply Dini's theorem.

The $K_L$ energy of $`\sum_i\delta_{x_i}-(B/(1-\eta))\beta`$ is nonnegative. Expanding, using the potential bound and the upper bound $1/4$ on the energy of $\beta$, and subtracting the constant diagonal $`K_L(1,1)l`$ gives (6) for small enough $\eta$.

## Combining the estimates

Apply (2) to each marked point, using its own assigned interval. For a pair of marked points apply it to the first and then the second against the first point's replacement measure. Drop the nonnegative Green terms that occur with minus signs except for the first Green term when both points are assigned to the same segment. Use (3) at the powers. With $\mu$ the product of the replacement probabilities this yields

```math
 \log|P_\nu(z)|\le\int\log P_\nu(x)\,d\mu(x)
 +2(m-1)\sum_{i\in S}g_i(z_i)
 -\sum_j\sum_{\substack{i\ne l\\i,l\text{ on segment }j}}G_j(z_i,z_l).
```

Coincident points in the original configuration give the lemma immediately. For each segment use (3), (5) and (6) with $`x_i=v_i/h_j`$. More explicitly, if the relative errors in the first estimate of (3) and in (5) are at most $\eta$, take $`B=m c_j h_j(1+\eta)/(1-\eta)`$ and multiply (6) by $`1-\eta`$. Choose $\eta,\delta$ sufficiently small for (1). Finally Jensen's inequality gives

```math
 \exp\left(\int\log P_\nu\,d\mu\right)
 \le \exp\left(\sum_{i\in S}\int\log(d\mu_i/dQ_i)\,d\mu_i\right)
       \int P_\nu \prod_{i\in S}dQ_i .
```

Use (4) to conclude (1).
