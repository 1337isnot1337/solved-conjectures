# How often a translate attains the relative-unit period

For an irreducible reciprocal noncyclotomic algebraic unit $`\alpha`$, the relative-unit contribution along a geodesic has a maximum over its logarithmic torus of translates. At bounded Mahler measure and sufficiently large degree the original geodesic attains that maximum. With one expanding logarithmic coordinate every translate attains it. With two or more coordinates the fraction of translates attaining any fixed fraction of it tends to zero. Both the width of the peak and the number of Fourier modes required to recover its height admit quantitative bounds.

Write $`n=2d=[E:\mathbb Q]`$, $`E=\mathbb Q(\alpha)`$, and $`F=\mathbb Q(\alpha+\alpha^{-1})`$. The $`s`$ real split places and $`t`$ complex places of $`F`$ give $`r=s+t`$ logarithmic coordinates of weights one and two, respectively. Put $`q=s+2t`$, $`p=2d-q`$, and $`m=r-1`$. Use the metric with these weights and its volume on each subspace. Let $`\Lambda`$ be the logarithmic lattice of norm-one units, $`L=\log M(\alpha)`$, $`b=\lambda(\alpha)/L`$, $`\nu=\|b\|`$, and $`L_* b`$ the primitive vector on the positive ray of $`b`$. Thus $`L_*\le L\le\log B`$ for a fixed measure ceiling $`B`$. Let $`\Gamma`$ be the orthogonal projection of $`\Lambda`$ onto $`b^\perp`$. In a space of dimension zero take covolume one. Write $`\omega`$ for the norm-one torsion order. [Coordinates and exact unit count (L1–L8)](relative-unit-logarithms.md). [Relative regulator and covolume (UR6–UR8)](class-numbers-relative-regulators-and-the-translated-unit-count.md).

## Separation and the profile at a single geodesic

Let $`\ell`$ be the minimum length of a nonzero vector of $`\Gamma`$, with value infinity for $`m=0`$. If $`m>0`$, then

```math
 \sqrt q\,\ell+\tfrac12 L_*
 \ \ge\ \frac{c n}{L_*\,(\log(3n))^{36}} .
 \tag{UP1}
```

Indeed, choose a lift of a shortest projected vector and multiply its representative $`\beta`$ by a power of a unit $`\epsilon`$ representing $`L_*b`$. Its longitudinal displacement from the transverse plane then has the form $`u b`$ with $`|u|\le L_*/2`$. The units $`\epsilon,\beta`$ are multiplicatively independent by projection. Their absolute heights satisfy $`nh(\epsilon)=L_*`$ and $`nh(\beta)\le\sqrt q\,\ell+L_*/2`$ by the weighted Cauchy–Schwarz inequality and $`\sum_i\omega_i b_i=1`$. Their common field has degree at most $`n`$. Applying the two-height theorem gives (UP1), even if $`\epsilon`$ generates a proper subfield of $`E`$. In particular $`\ell\to\infty`$ uniformly at fixed $`B`$, since $`q\le n/2`$. [Amoroso and Viada, Corollary 1.6](https://doi.org/10.4171/CMH/256). [Height conventions in the relative-unit lattice](transverse-unit-exclusion.md).

For a translate $`x`$ in $`b^\perp/\Gamma`$, let $`\mathcal B(x)`$ be its relative-unit contribution. Longitudinal translation drops out of the period integral. Write $`\Theta`$ for the absolute first coordinate of a uniformly distributed point on the unit sphere in $`\mathbb R^p`$. Set

```math
 a(u)=\frac{u}{\sqrt8}\left(1+\frac{1-u^2}{8d}\right)^{-1/2},\qquad
 C_a=\left\{v:\sum_i\omega_i\sinh^2(v_i)\le a^2\right\}.
```

Solving the inequality in the spherical kernel (L5) gives $`K(v)=\Pr\{v\in C_{a(\Theta)}\}`$, up to null boundary events. Each $`C_a`$ is centrally symmetric and convex. It contains the weighted ball of radius $`\mathop{\mathrm{arsinh}}a`$ and is contained in the ball of radius $`a`$. For the first inclusion use $`\sum_i\omega_i\sinh^2(v_i)\le\sinh^2\|v\|`$, by convexity of $`\sinh`$ from zero. Let $`J(z)=\int_{\mathbb R}K(z-Tb)\,dT`$. Unfolding gives $`\mathcal B(x)=\omega(2L_*)^{-1}\sum_{\gamma\in\Gamma}J(x-\gamma)`$. The projected supports are disjoint as soon as $`\ell>2/\sqrt8`$. This holds for every sufficiently large $`n`$ at fixed $`B`$. A parallel chord through zero in a centrally symmetric convex body is at least as long as any chord in that direction: average the endpoints of the chord with the reversed endpoints of its reflection. Applying this to every level set proves $`\sup_x\mathcal B(x)=\mathcal B(0)`$.

Write $`m_j=\mathbb E\Theta^j=\Gamma(p/2)\Gamma((j+1)/2)/(\sqrt\pi\,\Gamma((p+j)/2))`$, where the gamma functions here have real arguments. The two ball inclusions give $`2\,\mathbb E\mathop{\mathrm{arsinh}}a(\Theta)\le\nu J(0)\le2\,\mathbb E a(\Theta)`$. Since $`m_3/m_1=2/(p+1)`$, $`d\le p\le2d`$, and $`a(u)=u(1+O(1/d))/\sqrt8`$, this yields uniformly

```math
 \mathcal B(0)=\frac{\omega m_1}{2\sqrt2\,\nu L_*}(1+O(d^{-1}))
              =\frac{\omega}{2\nu L_*\sqrt{\pi p}}(1+O(d^{-1})).
 \tag{UP2}
```

In the Salem signature $`r=1`$, $`p=2d-1`$, $`\omega=2`$ and $`\nu=1`$. The exact value on every translate is $`\mathbb E[2\mathop{\mathrm{arsinh}}a(\Theta)]/L_*`$, since the kernel lives on one real coordinate. The dependence on the unknown primitive length remains explicit.

If $`z`$ is transverse, the ball bounds also bound $`\nu J(z)/2`$ between the expectations of $`\sqrt{((\mathop{\mathrm{arsinh}}a(\Theta))^2-\|z\|^2)_+}`$ and $`\sqrt{(a(\Theta)^2-\|z\|^2)_+}`$. Thus for bounded $`u=\sqrt{8p}\|z\|`$,

```math
 \frac{J(z)}{J(0)}=\Phi(u)+o(1),\qquad
 \Phi(u)=\frac{\mathbb E\sqrt{(G^2-u^2)_+}}{\mathbb E|G|},
 \qquad G\sim N(0,1).
 \tag{UP3}
```

The convergence is uniform on compact intervals of $`u`$ and over directions. Indeed $`\sqrt p\,\Theta`$ tends in distribution to $`|G|`$ by representing a uniform sphere point as a Gaussian vector divided by its length. The scaled inner and outer radii both have that limit after multiplication by $`\sqrt{8p}`$, and their second moments are uniformly bounded. This proves convergence of the two bounding expectations. Monotonicity in $`u`$ and continuity of $`\Phi`$ give uniformity on compact intervals. For large $`u`$ a uniform bound follows by replacing the square root from the outer ball by $`(\Theta/\sqrt8)\mathbf1_{\Theta\ge\sqrt8\|z\|}`$. Integrating the spherical density weighted by $`\Theta`$ gives $`J(z)/J(0)\le (1+O(d^{-1}))(1-8\|z\|^2)_+^{(p-1)/2}`$.

For fixed $`0<\eta<1`$, let $`u_\eta`$ be the unique positive solution of $`\Phi(u_\eta)=\eta`$. For $`m>0`$ the probability under Haar measure of reaching this level satisfies

```math
 \Pr\{\mathcal B(x)\ge\eta\mathcal B(0)\}
 =\frac{\kappa_m}{\det\Gamma}
      \left(\frac{u_\eta+o(1)}{\sqrt{8p}}\right)^m,\qquad
 \kappa_m=\frac{\pi^{m/2}}{\Gamma(1+m/2)} .
 \tag{UP4}
```

Indeed the uniform chord bounds sandwich the level set between the two corresponding transverse balls with radii $`(u_\eta\pm o(1))/\sqrt{8p}`$. Their copies are disjoint. The error in (UP4) is inside the power, including when $`m`$ grows.

## Total mass and the cost of recovering the peak

The mean divided by the peak has an explicit asymptotic also when $`r`$ grows proportionally to $`d`$. With probability Haar measure on the transverse torus, put $`f=\int\mathcal B(x)\,dx/\mathcal B(0)`$. Then

```math
 \begin{aligned}
 f&=\frac{\kappa_r m_r}
 {2\,8^{(r-1)/2}m_1\det\Gamma}
 \exp\left(-\frac{r(p-1)}{16d(p+r)}-\frac{s+t/2}{16(p+r)}\right)
 (1+O(d^{-1/2})).
 \end{aligned}
 \tag{UP5}
```

The covolume in this formula is $`2^{-t/2}R^{(1)}/(\nu L_*)`$, with $`R^{(1)}`$ given by the torus class-number identity. When $`m=0`$ one has $`f=1`$ exactly. For (UP5) unfold the mean. Its ratio to the peak is $`\int K(v)\,dv_\omega/(\nu J(0)\det\Gamma)`$, where $`dv_\omega`$ denotes weighted volume. The change of variables $`y_i=\sqrt{\omega_i}\sinh(v_i)`$ takes $`C_a`$ to an ordinary ball, with volume density $`\prod_i(1+y_i^2/\omega_i)^{-1/2}`$. After factoring out $`\kappa_r8^{-r/2}m_r`$ in the integral, the remaining multiplier is $`\mathbb E e^T`$, where $`U`$ is uniform in the Euclidean unit $`r`$-ball and $`Y`$ is an independent beta variable with parameters $`((r+1)/2,(p-1)/2)`$. Here $`Y`$ is the law of $`\Theta^2`$ tilted by $`\Theta^r`$. The exponent is

```math
 T=-\frac r2\log\left(1+\frac{1-Y}{8d}\right)
    -\frac12\sum_i\log\left(1+
         a(\sqrt Y)^2 U_i^2/\omega_i\right).
```

This is uniformly bounded. In its first term replace the logarithm by $`(1-Y)/(8d)`$ with error $`O(1/d)`$. In its second term replace the sum of logarithms by $`(Y/8)\sum U_i^2/\omega_i`$. The expected absolute error is $`O(1/d)`$, since $`a(\sqrt Y)^2=(Y/8)(1+O(1/d))`$, $`\mathbb E\sum U_i^4=3r/((r+2)(r+4))`$, and $`\mathbb E Y^2=(r+1)(r+3)/((p+r)(p+r+2))`$. Lastly $`\mathbb E Y=(r+1)/(p+r)`$, $`\mathop{\mathrm{Var}}Y=O(1/d)`$, and $`V=\sum U_i^2/\omega_i`$ has mean $`(s+t/2)/(r+2)`$ and variance $`O(1/r)`$. The latter follows from the ball moments $`\mathbb E U_i^2U_j^2=(1+2\mathbf1_{i=j})/((r+2)(r+4))`$. Independence gives $`\mathbb E|YV-\mathbb E Y\,\mathbb E V|=O(d^{-1/2})`$ since $`\mathbb E Y\ll(r+1)/d`$. Replacing $`T`$ by the deterministic exponent in (UP5) therefore costs $`O(d^{-1/2})`$ in expected absolute value. The exponential is Lipschitz on this bounded interval. This proves the stated multiplier on dividing by $`\nu J(0)`$ from (UP2).

The associated translation average is a convolution on $`b^\perp/\Gamma`$. Let $`T_{\mathcal B}`$ be this operator with kernel $`\mathcal B`$ and probability Haar measure. The constant character attains its operator norm $`\int\mathcal B`$, since the absolute value of any Fourier coefficient is at most that integral. Write $`\|T\|_{\rm HS}^2`$ for the sum of squares of all singular values. For $`m>0`$,

```math
 \frac{\|T_{\mathcal B}\|_{\rm HS}^2}{\|T_{\mathcal B}\|^2}
 \ \ge\ \frac{1}{\Pr\{\mathcal B>0\}}
 \ \ge\ (\sqrt2\,\ell)^m .
 \tag{UP6}
```

Indeed the support is contained in a ball of radius $`1/\sqrt8`$ in the quotient. The ball of radius $`\ell/2`$ embeds up to a null boundary, so its volume is at most $`\det\Gamma`$. Apply Cauchy–Schwarz to $`\mathcal B`$ on its support and Parseval to its convolution. At bounded measure (UP1) gives a lower bound $`(c_B\sqrt n/(\log(3n))^{36})^m`$ in (UP6). Thus any $`k`$ eigenvalues of the positive operator $`T_{\mathcal B}^*T_{\mathcal B}`$ capture at most $`k/(\sqrt2\ell)^m`$ of its trace. There is also a direct pointwise bound: any partial Fourier sum using $`k`$ of the actual coefficients has absolute value at most $`kf\,\mathcal B(0)`$ at the marked geodesic. Formula (UP5) supplies that cost including the covolume. These estimates describe translation of the relative-unit contribution within its logarithmic torus. The arithmetic period operator on quaternion records has a different domain. A uniform lower bound on $`L_*`$ in rank one and a uniform Mahler gap remain open.
