# The horizontal mean of the rational-line count

Let $`F`$ be totally real of degree $`d`$ and discriminant $`D`$. Fix a rational line of normalized height $`y>0`$ on the maximal adapted Hilbert modular quotient. At fixed imaginary coordinates, average over the horizontal translation torus with probability measure. Write $`A_u(y)`$ for the mean number of **other** rational lines of height at least $`u>0`$. Set $`K=(2\pi)^d h_F R_F/(4D\zeta_F(2))`$ and $`M=K/u`$. An absolute constant $`C`$ gives

```math
 \left|A_u(y)-M\right|\le C\sqrt{y/u}\left(1+\log^+\frac K{\sqrt{uy}}\right),
 \qquad \log^+ t=\max(0,\log t).                                      \tag{HSC1}
```

The bound is uniform in the field, cusp class and height shape. Thus $`A_u(y)/M\to1`$ whenever $`uy/K^2\to0`$. This compares the scattering term with the global mean even when the count at an individual horizontal position fluctuates. [Height normalization and scattering HC2](second-moment-for-coverage-by-the-adapted-cusps.md#the-scalar-series-on-the-adapted-component).

## Mellin transform of the positive count

Let $`V_d(t)`$ be the Euclidean volume of $`\{w\in\mathbb R^d:\prod_j(1+w_j^2)\le1/t\}`$, assigning zero for $`t\ge1`$. For an integral ideal $`\mathfrak b`$ put $`n=N\mathfrak b`$ and $`\varphi_F(\mathfrak b)=n\prod_{\mathfrak p\mid\mathfrak b}(1-1/N\mathfrak p)`$. The horizontal average in CM4 is

```math
 A_u(y)=\frac y{\sqrt D}\sum_{\mathfrak b}\varphi_F(\mathfrak b)V_d(uy n^2).
                                                                    \tag{HSC2}
```

Indeed the slopes of exact denominator $`\mathfrak b`$ occupy $`\varphi_F(\mathfrak b)`$ translation classes. Tiling by horizontal translates and scaling by the imaginary coordinates gives the factor $`y/\sqrt D`$. This applies equally to a finite cover with the count pulled back from the maximal quotient. [Exact slope formula CM3–CM4](cusp-multiplicity-on-the-period-energy.md#slopes-at-a-given-rational-line).

For $`\mathop{\rm Re}s>1`$ the Mellin transform of $`V_d`$ equals $`(\sqrt\pi\,\Gamma(s-1/2)/\Gamma(s))^d/s`$ by integration first in $`t`$, then separately in the real coordinates. The Euler factors of $`\sum_{\mathfrak b}\varphi_F(\mathfrak b)n^{-2s}`$ give $`\zeta_F(2s-1)/\zeta_F(2s)`$. Positivity at real $`s>1`$ gives absolute convergence on these lines. With $`\Lambda_F(s)=D^{s/2}\pi^{-ds/2}\Gamma(s/2)^d\zeta_F(s)`$ we obtain

```math
 \int_0^\infty A_u(y)u^{s-1}du=\frac{y^{1-s}}s\phi(s),
 \qquad \phi(s)=\frac{\Lambda_F(2s-1)}{\Lambda_F(2s)} .              \tag{HSC3}
```

## A sharp threshold from positive smoothing

Fix a nonnegative smooth probability density $`\rho`$ supported in $`(0,1)`$. For $`0<h\le1`$ average $`A_{ue^{\pm hv}}(y)`$ against $`\rho(v)dv`$. Since $`A_u(y)`$ decreases in $`u`$, these two averages bracket the sharp count. Their Mellin inversions multiply the integrand $`\phi(s)y^{1-s}u^{-s}/s`$ by $`L_\pm(s)=\int\rho(v)e^{\mp hsv}dv`$. Throughout $`1/2\le\mathop{\rm Re}s\le3/2`$, integration by parts gives $`|L_\pm(s)|\le C_j(1+h|\mathop{\rm Im}s|)^{-j}`$ for every fixed integer $`j\ge0`$.

Shift from $`\mathop{\rm Re}s=3/2`$ to $`1/2`$. The only pole between these lines is at one with residue $`M L_\pm(1)`$, and $`|L_\pm(1)-1|\le 2h`$. The fixed-field contour shift uses only polynomial growth at large ordinates. For clarity, the numerator zeta in $`\phi`$ has this growth by convexity and the gamma ratio has it by Stirling. For the reciprocal denominator on $`1\le\mathop{\rm Re}(2s)\le3`$, the fixed-field zero-free region gives polynomial growth up to the boundary. Indeed at height $`T`$ use a horizontal displacement $`\delta\asymp_F1/\log(3+|T|)`$. At $`1+\delta+iT`$ the positive completed zero sum is $`O_F(1/\delta)`$ by the explicit formula and Euler majorization of the logarithmic derivative at $`1+\delta`$. For large $`|T|`$, zeros within unit vertical distance have horizontal distance $`\gg_F\delta`$ from the line one. Their Poisson kernels up to the displaced line stay within a constant multiple of those at its right edge, as do the kernels of the other zeros by their vertical distance. Integrating the logarithmic derivative across this displacement costs a bounded factor; farther to the right the Euler product gives $`\zeta_F(1+\delta)\le\zeta(1+\delta)^d`$. This suffices since $`L_\pm`$ decays to every order at fixed $`h,F`$. The removable point at $`s=1/2`$ in $`\phi`$ follows from its two completed zeta poles. [Zero-free region and explicit formula](https://arxiv.org/pdf/1106.1868). [Scattering residue and critical unitarity HC2](second-moment-for-coverage-by-the-adapted-cusps.md#the-scalar-series-on-the-adapted-component).

On the new line $`|\phi(1/2+it)|=1`$. The absolute value of each remaining integral is therefore at most

```math
 C\sqrt{y/u}\int_{\mathbb R}\frac{dt}{(1+|t|)(1+h|t|)^2}
 \le C'\sqrt{y/u}\,(1+\log(1/h)).
```

Taking $`h=\min(1,\sqrt{uy}/K)`$ bounds the residue error by $`2\sqrt{y/u}`$ and proves HSC1 with an absolute constant.

## Integrating at a covering cutoff

Write $`U=\max_v U_v`$ and assume $`U\ge u`$ everywhere, as at $`u=(\pi/4)^d/D`$. Put $`P_u(U)=1+A_u(U)`$, the horizontal mean in a chart about a line of maximal height. For any nonnegative integrable intensity $`e`$ of positive mean $`\bar e`$ on the quotient or a finite cover, define

```math
 p_e(\theta)=\bar e^{-1}\int_{U>\theta^2 K^2/u} e\,d\mu,
 \qquad 0<\theta\le1,\qquad \epsilon_\theta=C\theta(1+|\log\theta|).
```

The increasing function $`x(1+\log(1/x))`$ on $`0<x\le1`$ and HSC1 give $`|A_u(U)-M|\le\epsilon_\theta M`$ outside the displayed tail. Since HSC2 is nonnegative, one obtains the integrated lower bound

```math
 \frac1{\bar e}\int P_u(U)e\,d\mu
 \ \ge\ 1+M(1-\epsilon_\theta)_+(1-p_e(\theta)).                    \tag{HSC4}
```

On the bounded-Salem sequences of SM4 with $`d,D^{1/d}\to\infty`$ and $`u=c^d/D`$ for fixed $`0<c\le\pi/4`$, HSC2 gives the uniform upper bound $`A_u(U)\le C_{B,c}^d\sqrt D`$. In fact $`V_d(t)\le\pi^d/t`$ by integrating $`\prod_j(1+w_j^2)^{-1}`$, and only $`n\le X=(uU)^{-1/2}`$ contribute. For $`X\ge1`$ use $`\varphi_F(\mathfrak b)\le n`$ and $`\sum_{n\le X}1/n\le X^\eta\zeta_F(1+\eta)`$, summing over ideals. Here $`\eta=1/\log d`$, $`X\le1/u`$, $`D^{1/d}\le4B^2d`$, and SM4 bounds the zeta value by $`C_B^d`$. For $`X<1`$ the sum is empty. In particular

```math
 \frac1{\bar e}\int |A_u(U)-M|e\,d\mu
 \le M\epsilon_\theta+(C_{B,c}^d\sqrt D+M)p_e(\theta).               \tag{HSC5}
```

[Prime-ideal estimate SM4](second-moment-of-realized-rank-one-returns.md). [Trace discriminant bound LF2](relative-lvalue-damping.md). [Covering cutoff AH2](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md).

The difference $`C_u(z)-P_u(U(z))`$ records the remaining dependence on horizontal position. For $`U>1/u`$ and $`u\le1`$, both quantities equal one by the determinant inequality. On $`U>1`$ the maximizing line is unique and remains the maximizing line throughout each horizontal torus in its chart. Write $`\langle e\rangle_x`$ for the horizontal mean there. HSC2 gives the exact identity

```math
 \int_{U>1}(C_u-P_u(U))e\,d\mu
 =\int_{U>1}(C_u-P_u(U))(e-\langle e\rangle_x)\,d\mu .
```

On $`U\le1`$ the maximizing chart can change along the same torus. HSC4 and HSC5 control the positive radial contribution there. The integral of the remaining difference against the actual energy still needs a separate estimate.
