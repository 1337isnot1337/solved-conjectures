# Matching conjugates to a finite grid and comparing the scattering determinant

Let $`p`$ be prime, $`m=\lceil\log_2p\rceil`$ and $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. Write $`E=hm`$ for minus the logarithm of the fair collision probability at $`x`$ and $`E_D(m)`$ for the corresponding native entropy in $`\mathbb Q[T]/(D)`$. A marked monic irreducible factor $`P`$ of the full doubled plateau has degree $`d`$, unit constant term and logarithmic Mahler measure $`H=\ln M(P)`$. At sufficiently small $`h`$, the established estimates give $`E_P(m)\le2E`$, $`d\ll E/\ln(2+1/h)`$ and $`H\ll h`$. The argument applies whenever these three native bounds are given directly. A unit is power-stable if all its positive powers preserve its degree. The squared matching cost to the original grid is $`O(h^2)`$ for a power-stable marked unit. The proof also treats degree drops and separates radial and angular costs. [Native entropy and degree](biased-packets-inside-the-support-of-one-original-binary-word.md#a-leverage-bound-for-every-site-of-the-geometric-word). [Degree and height of the selected polynomial](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial).

## What the separate power lanes buy

Let $`\alpha`$ be a root of $`P`$. For a positive integer $`q`$, set $`\beta=\alpha^q`$, $`e=[\mathbb Q(\alpha):\mathbb Q(\beta)]`$ and $`n=\lfloor m/q\rfloor`$. Thus $`e\le q`$ and $`\beta`$ has degree $`d/e`$. Whenever $`q/e\le c/h`$ for a sufficiently small absolute $`c`$, there is an injection of the $`d`$ roots into the $`qn`$th roots of unity satisfying

```math
 \sum_i|\alpha_i-\zeta_i|^2\ll h/q. \tag{1}
```
Conjugates above different values of $`\beta`$ are assigned to different $`q`$th-power fibres. Exactly $`e`$ selected nodes lie over each selected $`n`$-grid node. The assignment may vary with $`q`$.

Indeed $`1,\ldots,\alpha^{e-1}`$ form a basis over $`\mathbb Q(\beta)`$. Place $`n`$ binary sites in each of the first $`e`$ residue classes modulo $`q`$. These disjoint subwords add directly, so their collision probabilities multiply. Adding the remaining independent sites contracts the $`\ell^2`$ norm of the endpoint law. Thus $`e E_\beta(n)\le E_P(m)\le2E`$, where the subscript $`\beta`$ denotes its minimal polynomial. Also $`m/q\ge[E/(cd)](d/e)`$. For sufficiently small $`h`$ we have $`n\ge8d/e`$, $`n\asymp m/q`$ and $`E_\beta(n)/n\ll qh/e`$.

The native power-basis Grams $`G_j`$ of $`\beta`$ have decreasing ratios $`1+s_j=\det G_{j+1}/\det G_j`$. The one-bit entropy increment is at least $`c'\min(s_j,1)`$. Sum these increments from $`d/e`$ to $`j\ge n/3`$. The endpoint determinant identity in the longer prefix or suffix through each site then bounds every leverage of the $`n`$-site word by $`O(qh/e)`$, including the first subsequent column by $`s_n\le s_{n-1}`$. The finite-cycle comparison assigns distinct $`n`$-grid nodes $`\omega`$ to the $`d/e`$ conjugates $`\beta'`$ with total squared error $`O(qh/e)`$. [All-site leverage](biased-packets-inside-the-support-of-one-original-binary-word.md#a-leverage-bound-for-every-site-of-the-geometric-word). [Finite-cycle matching](comparing-the-native-shift-with-the-original-finite-cycle.md#distinct-grid-points-for-all-roots).

Choose $`\theta=\arg(\beta'/\omega)\in[-\pi,\pi]`$ once per fibre. Assign each root $`\alpha'`$ over $`\beta'`$ to $`\zeta=(\alpha'/|\alpha'|)\exp(-i\theta/q)`$. Then $`\zeta^q=\omega`$, and the $`e`$ different roots give distinct branches. The small matching cost implies $`1/2\le|\beta'|\le2`$, and both $`\big||\beta'|-1\big|`$ and $`|\theta|`$ are $`O(|\beta'-\omega|)`$. Hence $`|\alpha'-\zeta|\le C|\beta'-\omega|/q`$. Summing over all $`e`$ roots per fibre proves (1). Nearest-grid rounding $`j\mapsto\lfloor jm/(qn)+1/2\rfloor`$ injects the $`qn`$ indices into the $`m`$-grid and moves each point by at most $`\pi/m`$. The squared cost after rounding is $`O(h/q+d/m^2)`$.

In particular $`q=\lfloor c/h\rfloor`$ gives $`O(h^2)`$ in every case. More precisely, start at $`q=t=\lfloor c/h\rfloor`$ and iterate $`q\mapsto te(q)`$, with $`e(q)=[\mathbb Q(\alpha):\mathbb Q(\alpha^q)]`$. Each $`q`$ divides its successor because relative degrees divide along multiples, and $`q\le td`$. At the resulting fixed point $`q=te`$, the cost after rounding is $`O(h^2/e)`$ since $`de\le d^2\ll E^2`$. Enlarging an angular interval by $`r`$ at both ends adds $`O(1+mr)`$ grid points. Roots assigned outside its enlargement cost $`\gg r^2`$ each for $`0\lt r\le1`$. Optimization bounds its original root count by the full $`m`$-grid count plus $`O(1+(E^2/e)^{1/3})`$. At a power-stable input $`e=1`$.

## A discriminant estimate for the angular part

Let $`P`$ now be any squarefree monic integral unit polynomial of degree $`d\ge1`$ and logarithmic Mahler measure $`H`$. At every $`N\ge C_0d`$, for an absolute $`C_0`$, its root arguments admit an injection into the $`N`$-grid with sum of squared circular distances at most

```math
 C[d\ln(2N)+NH]^{3/2}/N^2. \tag{2}
```
Measuring distances in turns or radians changes only the constant. For a marked irreducible factor at $`N=m`$ this is $`O(h^2\ln(2E)^{3/2}/\sqrt E)`$, since $`d\ln(2m)\ll E\ln(2E)`$ and $`mH\ll E`$. Formula (1) additionally specifies the power fibres. If $`r_i=|\alpha_i|`$ and $`|\zeta_i|=1`$, then $`|\alpha_i-\zeta_i|^2=(r_i-1)^2+r_i|\alpha_i/r_i-\zeta_i|^2`$. Thus the radial sum bounds every complex matching cost from below.

Put $`a_i=\exp(-|\ln r_i|)\alpha_i/r_i`$, $`p_j=\sum_i a_i^j`$ and $`\rho=\exp(-1/N)`$. Expanding the logarithm gives

```math
 \sum_{j\ge1}\rho^j|p_j|^2/j=-\sum_{i,l}\ln|1-\rho a_i\overline{a_l}|.
```
Each diagonal term is at most $`\ln(1/(1-\rho))`$. For distinct indices,

```math
 |1-a_i\overline{a_l}|\ge|\alpha_i-\alpha_l|/[\max(1,r_i)\max(1,r_l)].
```
For radii on opposite sides there is equality. On the same side square and use $`(1-u^2)(1-v^2)\ge0`$ at folded radii $`u,v\le1`$. Also $`|1-\rho z|\ge\sqrt\rho\,|1-z|`$ for $`|z|\le1`$ by squaring. Since $`|\mathop{\mathrm{disc}}P|\ge1`$, the off-diagonal contribution is at most $`2(d-1)H+d(d-1)/(2N)`$. For $`1\le R\le N`$ this proves

```math
 \sum_{j=1}^R |p_j|^2/j\ll d\ln(2N)+dH. \tag{3}
```

Number the grid bins cyclically. Start each argument in its floor bin and move it clockwise to the first unoccupied bin. A final empty bin exists and was empty throughout, so no argument crossed it. Each maximal occupied run of $`l`$ consecutive bins contains exactly $`l`$ original arguments. Its squared matching cost is $`O(l^3/N^2)`$, including a run crossing the origin.

In a dyadic band $`K\le l\lt 2K`$ set $`R=\lfloor N/(32K)\rfloor`$. Taking $`C_0`$ large gives $`R\ge2`$ and $`KR\asymp N`$. Call a run bad if at least $`l/2`$ of its original radii satisfy $`|\ln r_i|>1/(100R)`$. Such a run spends at least $`l/(200R)\gg l^2/N`$ of the full sum $`\sum_i|\ln r_i|=2H`$. Hence $`\sum_{\mathrm{bad}} l^2\ll NH`$ over all sizes, and every bad run has $`l\ll\sqrt{NH}`$.

In turns, the Fejér kernel $`F_R`$ of integral one has multipliers $`(1-|j|/R)_+`$ and is at least $`cR`$ within distance $`1/(8R)`$ by the sine formula. Put the Poisson kernel of radius $`|a_i|`$ at the argument of $`\alpha_i`$ for each root, using a point mass when $`|a_i|=1`$. The resulting measure $`\mu`$ has $`j`$th Fourier coefficient $`p_j`$ up to conjugation. If $`|\ln r_i|\le1/(100R)`$, the Poisson measure gives an absolute positive mass to turns within $`1/(32R)`$ of its center. For $`u=|a_i|\lt 1`$ integrate $`(1-u^2)/[(1-u)^2+2u(1-\cos(2\pi v))]`$ over $`|v|\le1/(32R)`$, using $`1-u\le1/(100R)`$. At least $`l/2`$ roots in a good run have this property. Every original argument is within $`l/N\le1/(16R)`$ of each point in the run, so $`F_R*\mu\ge c_1 lR`$ there. Choose $`C_0`$ large enough that $`c_1lR\ge2d`$. Each such arc contributes $`\gg(l/N)(lR)^2\gg Rl^2`$ to the squared integral below. Disjointness and Parseval imply

```math
 R\sum_{\mathrm{good,\ band}}l^2\ll\int|F_R*\mu-d|^2\le2\sum_{1\le j\lt R}|p_j|^2.
```
Divide by $`R`$ and use (3), giving $`\sum_{\mathrm{good,\ band}}l^2\ll d\ln(2N)+dH`$. Put $`L=d\ln(2N)+NH`$. Every run has $`l\ll\sqrt L`$. The bad-run sum of cubes is $`O(L^{3/2})`$. The good-run sum of cubes is at most $`CL\sum_{K\le C\sqrt L}K=O(L^{3/2})`$, summing over dyadic $`K`$. This proves (2).

At the fixed stride $`q=te`$, apply (2) to the minimal polynomial of $`\beta`$ with $`N=n`$. Its degree is $`d/e`$, its logarithmic Mahler measure is $`(q/e)H=O(1)`$, and $`n\asymp E/e\to\infty`$ as $`h\to0`$ since $`e\le d\ll E/\ln(2+1/h)`$. The powered angular cost is $`O(\ln(2n)^{3/2}/\sqrt n)=o(1)`$. Lifting costs $`e/q^2`$ times this amount, and rounding contributes $`O(d/m^2)=o(h^2/e)`$ since $`de/E^2\to0`$. All original radii are bounded by $`\exp(H)`$. Thus the minimum squared complex cost equals $`\sum_i(r_i-1)^2+o(h^2/e)`$, with the required branch counts for the constructed assignment before rounding. The radial baseline is $`O(H^2/e)`$, since each powered conjugate accounts for $`e`$ equal moduli and $`\sum_i|\ln r_i|=2H`$.

## Comparison of the finite scattering determinant before any infinite-section bound

Fix $`0<\rho\lt 1`$, an integer $`k\ge1`$, and $`n=d+k`$. For a complex vector $`a=(a_i)_{i=1}^d`$ with $`|a_i|\le1`$, set

```math
 f_a(z)=\prod_{i=1}^d(1-\rho\overline{a_i}z),\qquad
 I_{\rho,k}(a)=\ln\det T_k(|f_a|^2).
```
Here $`T_k(w)`$ is the Gram of $`1,z,\ldots,z^{k-1}`$ for the weight $`w`$ and normalized circle measure $`dt/(2\pi)`$. Equation (11) in [the finite scattering identity](how-binary-occupancy-in-one-interval-controls-mahler-measure.md#retaining-the-spectral-cancellation) identifies this log determinant with the integral of the difference between the spectral counts of the Hankel product and its compression.

For two such vectors $`b,c`$, put $`g(t)=\ln|f_b(e^{it})/f_c(e^{it})|`$. Jensen’s formula gives $`\int g=0`$. Set $`U(g)=\inf_{s\in\mathbb R}\{ks+n\int(g-s)_+\}`$. Then

```math
 -2U(-g)\le I_{\rho,k}(b)-I_{\rho,k}(c)\le2U(g),\qquad
 |I_{\rho,k}(b)-I_{\rho,k}(c)|\le n\|g\|_1.                             \tag{4}
```
Writing $`p_j(a)=\sum_i a_i^j`$, Parseval also bounds the absolute difference in (4) by

```math
 n\left(\frac12\sum_{j\ge1}\frac{\rho^{2j}}{j^2}
             |p_j(b)-p_j(c)|^2\right)^{1/2}.                           \tag{5}
```

The difference of the folded power sums is taken before its squared norm.

Let $`J_k:\mathbb C^k\to\mathbb C^n`$ embed the first $`k`$ coefficient coordinates. For $`|u|=1`$, multiplication by $`z`$ modulo $`z^n-u`$ is a unitary cyclic shift $`S_u`$. Multiplication by $`f_a`$ on $`J_k\mathbb C^k`$ has output degree at most $`n-1`$. Thus $`f_a(S_u)J_k`$ is exactly ordinary coefficient convolution, independent of the twist, with Gram $`T_k(|f_a|^2)`$. Because $`f_c`$ is nonzero on the circle,

```math
 f_b(S_u)J_k=(f_b/f_c)(S_u)f_c(S_u)J_k .
```

The $`k`$-dimensional volume on the left is at most the volume of $`f_c(S_u)J_k`$ times the norm of the $`k`$th exterior power of the normal matrix $`(f_b/f_c)(S_u)`$. Its log exterior norm is the sum of the $`k`$ largest $`g(\arg z)`$ over $`z^n=u`$. For every real $`s`$ the sum is at most $`ks+\sum_{z^n=u}(g(\arg z)-s)_+`$. The log Gram determinant is twice the log volume. Averaging $`u`$ over the circle and then minimizing $`s`$ proves the upper inequality in (4). Exchange $`b,c`$ for the lower one. Taking $`s=0`$ gives the absolute bound since $`\int g_+=\int(-g)_+=\|g\|_1/2`$. Expanding the absolutely convergent series of each logarithm proves (5).

## The cost of replacing the folded angles and radii

Set $`b_i=a_i`$ for the folded roots used in (3). Assign an argument $`\phi_i`$ to each original argument $`\theta_i`$, let $`\delta_i\in[0,\pi]`$ be their circular distance in radians, and write $`\zeta_i=e^{i\phi_i}`$. For $`F_r(t)=\ln|1-re^{it}|`$, its derivative has one sign on $`(0,\pi)`$ and the opposite sign on $`(\pi,2\pi)`$. Hence

```math
 \|F'_r\|_1=\frac1\pi\ln\frac{1+r}{1-r},\qquad
 \|\partial_{\ln r}F_r\|_1\le1.
```
For the second bound, $`\partial_{\ln r}F_r=(1-P_r)/2`$, where $`P_r`$ is the positive Poisson kernel of integral one. Translating in $`t`$ and integrating in $`\ln r`$ now give

```math
 |I_{\rho,k}(b)-I_{\rho,k}(\zeta)|
 \le n\left[2H+\frac1\pi\ln\frac{1+\rho}{1-\rho}\sum_i\delta_i\right].    \tag{6}
```

The cost $`2H=\sum_i|\ln|\alpha_i||`$ bounds the change of folded radii to unit radius and can be omitted for comparison with $`c_i=|b_i|\zeta_i`$. When $`H\to0`$, changing these radii costs $`o(d)`$ for $`k=d`$, even if they dominate the squared root-matching distance.

For a squarefree unit polynomial and grid size $`N\ge C_0d`$, the same assignment as (2) gives

```math
 \sum_i\delta_i\ll [d\ln(2N)+NH]/N.                                   \tag{7}
```
Indeed each occupied run of $`l`$ bins contributes at most $`2\pi l^2/N`$. Bad runs already satisfy $`\sum_{\mathrm{bad}}l^2\ll NH`$. In each dyadic band $`K\le l\lt 2K`$, the good runs satisfy $`\sum l^2\ll R^{-1}\sum_{j\le R}|p_j(b)|^2`$, with $`R=\lfloor N/(32K)\rfloor\ge2`$. For each fixed $`j`$, geometric summation gives $`\sum_{K:R\ge j}1/R\ll1/j`$, uniformly through rounding. Sum over bands before applying (3). This proves (7) without a further logarithm for the number of bands. It also proves (2) from the single inequality $`\sum l^3\le(\max l)\sum l^2`$.

At $`\rho=e^{-1/d}`$ and $`k=d`$, (6)–(7) give the finite comparison

```math
 \frac1d |I_{\rho,d}(b)-I_{\rho,d}(\zeta)|
 \ll H+\ln(2d)\,[d\ln(2N)/N+H].                                      \tag{8}
```
If the right side stays bounded, an $`O(d)`$ bound for either integral is equivalent to one for the other, with the additional constant in (8). If it tends to zero, their normalized difference tends to zero. The bound on the right still depends on the comparison grid, degree and Mahler measure.

## An integral grid model with a large cancelled determinant

Even a single Galois orbit on the grid can have an unbounded normalized integral while every power in a growing initial range preserves its degree. Use the [irreducible cyclotomic construction at linear width](a-degree-uniform-count-for-binary-sums-at-every-width-of-a-small-salem-number.md#an-irreducible-cyclotomic-obstruction-at-linear-width). Let $`v=\prod_{y<\ell\le y^{3/2}}\ell`$, over primes, $`d=\varphi(v)`$, and $`P=\Phi_v`$. Mertens’ product theorem gives $`v/d\to 3/2`$. Write $`A_t`$ for the first $`t`$ original power-basis remainder columns modulo $`P`$, with $`G_t=A_t A_t^*`$. Evaluation on the primitive $`v`$th roots sends $`A_v`$ to $`d`$ distinct rows of the full $`v`$-Fourier matrix, whose row Gram is $`vI_d`$. The evaluation matrix on the first $`d`$ powers has squared absolute determinant $`|\mathop{\mathrm{disc}}\Phi_v|`$. Hence the cyclotomic discriminant formula gives

```math
 \ln\det G_v
 =d\ln v-\ln|\mathop{\mathrm{disc}}\Phi_v|
 =d\sum_{\ell\mid v}\frac{\ln\ell}{\ell-1}
 =\big(\tfrac12+o(1)\big)d\ln y .
```

The last asymptotic follows by partial summation from the prime number theorem. Since $`v\lt 2d`$ eventually, $`G_{2d}\succeq G_v`$. The complementary-minor identity in the occupancy note gives $`\det T_d(|P|^2)=\det G_{2d}`$. Equation (12) of that note bounds the damping loss by $`-d^2\ln(e^{-1/d})=d`$, and $`H=0`$. Thus the actual cancelled integral satisfies

```math
 I_{e^{-1/d},d}(\mathop{\mathrm{roots}}\Phi_v)
       \ge\big(\tfrac12+o(1)\big)d\ln y-d\gg d\ln\ln d .              \tag{9}
```
Here $`\ln v\sim y^{3/2}`$ and $`v/d\to3/2`$. No use of the uncancelled trace-energy upper bound is made.

Take $`N`$ any large multiple of $`v\,\mathop{\mathrm{lcm}}(1,\ldots,\lfloor y\rfloor)`$. The roots themselves lie on the $`N`$-grid. For every $`1\le q\le y`$ their $`q`$th powers remain distinct and belong to the $`N/q`$-grid, since every such $`q`$ is coprime to $`v`$. Thus the angular and radial costs and all these stride fitting costs are zero. The grid can also be taken large enough for the bound in (8) to tend to zero. These integral irreducibles are cyclotomic and eventually lose degree when one takes further powers; they do not supply nontorsion power-stable factors or a high-order prime mark at the specified original logarithmic width. The lower bound (9) shows that angular fitting over a growing initial range, even with Galois invariance and separation on the order grid, leaves an arithmetic problem for the selected grid subset.

## The exact grid quantity as singular distortion

For distinct assigned grid nodes $`\zeta_i`$, set $`P_J(T)=\prod_i(T-\zeta_i)`$ and form the square Vandermonde matrix $`V=(\zeta_i^j)_{1\le i\le d,\ 0\le j\lt d}`$. Write $`U=\mathop{\mathrm{diag}}(\zeta_i^d)`$ and $`X=V^{-1}UV`$. The second block of $`d`$ evaluation columns is $`UV`$. Therefore the first $`2d`$ remainders in the $`P_J`$ power basis are the columns of $`[I\ \ X]`$. Complementary minors give

```math
 \ln\det T_d(|P_J|^2)=\ln\det(I+XX^*)=
 d\ln2+\sum_{i=1}^d\ln\cosh\big(\ln\sigma_i(X)\big).                  \tag{10}
```
Indeed $`|\det X|=1`$, so $`\sum_i\ln\sigma_i(X)=0`$, and $`\ln(1+s^2)=\ln2+\ln s+\ln\cosh(\ln s)`$. The finite Schur sum and pointwise radial comparison in (12) of the occupancy note hold at arbitrary complex nodes on the circle, so $`\ln\det T_d(|P_J|^2)-I_{e^{-1/d},d}(\zeta)`$ lies in $`[0,d]`$. By $`|u|-\ln2\le\ln\cosh u\le|u|`$, the grid integral is $`O(d)`$ exactly when $`\sum_i|\ln\sigma_i(X)|=O(d)`$, with absolute additive constants after division by $`d`$. This identity describes an explicit finite Fourier matrix for the model. A uniform bound on its singular distortion for grid subsets attached to nontorsion power-stable units remains unproved.
