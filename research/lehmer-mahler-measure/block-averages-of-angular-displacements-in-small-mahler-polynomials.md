# Block averages of angular displacements in small Mahler polynomials

Use circle angles in turns, with $`e(x)=\exp(2\pi i x)`$. Let the roots of a monic degree-$`q`$ polynomial $`G`$ be listed, after a common rotation, as
```math
             z_j=e^{u_j/q}e((j+v_j)/q),\qquad
             |v_j|,|u_j|\le A,\qquad 0\le j\lt q .
```
No separation is assumed. Let $`w_j=L^{-1}\sum_{k=0}^{L-1}v_{j+k}`$ with cyclic indexing and $`1\le L\le q`$. If these block averages lie in an interval of length $`2b`$, then, with normalized circle measure,
```math
      \|G\|_{L^p}\le C_A(2L)^{C_A}\cos(\pi p b)^{-1/p}
                    \qquad (p>0,\; p b<1/2).                         \tag{1}
```
The half-unit threshold in (1) for $`p=1`$ cannot be increased, even for real reciprocal root configurations and a fixed bound on individual displacements.

For a Salem polynomial, use for $`G`$ the product over its compact conjugates and take $`u_j=0`$. If its house is bounded and $`b<1/2`$, (1) gives an integral bounded-correlation certificate in the **native degree** with cost polynomial in $`L`$ for fixed $`A,b`$. This uses the average displacements of consecutive sites. Individual values can exceed half a mesh and can vary irregularly; they need no uniform bound in Fourier coefficient length. The estimate is related to Avdonin's mean perturbation condition and to finite-circle perturbation estimates. [Marzo and Seip, *The Kadets 1/4 theorem for polynomials*](https://www.mscand.dk/article/download/15100/13095) · [Wiener displacement criterion](wiener-interpolation-on-perturbed-root-grids-and-one-step-salem-padding.md).

## A harmonic upper bound for the product

Represent $`v`$ by the function with value $`v_j`$ on the cell of length $`1/q`$ centered at $`j/q`$. Write $`\rho=e^{-1/q}`$ and use the conjugate Poisson kernel
```math
 Q_\rho(t)=\frac{2\rho\sin(2\pi t)}{1-2\rho\cos(2\pi t)+\rho^2}.
```
Convolution is with respect to normalized measure. Uniformly in $`q,x`$,
```math
               \log|G(e(x))|\le C_A-\pi(Q_\rho*v)(x).                \tag{2}
```
We can assume $`q>8(A+3)`$, since smaller degrees are bounded in terms of $`A`$. Remove the bounded set $`J`$ of labels at cyclic distance at most $`2A+3`$ from $`qx`$. On the remaining original equally spaced sites, the product of the distances to $`e(x)`$ is at most $`C_A q^{|J|}`$. Indeed the full reference product is $`|e(qx)-1|`$, and its ratio to the nearest factor is at most $`q`$, including its limiting value. All other removed reference distances are at least $`c/q`$. Each of the perturbed factors with label in $`J`$ is at most $`C_A/q`$, so these sites and the remaining reference product cost only a constant in the upper bound.

For a remaining site whose cyclic distance from $`qx`$ is $`k`$, the logarithm of its perturbed chord divided by its reference chord equals
```math
            -\frac{\pi v_j}{q}\cot\!\big(\pi(x-j/q)\big)
                    +\frac{u_j}{2q}+O_A(k^{-2}).
```
For the angular part, twice differentiating the log sine on the relevant segment bounds the Taylor remainder by $`O_A(k^{-2})`$. For the radial part, use
```math
 |e(x)-e^{u/q}e(y)|^2=e^{u/q}
          \left(|e(x)-e(y)|^2+2\cosh(u/q)-2\right).
```
Summing the radial and remainder terms costs $`O_A(1)`$. Replacing the cotangent divided by $`q`$ with the integral of $`Q_\rho(x-y)`$ on the $`j`$-th cell costs $`O(k^{-2})`$. In fact its difference from the conjugate Poisson kernel at the center divided by $`q`$ is $`O(k^{-3})`$, by the kernel formula, and the derivative on the cell is $`O(q^2/k^2)`$. The integrals on the removed cells are individually bounded since $`\|Q_\rho\|_\infty=O(q)`$. This proves (2).

Represent the moving averages $`w_j`$ on the same cells and put $`d=v-w`$. On an interval of length $`t\le1/2`$ the integral of $`d`$ is bounded in absolute value by $`C A\min(t,L/q)`$. To see the second bound, compare the integral of $`v`$ on the interval and on each of its translates by $`k/q`$, then average. The first bound is pointwise. Since
```math
             |Q'_\rho(t)|\ll(q^{-2}+t^2)^{-1}\qquad (|t|\le1/2),
```
integration by parts on the two half-circles gives $`\|Q_\rho*d\|_\infty\ll A(1+\log(2L))`$. The endpoint kernel vanishes at $`1/2`$, and the integral is bounded by splitting at $`1/q`$ and $`L/q`$.

Subtract a constant from $`w`$ so $`|w|\le b`$; convolution against $`Q_\rho`$ kills constants. Take the analytic Schwarz integral with boundary real part $`w`$ and imaginary part equal to zero at the disk center. At radius $`\rho`$ its imaginary part is $`Q_\rho*w`$ and its real part has absolute value at most $`b`$. If this analytic function is $`F`$, the real part of $`\exp(i\pi p F)`$ is at least $`\cos(\pi p b)\exp(-\pi p\,\mathop{\mathrm{Im}}F)`$. Its circular mean is its center value's real part, at most one. Integration of (2) proves (1).

## Integral coefficients and the native certificate

Let $`P`$ be monic integral, without zero or root-of-unity roots. Suppose its roots consist of the indicated $`q`$ sites and at most $`k`$ further sites. Then $`\|P\|_p\le 2^k M(P)\|G\|_p`$ on the circle. For $`1<p\le2`$ put $`p'=p/(p-1)`$. Hausdorff–Young bounds the coefficient $`\ell^{p'}`$ norm by $`\|P\|_p`$. Every nonzero integer coefficient has magnitude at least one. Consequently
```math
       B(P)=\frac{\ell(PP^\dagger)}{\|P\|_2^2}
          \le\ell(P)\le\|P\|_p^{p'},\qquad
       h=\log M(P)\ge\frac1{64\|P\|_p^{2p'}} .                        \tag{3}
```
Here $`P^\dagger(X)=\overline{P(1/\bar X)}`$ and $`\ell`$ denotes coefficient length. The last inequality is the coefficient-ratio estimate at a nonzero coefficient. In particular, at bounded total measure with fixed $`A,k,b<1/2`$, (1)–(3) give $`h\gg_{A,k,b}(2L)^{-C_{A,k,b}}`$. This treats mixed reciprocal signatures under the stated radial grid hypothesis. For a Salem polynomial the two real roots are the extra sites, and all the radial coordinates of the compact grid are zero. [Coefficient-ratio estimate](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

For example, suppose $`|v_j|\le1/2+\eta`$ on a sequence of Salem polynomials of bounded measure, with $`\eta\to0`$. For each fixed $`0<\varepsilon<1/2`$, any sequence also having $`h\to0`$ must contain a string of consecutive sites all with $`v_j>1/2-\varepsilon`$ and another all with $`v_j<-1/2+\varepsilon`$. Both lengths are at least a constant depending only on $`\varepsilon`$ times
```math
           \min\!\left(\frac1{\eta},
                \frac{\log(1/h)}{\log(2+\log(1/h))}\right)
```
eventually, with the first entry omitted for $`\eta=0`$. Indeed, if a positive string of length $`L`$ fails, every such block has a sample at most $`1/2-\varepsilon`$. Its mean is at most $`1/2+\eta-(\varepsilon+\eta)/L`$. The minimum mean is at least $`-1/2-\eta`$, so $`2b\le1-\varepsilon/(2L)`$ whenever $`\eta L\le\varepsilon/4`$. Choose $`p=1+\varepsilon/(4L)`$ in (1) and (3). Then $`p'\ll L/\varepsilon`$ and the cosine margin is $`\gg\varepsilon/L`$. It follows that $`\log(1/h)\ll(L/\varepsilon)\log(2L/\varepsilon)`$. A sufficiently small constant multiple of the displayed minimum contradicts this estimate. These lengths are less than $`q`$ eventually by the degree lower bound for nontorsion units. The negative string follows by changing signs. The statement gives information beyond the one-site distribution of residues of compact angles on a grid. [Powered angular equidistribution and sampling](compact-fourier-sampling-and-powered-angular-discrepancy-for-salem-numbers.md).

If a bounded number of arbitrary complex sites were used to fill the grid, there is still a qualitative uniform gap for fixed $`L,A,k,b<1/2`$. Here is the bounded-degree filter argument needed when $`p`$ is less than two. Let a monic fixed-degree-bounded filler $`R_j`$ satisfy $`\|R_jP_j\|_p\le C`$ for fixed $`1<p\le2`$. Reflect the zeros in the disk and normalize the outer factor at zero. Since the original $`R_j`$ was monic its Mahler measure is at least one, so the bound persists. The coefficients of the normalized filters are bounded, with constant term one. Apply the integral discrepancy extraction for bounded-degree filters with the following changes.

* Hausdorff–Young bounds the $`\ell^{p'}`$ norms of the filtered coefficients. On each agreement interval the old profiles are polynomials of bounded degree on fixed residue classes. A polynomial with $`\ell^{p'}`$ norm at most $`C`$ on $`m`$ consecutive sites of one class is $`O(Cm^{-1/p'})`$ at a fixed number of places past the interval. This follows by rescaling to the unit interval and equivalence of norms on the fixed polynomial space.
* At the first discrepancy of index $`M_j`$, the translated output tail is the analytic Fourier projection of $`e(-M_j x)R_j(e(x))P_j(e(x))`$. The Riesz projection is bounded on $`L^p`$ for $`1<p<\infty`$. Weak compactness therefore places its coefficientwise limit $`Rf`$ in $`H^p`$, where $`f`$ is the new integral profile and $`R`$ is the limiting normalized filter. The vanishing old coefficients at fixed offsets justify this identification. Division by the nonzero polynomial $`R`$ gives bounded characteristic, so Cantor's integral-series theorem gives rationality. Boundary poles of a rational $`H^p`$ function are impossible for $`p>1`$. The polynomial-growth and Kronecker argument of the linked proof now puts the denominator of $`f`$ in the same fixed cyclotomic multiplier.
* Each separate new start costs at least one in the bounded sum of the $`p'`$-th powers of the original output coefficients in the limit. Hence only boundedly many profiles occur. The rest of the finite-profile proof gives bounded coefficient length after multiplication of $`P_j`$ by that fixed cyclotomic multiplier. This yields the gap, even if the original polynomial has arbitrary cyclotomic factors.

This argument with fillers is qualitative. The estimates in (3) apply to the integer polynomial when the grid is used without fillers. [Full integral profile proof](bounded-degree-filters-of-bounded-energy-force-a-mahler-gap.md) · [Cantor's rationality theorem](https://www.ias.edu/sites/default/files/Cantor%20-%20Power%20series%20with%20integral%20coefficients.pdf).

For sharpness of (1) at $`p=1`$, take $`q`$ even and displace the regular grid of half-integer labels by minus half a grid step on one semicircle and plus half a step on the other, choosing the orientations to omit $`1`$ and repeat $`-1`$. The resulting product is $`(X^q-1)(X+1)/(X-1)`$. Its circle $`L^1`$ norm grows at least as $`c\log q`$, by integrating $`|\sin(q\theta/2)|/|\theta|`$ over $`1/q\le|\theta|\le1`$. Here $`L=1`$ and $`b=1/2`$. The finite cyclic sampling criterion gives a separate argument at this threshold for Salem polynomials interlacing a regular grid, without requiring bounded circle $`L^1`$ norm. [Finite cyclic criterion](finite-cyclic-coefficient-norms-and-regular-interlacing-for-salem-polynomials.md).
