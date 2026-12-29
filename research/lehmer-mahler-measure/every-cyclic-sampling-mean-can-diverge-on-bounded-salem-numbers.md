# Every cyclic sampling mean can diverge on bounded Salem numbers

There are irreducible Salem polynomials $`S_j`$ of degrees $`d_j\to\infty`$ with $`M(S_j)<(1+\sqrt5)/2`$ for which, uniformly over **every** integer $`q\ge1`$,
```math
 \frac1q\sum_{z^q=1}|S_j(z)|\ \asymp\ \frac{d_j}{q}+\log(2d_j).
 \tag{1}
```
The constants are absolute for this sequence. On every rotation of every grid of order $`q\ge d_j^{1/2+\epsilon}`$ the mean is at least $`c_\epsilon\log d_j`$, for fixed $`0<\epsilon<1/2`$ and sufficiently large $`j`$. Each $`S_j`$ divides a polynomial of degree $`d_j+O(1)`$ having just eight coefficients, all equal to $`\pm1`$. Thus a global sparse relation may coexist with divergent sampling means at every period. The measures here approach the golden ratio from below. The behavior of all small-measure Salem polynomials approaching one remains open. [Finite cyclic coefficient norms](finite-cyclic-coefficient-norms-and-regular-interlacing-for-salem-polynomials.md) · [Relations on one arc](a-linear-degree-multiple-from-the-roots-on-one-short-arc.md).

## The Salem polynomials

Let $`F_0=0,F_1=1`$ be the Fibonacci numbers. Take positive multiples $`j`$ of six and put
```math
 a=F_j,\qquad N=F_{j+1}+32,\qquad g=X^2-X-1,\qquad f=X^a g+1 .
```
For a real polynomial $`h`$ with nonzero constant term write $`h^*(X)=X^{\deg h}h(1/X)`$. Our eight-term polynomial is
```math
 D=X^Nf-f^*=X^{N+a}g+X^N-g^*-X^{a+2}.
 \tag{2}
```
This uses the classical Salem construction with a varying Pisot seed. We give the root count because simplicity of all cyclotomic roots is needed for the upper bound. [Smyth, *Seventy years of Salem numbers*, section 3](https://www.maths.ed.ac.uk/~chris/papers/Salem_survey290115.pdf).

On the unit circle $`|g(e^{i\theta})|^2=1+4\sin^2\theta`$. By Rouché $`X^ag+t`$ has one root outside the circle for $`0\le t<1`$, since $`g`$ has exactly one there. Passing to $`t=1`$ leaves at most one. The only circle root of $`f`$ is $`1`$, because $`a`$ is even and $`f(-1)=2`$. It is simple since $`f'(1)=1-a`$. There is a real root greater than one for large $`j`$, by the negative derivative at one and monicity. Set $`f_0=f/(X-1)`$. The map $`z\mapsto z^N f_0(z)/f_0^*(z)`$ has no circle poles and has winding number $`N+\deg f_0-2`$. A continuous argument takes each given value modulo $`2\pi`$ at least this many distinct times. Thus $`D/(X-1)=X^Nf_0+f_0^*`$ has at least $`\deg D-3`$ distinct circle roots. Its value at one is $`2f'(1)\ne0`$.

Write $`\varphi=(1+\sqrt5)/2`$. Near $`\varphi`$ the functions $`D(X)/X^{N+a}`$ converge locally uniformly to $`g(X)`$. The simple real root $`\lambda_j`$ converging to $`\varphi`$ lies below it for large $`j`$, since $`D(\varphi)=\varphi^N-g^*(\varphi)-\varphi^{a+2}>0`$ and the limiting polynomial changes from negative to positive. Antireciprocity supplies $`\lambda_j^{-1}`$. Counting degrees now proves that all remaining roots of $`D`$ are simple and on the circle. Any irreducible factor without the exterior root has roots of modulus at most one and is cyclotomic by Kronecker, since the constant term of $`D`$ is a unit. The minimal polynomial $`S_j`$ of $`\lambda_j`$ therefore contains the inverse root. It cannot be quadratic for large $`j`$, because $`\lambda_j+\lambda_j^{-1}\to\sqrt5`$, which is not an integer. This proves that $`S_j`$ is Salem. Put $`C_j=D/S_j`$.

## A fixed finite set of cyclotomic roots

We show that the degree of $`C_j`$ stays bounded despite the two increasing exponents. Consider the Laurent polynomial
```math
 \mathcal{D}(z,U,V)=U(Vg(z)+1)-g^*(z)-Vz^2 .
 \tag{3}
```
It is irreducible over the complex Laurent polynomial ring. The coefficient $`Vg+1`$ is irreducible there, and it cannot divide the constant-in-$`U`$ coefficient since $`gg^*-z^2`$ is not the zero polynomial. Gauss's lemma and linearity in $`U`$ prove the assertion. Its zero set therefore contains no translate of a two-dimensional subtorus. Such a translate is itself an irreducible hypersurface defined by a binomial.

For a root of unity $`\zeta`$ with $`D(\zeta)=0`$, partition the eight summands into minimal vanishing subsums. By Mann's theorem, within each part the ratios of the root-of-unity monomials have order dividing $`210=2\cdot3\cdot5\cdot7`$. Thus $`l=\mathop{\mathrm{ord}}(\zeta^{210})`$ divides $`c+xN+ya`$ for each within-part difference $`(c,x,y)`$ of the three-dimensional exponent vectors in (3). These differences span a rational space of dimension at least two. Otherwise the identity component of their common kernel has dimension at least two, and translating it by $`(\zeta,\zeta^N,\zeta^a)`$ preserves vanishing of every part. [Mann, *On linear relations between roots of unity*, Theorem 1](https://doi.org/10.1112/S0025579300005210).

Choose two linearly independent differences. Each has $`|c|\le2`$ and $`|x|,|y|\le1`$. If their last two coordinate pairs are dependent, an integral linear combination eliminates both $`N,a`$ and leaves a fixed nonzero integer divisible by $`l`$. Otherwise let $`\Delta`$ be the determinant of those pairs and let $`(N_0,a_0)`$ be the common rational zero of the two affine forms. Cramer's rule gives $`|N_0|,|a_0|\le4`$ and
```math
 \Delta(N-N_0)\equiv\Delta(a-a_0)\equiv0\pmod l .
```
Put $`\mathcal{Q}(u,v)=u^2-uv-v^2`$. Cassini's identity gives $`\mathcal{Q}(N-32,a)=1`$ since $`j`$ is even. Homogeneity and the congruences imply that $`l`$ divides the integer $`\Delta^2(\mathcal{Q}(N_0-32,a_0)-1)`$. This integer is nonzero since $`\mathcal{Q}(N_0-32,a_0)\ge28^2-36\cdot4-16>1`$. There are finitely many choices for the two differences. This bounds $`l`$ and hence $`\mathop{\mathrm{ord}}(\zeta)`$, uniformly in $`j`$.

Consequently every $`C_j`$ has simple roots in one fixed finite set $`\mathcal Z`$ and $`d_j=N+a+2-O(1)`$. As $`F_j,F_{j+1}\equiv0,1\pmod4`$ when $`6\mid j`$, we have $`a\equiv0`$ and $`N\equiv1\pmod4`$. Evaluating (2) gives $`D(i)=0`$, so both $`1`$ and $`i`$ are roots of $`C_j`$. In particular,
```math
 |S_j(1)|=\left|\frac{2(1-a)}{C_j'(1)}\right|\asymp d_j .
 \tag{4}
```
This also distinguishes infinitely many measures since the degree of their minimal polynomials tends to infinity.

## Harmonic sums near the fourth root of unity

Write $`e(t)=\exp(2\pi i t)`$, $`x=N/q`$ and $`y=a/q`$. On a grid $`\mathcal G`$ with any rotation choose $`z_0`$ immediately before or at $`i`$ in positive angular order. Write $`z_k=z_0 e(k/q)`$. For $`1\le k\le q/8`$ set $`U_k=z_k^N`$ and $`V_k=z_k^a`$. Equation (2) gives
```math
 D(z_k)=B_k+O(k/q),\qquad
 B_k=g(i)U_kV_k+U_k-g^*(i)-i^2V_k .
 \tag{5}
```
The four frequencies are $`0,x,y,x+y`$. The magnitudes of their coefficients, in this order, are $`\sqrt5,1,1,\sqrt5`$ independently of the grid rotation and of the start of any block. The common upper bound $`|C_j(z_k)|\ll k/q`$ follows by removing its root $`i`$ and bounding the remaining finite product. Even at a different zero of $`C_j`$, the inequality $`|D(z_k)|\ll(k/q)|S_j(z_k)|`$ applies. Hence
```math
 \frac1q\sum_{z\in\mathcal G} |S_j(z)|
      \ \gg\ \sum_{1\le k\le q/8}\frac{|B_k|}{k}-O(1).
 \tag{6}
```

Suppose at most one of $`\|x\|,\|y\|,\|x+y\|,\|x-y\|`$ is below $`\eta\le1/4`$, with distance to the nearest integer denoted by $`\|\cdot\|`$. Group the four frequencies connected by the potentially small difference. Intergroup inner products averaged over $`H`$ consecutive indices cost $`O(1/(H\eta))`$ by the geometric series. If $`x`$ or $`y`$ is exceptional, both doubletons have one coefficient of each magnitude and hence pointwise absolute value at least $`\sqrt5-1`$. In the two diagonal cases the two unpaired singletons give total squared mass at least two. With no exception the diagonal sum is twelve. Therefore on every block of length $`H\ge C_0/\eta`$ the average of $`|B_k|^2`$ is at least one. Boundedness of $`B_k`$ gives an absolute positive lower bound for the mean of $`|B_k|`$. Summing disjoint dyadic blocks in (6) gives
```math
 \frac1q\sum_{z\in\mathcal G}|S_j(z)|
       \ \ge\ c_1\log(2+q\eta)-C_1 .
 \tag{7}
```

For $`q\le10d_j`$ and $`q\ge d_j^{1/2+\epsilon}`$ one can use $`\eta=c_2q/d_j`$ for an absolute sufficiently small $`c_2`$. Indeed, if two linearly independent forms among $`x,y,x+y,x-y`$ were within $`\eta`$ of integers, there would be integers $`p,r`$ and $`m\in\{1,2\}`$ with $`|mx-p|+|my-r|\le4\eta`$. Since $`y\gg1`$ in this range and $`y>0`$, reducing $`c_2`$ ensures $`r\ne0`$. Also $`|r|\ll d_j/q`$. The bound $`|N-\varphi a|\le33`$ gives
```math
 |p-\varphi r|\ll\eta+1/q,\qquad
 |p-\varphi r|\gg 1/(1+|r|)\gg q/d_j .
```
The second inequality follows by taking the nonzero integral quadratic norm of $`p-\varphi r`$ when the first expression is bounded. These bounds contradict each other for sufficiently small $`c_2`$ and large $`j`$ since $`q^2/d_j\to\infty`$. Thus (7) gives $`\gg_\epsilon\log d_j`$. For $`q>10d_j`$, every one of the four distances is $`\gg d_j/q`$ since $`N/a\to\varphi`$, and (7) again gives $`\gg\log d_j`$. These arguments prove the rotated-grid assertion. On the unrotated grid (4) also gives $`\gg d_j/q`$ at every order. Taking $`\epsilon=1/6`$ handles $`q\ge d_j^{2/3}`$, while the single value (4) dominates $`\log d_j`$ throughout the remaining range.

Finally $`|D(z)|\le8`$ on the circle and $`\sup|D'(z)|\ll d_j`$ there by (2). The roots of $`C_j`$ are simple with uniformly positive separation. In a fixed small arc about each such root, division by the other linear factors costs a bounded constant. Subtracting the zero value of $`D`$ also bounds the remaining divided difference by $`O(d_j)`$. Thus
```math
 |S_j(z)|\ll\min\bigl(d_j,1/\mathop{\mathrm{dist}}(z,\mathcal Z)\bigr)
 \qquad (|z|=1)
```
with the inverse-distance term understood as infinite on $`\mathcal Z`$. For each of the finitely many possible centers, the closest grid point contributes at most $`O(d_j/q)`$. Summing over the others costs $`O(1+\log d_j)`$ by comparison to $`\min(d_j/q,1/k)`$ at their ordered distances, including when $`q>d_j`$. This proves the upper bound of (1) even under rotation.

## Divergence on every fixed arc

There is a single Salem sequence $`\lambda\to\varphi`$ from below for which, for every fixed nonempty open arc $`I`$ and every fixed $`0<\epsilon<1/2`$, all rotated grids of order $`q\ge d^{1/2+\epsilon}`$ satisfy
```math
 \frac1q\sum_{\substack{z\in\mathcal G\\z\in I}}|S(z)|
          \gg_{I,\epsilon}\log d .
 \tag{8}
```
The same eight-term relations (2) still apply. In this sequence the cyclotomic cofactor has only a fixed number of terms even as its degree tends to infinity.

To construct it, replace the shift $`32`$ by any fixed multiple $`M\ge32`$ of four. The torsion proof applies verbatim, with constants now allowed to depend on $`M`$. Let $`L_M`$ be a common multiple of the possible torsion orders, $`2(M+2)`$ and four. The Fibonacci recurrence is invertible modulo $`L_M`$, so the pair $`(F_j,F_{j+1})`$ returns to $`(0,1)`$ for arbitrarily large multiples of six. At these indices the specialization of (2) at every potential torsion root agrees with its specialization at $`a=0,N=M+1`$, namely
```math
 C=(X-1)(X^{M+2}+1) .
```
Conversely every root of $`C`$ has order dividing $`2(M+2)`$ and hence is a root of (2). Simplicity therefore gives **exactly** this cofactor. The Salem polynomial has degree $`d=F_{j+2}-1`$. Let $`M`$ tend to infinity through the indicated multiples, choosing each such $`j`$ so large that $`M\le\log d`$ and $`\lambda\to\varphi`$ from below. The root count and the convergence estimate above allow this choice for every fixed $`M`$.

Choose a closed subarc $`I_0`$ in the interior of $`I`$ of positive length disjoint from $`1,-1`$. It contains $`\gg_I M`$ distinct roots $`\xi`$ of $`X^{M+2}+1`$. At each such point the coefficients in (5), with $`i`$ replaced by $`\xi`$, have magnitudes $`|g(\xi)|,1,1,|g(\xi)|`$. The common larger magnitude is bounded away from one on $`I_0`$. Consequently the same grouped block estimate holds with constants depending only on $`I_0`$. The error $`O(k/q)`$ in (5) remains absolute. The cofactor bound is now $`|C(z_k)|\ll Mk/q`$, since $`|\xi^{M+2}-z_k^{M+2}|\le(M+2)|\xi-z_k|`$. About each $`\xi`$, use blocks of indices starting just after the grid point immediately before or at $`\xi`$, with index at most $`q/(10(M+2))`$. These collections are disjoint and eventually stay inside $`I`$. The lower bound on their combined mass is
```math
 \gg_I \log(2+q\eta/M)-O_I(1).
```
For $`q\le10d`$ the preceding separation proof uses $`|N-\varphi a|\le M+1`$, hence the same $`\eta=c_2q/d`$ works when $`q^2/(Md)\to\infty`$. For $`q>10d`$ take $`\eta\asymp d/q`$ as before. In both cases $`q\eta/M\gg_\epsilon d^{c_\epsilon}`$ for $`q\ge d^{1/2+\epsilon}`$ since $`M\le\log d`$. This proves (8). In particular choosing the sampled arc after a fixed finite open cover has been specified cannot restore bounded means in this family.

The [exact verifier](verify_cyclic_salem_sampling_obstruction.gp) factors six specializations and checks the Cassini witnesses and returned cofactor identities.

## Below the plastic number on the native grid

In the smaller range below the plastic number, the native period can already fail under **every rotation**. Let $`f=X^3-X-1`$, let $`N\equiv10\pmod{360}`$ be positive, and put $`S_N=(X^N f-f^*)/(X^3-1)`$. These are irreducible Salem polynomials of degree $`N`$ with measures tending to the plastic number from below. Indeed the possible additional torsion orders of $`(X^Nf-f^*)/(X-1)`$ are $`2,3,5,8,12,18,30`$, all dividing 360. Their occurrence agrees exactly with the case $`N=10`$, whose factor after removing $`X^3-1`$ is Lehmer's polynomial. The circle roots are simple by the same winding count, since this fixed Pisot seed has one exterior root and no circle roots. [Coxeter factorization and Salem limit, with references](sublinear-prime-cycles-with-exponential-scalar-moduli-for-coxeter-polynomials.md).

For every fixed integer $`s`$, let $`q=N+s>0`$ and let $`|w|=1`$ specify the rotation. Then, uniformly in $`w`$,
```math
 \frac1q\sum_{z^q=w}|S_N(z)|
 \ \asymp_s\ 1+\left(\max_{\xi^3=1}|w-\xi^q|\right)\log N .
 \tag{9}
```
In particular, when $`s\not\equiv2\pmod3`$ this is $`\asymp_s\log N`$ for every rotation. This includes the native period $`N-2`$. When $`s\equiv2\pmod3`$ the unrotated grid has bounded mean, and (9) quantifies the permissible rotations.

At each grid point the numerator agrees with $`V_w(z)=wz^{-s}f(z)-f^*(z)`$. The latter Laurent polynomial has degree width bounded in terms of $`s`$ alone. Its value at $`\xi^3=1`$ has magnitude $`|f(\xi)|\,|w-\xi^q|`$ since $`f^*(\xi)=\xi^Nf(\xi)`$. Each $`|f(\xi)|`$ is one. Uniform boundedness of the derivative of $`V_w`$ gives $`|V_w(z)-V_w(\xi)|\ll_s|z-\xi|`$. Around each of the three possible poles, omit its closest sample, whose contribution is $`O(1)`$ by the derivative bound $`O(N)`$ for the original numerator. Dividing the remaining samples by $`|z^3-1|\asymp |z-\xi|`$ gives the upper bound in (9) by the harmonic sum. Keeping a short arc about a maximizing $`\xi`$ likewise gives a lower bound $`\gg |w-\xi^q|\log N-O_s(1)`$, by the reverse triangle inequality. For a uniform positive baseline, $`V_w`$ never vanishes identically, as $`f`$ and $`f^*`$ are not monomial associates. Thus the continuous mean square of $`V_w`$ has a strictly positive minimum as $`w`$ varies on the circle. The discrete mean square agrees exactly for all sufficiently large $`q`$ by the bounded Fourier width. Since $`|V_w|\le6`$ and $`|z^3-1|\le2`$, the discrete mean of $`|S_N|`$ is bounded below uniformly. This proves (9).
