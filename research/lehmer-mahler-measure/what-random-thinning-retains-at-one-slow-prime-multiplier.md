# What random thinning retains at one slow prime multiplier

Put $`n=\lceil\log_2 p\rceil`$ and let $`x\in\mathbb F_p^\times`$ have order greater than $`\sqrt p`$. For a set $`J\subseteq[0,n)`$ of integer sites, write $`u_x(J)`$ for the collision probability of independent fair binary words on those sites and $`E_x(J)=-\ln u_x(J)`$. Let $`E=E_x([0,n))`$ and $`h=E/n`$. We study sequences of marks with $`h\to0`$. Subexponential full support implies this hypothesis.

Take a marked nontorsion unit $`\alpha`$ from the original-width inverse theorem as specified below, and let $`P`$ be its monic irreducible polynomial. Set $`d=\deg P`$, $`H=\ln M(P)`$ and $`\Delta=d\ln d-\ln|\mathop{\mathrm{disc}}P|`$. Retain each site independently with probability $`0<\theta\le1`$, and reveal the mask $`J`$. Define
```math
 V_\theta=nH+\frac d2\ln\frac{\theta n}{d},\qquad
 \epsilon(h)=\exp[-c\exp(c'/h)] .
```
Here and below the constants in the lifting error are absolute. At every such prime the following estimates hold along the indicated sequences.

* If $`\theta/\max(H,d/n,\epsilon(h))\to\infty`$, then $`-\ln\mathbb E_Ju_x(J)\ge(1-o(1))V_\theta`$. For each fixed $`\eta>0`$ the probability that $`E_x(J)<(1-\eta)V_\theta`$ is at most $`e^{-\eta V_\theta/2}`$ eventually. This bound is independent of the discriminant.
* If $`\theta/\max(H,d/n)\to\infty`$ and $`\max(\Delta,0)=o(V_\theta)`$, then
```math
 \Pr_J\!\left\{|E_x(J)-V_\theta|>\eta V_\theta\right\}
          \le 2e^{-\eta V_\theta/2}                                    \tag{1}
```
for each fixed $`\eta>0`$ eventually. In this regime one public sequence of priorities also gives $`E_x(J)=(1+o(1))V_\theta`$ simultaneously on every eligible sequence of widths, primes, marks and densities. The priorities can be chosen before any of these parameters.
* Fix $`0<\theta\le1`$. If a thinning loses a fixed fraction $`\delta>0`$ of the original collision entropy with probability bounded away from zero, then on that sequence
```math
       \Delta\ge(2\delta-o(1))E,\qquad
       d\ge(2\delta-o(1))E/\ln n .                                     \tag{2}
```
In particular a discriminant satisfying $`\max(\Delta,0)=o(E)`$ forces retention of $`(1-o(1))E`$ with probability tending to one. Asymptotic smallness of $`h`$ is conditional on the existence of small-measure units. The estimates count collisions of the retained powers at the original multiplier itself.

## The same marked factor on every mask

Use the full monic unit plateau polynomial $`D`$, with $`D(x)=0`$, from the all-mask inverse. Choose a monic irreducible factor $`P\mid D`$ **with $`P(x)=0`$**. It is nontorsion at the stated order by the degree bound. Write $`u_D(J),u_P(J)`$ for the native returns modulo those respective integral polynomials. For every mask, including one chosen after the mark,
```math
 u_P(J)\le u_x(J)\le \exp(C E\epsilon(h))u_D(J)
                  \le\exp(C E\epsilon(h))u_P(J).                        \tag{3}
```
The first inequality follows from reduction of a native equality at the specified $`x`$ and requires the marking. The last follows solely from divisibility. The middle inequality is the all-mask comparison, since $`\deg D\ll E`$. Moreover $`H\ll h`$ and $`d\ll E/\ln(2+1/h)`$. These estimates allow the prime, its marked factor and the field degree to vary. [All-mask transfer for the full polynomial](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial)

## A finite upper bound from all complete power bases

Let $`a_i\in\mathbb Z^d`$ be the coordinates of $`\alpha^i`$ in the integral power basis of $`\mathbb Z[\alpha]`$. Put $`G_J=\sum_{i\in J}a_i a_i^{\mathsf T}`$ and $`G=G_{[0,n)}`$. For $`n\ge d`$ let $`b=\lfloor n/d\rfloor`$. Each of the first $`b`$ consecutive disjoint blocks of $`d`$ columns is a unimodular basis, since multiplication by the unit $`\alpha`$ preserves its power order. Choose one such block uniformly, independently of the word, and add uniform noise on its centered fundamental parallelepiped to the native integer endpoint $`X_J`$. Conditional on the block the differential entropy of the result equals the discrete Shannon entropy of $`X_J`$: distinct lattice translates of its unit-volume cell have disjoint interiors. Mixing the block can only increase differential entropy. The added noise is centered and its covariance is at most $`G/(12b)`$ in positive semidefinite order. Thus the maximum differential entropy at fixed covariance gives
```math
 \exp(2E_x(J))\le\exp(2E_P(J))
     \le (2\pi \mathrm{e})^d\det\!\left(G_J/4+G/(12b)\right).
```
Here $`E_P(J)=-\ln u_P(J)`$ is at most the native Shannon entropy. The determinant is affine in each inclusion variable separately since each update has rank one. Independence replaces every variable by its mean, giving
```math
 \mathbb E_J \exp(2E_P(J))\le (2\pi \mathrm{e})^d
                (\theta/4+1/(12b))^d\det G,\qquad
 \det G\le \frac{n^d e^{2(n-1)H}}{|\mathop{\mathrm{disc}}P|}.               \tag{4}
```
For the second inequality multiply the column matrix by the conjugate power-basis Vandermonde matrix. The row at root $`z`$ then has squared norm $`\sum_{i<n}|z|^{2i}\le n\max(1,|z|)^{2(n-1)}`$. Hadamard applied to the complex Gram matrix proves (4), since the squared absolute Vandermonde determinant is the absolute discriminant. In particular when $`\theta n/d\ge1`$ the logarithm of the moment in (4) is at most $`2V_\theta+\Delta+O(d)`$.

## A finite lower bound from the masked collision kernel

Use additive Haar characters on the native power order, writing $`y_i`$ for the phase of $`a_i`$ in turns. Independence of the mask and Fourier inversion give the exact formula
```math
 \mathbb E_J u_P(J)=\int\prod_{i\lt n}\bigl(1-\theta\sin^2(\pi y_i)\bigr).
```
For any positive integer $`t`$, set $`\sigma^2=2\theta t/\pi^2`$ and $`D_v=\sum_{l\in\mathbb Z}e^{-l^2/(2v^2)}`$. The mask-averaged factor raised to the power $`t`$ is at most $`e^{-4\theta t\|y\|_{\mathbb R/\mathbb Z}^2}`$, since $`|\sin(\pi y)|\ge2\|y\|_{\mathbb R/\mathbb Z}`$. The latter is at most the characteristic function of the integer Gaussian of parameter $`\sigma`$. Indeed, center $`y`$ in $`[-1/2,1/2]`$. In the Poisson formula for that characteristic function, pairing the translates $`y+j,y-j`$ gives at least $`2e^{-2\pi^2\sigma^2(y^2+j^2)}`$, so the normalized sum of **all** translates dominates $`e^{-2\pi^2\sigma^2y^2}`$.

For clarity, choose $`k=te`$ with $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$. Iterating $`k\mapsto t[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$ from $`k=t`$ gives a divisibility chain bounded by $`td`$. At its fixed point $`\beta=\alpha^k`$ has log measure $`tH`$. Partition the $`k`$ residue classes of sites into $`t`$ groups of $`e`$ successive residue classes. Within each group the lattices $`\alpha^a\mathbb Z[\beta]`$ form a direct sum by relative power-basis independence, so their restricted Haar characters are independent. Apply Hölder over the $`t`$ groups and the preceding pointwise Gaussian bound inside each. On a progression containing $`l`$ sites, the relation lattice has rank $`l-\min(l,d/e)`$. The reflected Gaussian lattice estimate bounds its normalized return by $`D_{\sigma e^{-tH}}^{l-\min(l,d/e)}/D_{\sigma}^{l}`$. In that estimate one reflects the interior roots of the minimal polynomial of $`\beta`$ to the exterior preserving boundary modulus, and sums the squared-coefficient Gaussian along its independent pivots of spacing at least $`e^{tH}`$. The progression lengths differ by at most one, giving the finite bound
```math
 -\ln\mathbb E_Ju_P(J)
 \ge \frac nt\ln\frac{D_\sigma}{D_{\sigma e^{-tH}}}
               +\min(d,n/t)\ln D_{\sigma e^{-tH}}.                      \tag{5}
```
This calculation uses the erasure-averaged kernel before taking the logarithm. [Power-field independence and the reflected Gaussian estimate](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

Take $`t=\lfloor\min(1/H,n/d)\rfloor`$. Then $`tH\le1`$, $`\min(d,n/t)=d`$ and $`\theta t\to\infty`$ under the density assumptions. Poisson summation gives $`D_v=\sqrt{2\pi}\,v(1+O(e^{-2\pi^2v^2}))`$ for $`v\ge1`$. In particular (5) is at least
```math
 nH+\frac d2\ln(\theta t)-O(d)-C(n/t)e^{-c_0\theta t}
                    =(1-o(1))V_\theta
```
as a lower bound. To check the additive errors, $`n/t\ll nH+d`$ and $`d=o(V_\theta)`$. With $`a=nH/d`$, the additional logarithm in $`V_\theta`$ costs at most $`(d/2)\ln^+a+O(d)`$. This is $`o(V_\theta)`$ both when $`a`$ is bounded and when $`a\to\infty`$, since $`\ln a=o(a)`$.

There is also a direct field bound with no lifting error. At an odd prime let $`F=\prod_{i<n}\cos^2(\pi y_i)`$ on the uniform field characters and use probability measure proportional to $`F`$. The ratio $`\mathbb E_Ju_x(J)/u_x([0,n))`$ is the mean of $`\prod_i(1+(1-\theta)\tan^2(\pi y_i))`$. The fair-cube Walsh inequality at $`1-\theta`$ bounds that ratio by $`\exp[2(1-\theta)E/(2-\theta)]`$. Consequently
```math
 -\ln\mathbb E_Ju_x(J)
       \ge \max\big\{\theta E/(2-\theta),\ (1-o(1))V_\theta-C E\epsilon(h)\big\}.  \tag{6}
```
Eliminating $`E`$ between the two entries proves the discriminant-independent lower bound when $`\epsilon(h)=o(\theta)`$. Markov's inequality then gives the stated lower-tail probability. [Fair-cube Walsh estimate, (2)](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#visits-to-the-antipode-under-the-collision-law)

## Matching the two estimates at the same prime

If $`\max(\Delta,0)=o(V_\theta)`$, the full-mask case of (4) yields $`E\le nH+(d/2)\ln(n/d)+o(V_\theta)+O(d)`$. Since $`V_\theta\le nH+(d/2)\ln(n/d)`$, we have $`h\ll H+\ln(n/d)/(n/d)`$. If $`H`$ is at least a sufficiently small fixed multiple of $`h`$, the lifting error $`CE\epsilon(h)`$ is $`o(nH)`$. Otherwise $`y=n/d`$ satisfies $`hy\ll\ln y`$, hence $`hy\ll\ln(2+1/h)`$ and $`CE\epsilon(h)=o(d)`$. Thus the lower estimate from (3) and (5) matches $`V_\theta`$ even when $`\theta`$ is smaller than $`\epsilon(h)`$. Markov on the positive moment (4) gives the upper tail in (1).

At fixed positive density $`V_\theta=V_1+O_\theta(d)`$. Applying (4) at the full mask gives $`2E\le2V_1+\Delta+O(d)`$. Meanwhile (6) and its tail show that a positive lower limit of $`\Pr(E_x(J)\le(1-\delta)E)`$ forces $`V_1\le(1-\delta+o(1))E`$. This proves (2), since $`d=o(E)`$ and $`0<|\mathop{\mathrm{disc}}P|\in\mathbb Z`$. The same argument along subsequences gives the claimed retention criterion.

## One nested schedule for all regular sources

Draw independent uniform priorities $`U_i\in[0,1]`$ once and put $`J(n,\theta)=\{i<n:U_i\le\theta\}`$. For fixed $`n,P,\theta`$, Markov bounds the probability that the native $`E_P(J)`$ falls below the right side of (5) minus $`w`$ by $`e^{-w}`$. It exceeds one half the log of the right side of (4) plus $`w`$ with probability at most $`e^{-2w}`$. At each degree $`d`$ there are at most $`\exp(C(d+\sqrt d))`$ monic irreducible unit polynomials with $`H\le1`$, by the uniform Dubickas–Konyagin count. Use $`w=C'(d+\ln(2n))`$ with $`C'`$ sufficiently large, sum over $`d\le n`$ and all dyadic densities between $`1/(2n)`$ and one, and then sum over $`n`$. The series converges. Almost surely, all these native bounds hold at once for every sufficiently large $`n`$. [Dubickas–Konyagin, equation (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

The two dyadic densities bracketing an admissible $`\theta`$ differ by a factor two. Their $`V_\theta`$ values differ by $`O(d)`$, and adding sites can only increase collision entropy. The extra $`w`$ is $`o(V_\theta)`$. Indeed $`\theta n/d\to\infty`$, and Dobrowolski's bound for this nontorsion unit gives $`nH\gg n/(\ln(2n))^3`$. Transfer by (3) now proves the simultaneous assertion of (1) in the regular-discriminant regime, with the mask still chosen from the same priorities. [Height bound at original width](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial)
