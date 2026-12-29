# A band of large Fourier eigenvalues for the translated unit contribution

For a bounded-measure reciprocal field, let $`\mathcal B(x)`$ be the periodic relative-unit count on the transverse logarithmic torus $`b^\perp/\Gamma`$, with probability Haar measure. Write $`T`$ for convolution by this count. Its eigenfunctions are the characters $`\exp(2\pi i\langle \xi,x\rangle)`$, $`\xi\in\Gamma^*`$, and the eigenvalues of $`T^*T`$ are $`|\widehat{\mathcal B}(\xi)|^2`$. With the notation $`n=2d`$, $`r=s+t`$, $`q=s+2t`$, and $`p=n-q`$, let $`Y_r`$ have the beta distribution with parameters $`((r+1)/2,1/2)`$. For every fixed $`A>0`$, uniformly over fields and $`\|\xi\|\le A\sqrt{p+r}`$,

```math
 \frac{\widehat{\mathcal B}(\xi)}{\widehat{\mathcal B}(0)}
 =\mathbb E\exp\left(-\frac{\pi^2\|\xi\|^2Y_r}{4(p+r)}\right)
       +O_A(d^{-1/2}).
 \tag{UF1}
```

The eigenvalue ratio for the positive squared operator is the square of this expression. In particular a complete ball in the dual lattice has eigenvalues bounded below by a fixed fraction of the top. The fraction can be taken arbitrarily close to one by choosing a smaller fixed $`A`$. An explicit sequence below has transverse dimension one and arbitrarily many such eigenvalues. [Count, coordinates and torus normalization](how-often-a-translate-attains-the-relative-unit-period.md).

## The Fourier multiplier

Unfold the Fourier coefficient of the periodized line integral from (L8). Since $`\xi`$ annihilates the direction of the line, the normalized coefficient is the characteristic function of the full log-space point of density proportional to $`K(v)\,dv_\omega`$, at frequency $`2\pi\xi`$. The common factors $`\omega/(2\nu L_*\det\Gamma)`$ cancel. The density is invariant under sign changes, so all coefficients are real. Use orthonormal coordinates $`w_i=\sqrt{\omega_i}v_i`$, with dual norm defined by the same metric.

Use the random variables in (UP5). Let $`U`$ be uniform on the ordinary unit $`r`$-ball, let $`Y`$ independently have beta parameters $`((r+1)/2,(p-1)/2)`$, and set $`a(u)=u(8+(1-u^2)/d)^{-1/2}`$. The log-space point has coordinates $`w_i=\sqrt{\omega_i}\mathop{\mathrm{arsinh}}(a(\sqrt Y)U_i/\sqrt{\omega_i})`$, with the joint law reweighted by $`e^T/\mathbb E e^T`$ for the bounded exponent $`T`$ in the proof of (UP5). That proof bounds its expected absolute deviation from a deterministic number by $`O(d^{-1/2})`$. Thus removing the reweighting costs $`O(d^{-1/2})`$ for any characteristic function.

For any unit vector $`e`$, compare $`\sqrt{8(p+r)}\langle w,e\rangle`$ under the unweighted law with $`\sqrt{(p+r)Y}\langle U,e\rangle`$. The mean absolute error is $`O(1/d)`$. The scalar difference $`a(\sqrt Y)-\sqrt{Y/8}`$ is $`O(\sqrt Y/d)`$. Also $`|\mathop{\mathrm{arsinh}}x-x|\le C|x|^3`$ on the relevant interval. Different coordinate errors have zero cross moment by sign symmetry. Use $`\mathbb E[Y U_i^2]=(r+1)/((p+r)(r+2))`$ and $`\mathbb E[Y^3 U_i^6]\ll(p+r)^{-3}`$. The latter follows by multiplying the third beta moment by $`15/((r+2)(r+4)(r+6))`$. The scaled squared error is $`O(d^{-2})`$.

Take $`S`$ independent of $`Y,U`$ with the chi-square distribution on $`p+r`$ degrees of freedom. Then $`SY`$ is chi-square on $`r+1`$ degrees of freedom, by the gamma–beta identity. Replacing $`\sqrt{p+r}`$ by $`\sqrt S`$ in the preceding projection costs $`O(d^{-1/2})`$ in mean absolute error. Indeed $`\mathbb E(\sqrt S-\sqrt{p+r})^2\le\mathop{\mathrm{Var}}(S)/(p+r)=2`$, independently of $`Y\langle U,e\rangle^2`$, whose mean is $`O(1/d)`$.

By rotational invariance, $`\langle U,e\rangle`$ has the distribution of one coordinate of a uniform sphere point in $`\mathbb R^{r+2}`$: the first $`r`$ coordinates of such a point are uniform in the $`r`$-ball. An independent chi-square variable on $`r+1`$ degrees of freedom can itself be written as $`S'Y_r`$ with $`S'`$ chi-square on $`r+2`$ degrees of freedom, independent of $`Y_r`$ and $`U`$. Consequently $`\sqrt{SY}\langle U,e\rangle`$ has the distribution of $`\sqrt{Y_r}\,G`$ with $`G`$ an independent standard normal. The complex exponential at bounded argument is Lipschitz in its real variable. Taking its expectation with scalar frequency $`2\pi\|\xi\|/\sqrt{8(p+r)}`$ proves (UF1). When $`r\to\infty`$, $`\mathbb E(1-Y_r)=1/(r+2)`$, so the multiplier on this ball equals $`\exp(-\pi^2\|\xi\|^2/(4(p+r)))+O_A(r^{-1}+d^{-1/2})`$.

## An actual sequence with many near-maximal eigenvalues

For every fixed $`0<\eta<1`$, there are monic irreducible reciprocal unit polynomials with degrees $`n\to\infty`$, Mahler measures below two, and $`r=2`$, for which at least

```math
                c_\eta n^{3/2}/(\log(3n))^{36}
 \tag{UF2}
```

eigenvalues of $`T^*T`$ are at least $`\eta\|T\|^2`$. In particular no dimension-independent finite rank gives relative operator-norm error below $`\eta`$ on this sequence. The rank in this assertion is the dimension of a Fourier approximation; the underlying transverse real torus has dimension one throughout.

To construct the fields, take the anti-reciprocal polynomial $`x^N(x-2)-(1-2x)`$ for sufficiently large integers $`N`$. Its equation on the circle is $`z^N=(z-1/2)/(1-z/2)`$. The continuously lifted phase of the fraction increases by $`2\pi`$ on one circuit and has derivative $`(1-1/4)/|z-1/2|^2\le3`$ in the angular variable. The phase difference is strictly increasing of total degree $`N-1`$; hence there are exactly $`N-1`$ distinct unit-circle roots. The polynomial changes sign between $`3/2`$ and $`2`$, and anti-reciprocity supplies the inverse of the remaining real root $`\lambda_N`$ in that interval. Every root is an algebraic unit. The minimal polynomial of $`\lambda_N`$ must contain a unit-circle conjugate: otherwise its conjugates could only be itself and its inverse, and neither a rational unit in the interval nor an integer trace in $`(2,5/2)`$ is possible. Complex conjugation of a unit-circle conjugate then implies that its irreducible factor is reciprocal. Thus $`\lambda_N`$ is Salem. The equation at the real root determines $`N`$ uniquely. Bounded degree and bounded conjugates allow only finitely many integral minimal polynomials, so these Salem degrees tend to infinity.

In each $`E_0=\mathbb Q(\lambda_N)`$ take the primitive positive norm-one generator $`\beta>1`$ at the expanding place. The group has rank one and real embeddings force its torsion to be $`\{\pm1\}`$. A positive power of $`\beta`$ is $`\lambda_N`$, so $`\beta`$ generates $`E_0`$ and is again Salem. It has no square root in $`E_0`$. Such a root would be a unit of relative norm $`\pm1`$, and its norm at a nonsplit real trace place is positive, forcing norm one. This contradicts primitivity in the norm-one unit group modulo torsion. If $`S_\beta`$ is its minimal polynomial, the tower degree therefore makes $`S_\beta(x^2)`$ irreducible. Its expanding roots are $`\sqrt\beta,-\sqrt\beta`$; their inverses supply the other two real roots. All other roots are on the circle. It has $`s=2,t=0`$, Mahler measure $`\beta<2`$, and degrees $`n\to\infty`$.

Now $`p+r=n`$, $`q=2`$, and the projected lattice is a line of spacing $`\ell\gg n/(\log(3n))^{36}`$ by (UP1). Its dual has spacing $`1/\ell`$. Choose a fixed $`A>0`$ small enough that $`\exp(-\pi^2 A^2/2)>\eta`$. The $`2\lfloor A\sqrt n\,\ell\rfloor+1`$ characters in (UF1) give (UF2). Keeping the whole large-eigenvalue subspace is necessary for the claimed operator-norm accuracy by the variational principle.

This example concerns the translated relative-unit count. The square roots used here have a proper power subfield, so they do not belong to the least-degree all-powers reduction for Lehmer's conjecture. On the Salem logarithmic torus itself the transverse dimension is zero. The weighted arithmetic period on quaternion records is a separate operator, whose leading large-collar estimate is still needed. [Power-field condition](bounded-compatible-mark-gap.md). [Weighted arithmetic periods](the-binary-class-distribution-and-attainable-salem-collars.md).

There is a general consequence that applies even to polynomials with no proper power subfield. Fix $`0<\eta<1`$ and $`r>1`$. With $`m=r-1`$, let $`N_\eta`$ count eigenvalues of $`T^*T`$ at least $`\eta\|T\|^2`$, with multiplicity. In all sufficiently large degrees at bounded measure,

```math
 N_\eta\ \ge
 \max\left\{1,\left(
 \frac{c_{\eta,B}\,n^{3/2}}{m\sqrt q\,L_*\,(\log(3n))^{36}}
                    \right)^m\right\}.
 \tag{UF3}
```

The constants and degree threshold are uniform in $`r`$. Choose $`A`$ so that $`\exp(-\pi^2A^2/2)>\eta`$. By (UF1) it suffices to count dual points in the ball of radius $`A\sqrt{p+r}`$. Take a translate of the half-radius ball containing at least its mean number of dual lattice points, and subtract one of them. This gives at least $`\kappa_m(A\sqrt{p+r}/2)^m\det\Gamma`$ points in the full ball. The primal packing bound is $`\det\Gamma\ge\kappa_m(\ell/2)^m`$, and $`\kappa_m\ge(2/\sqrt m)^m`$ by the inscribed cube. Combine these with (UP1), using $`p\ge n/2`$ and $`\ell\ge c n/(\sqrt q L_*(\log(3n))^{36})`$ for sufficiently large $`n`$. This proves (UF3). In particular the relative norm obstruction holds on every unbounded-degree sequence at any fixed relative rank at least two, if such a sequence is given. Formula (UF2) supplies instances without an existence assumption. If the Salem gap itself fails, applying the same square-root construction to a sequence of Salem numbers tending to one gives examples of this obstruction with Mahler measure tending to one as well.

## Primitive periods over the same totally real field

Let $`F`$ be totally real of degree $`d\ge2`$. Suppose $`K_1,\ldots,K_k`$ are distinct quadratic extensions of $`F`$, each split at one real place and imaginary over the others. The split place may depend on $`j`$. The norm-one units of $`K_j/F`$ have rank one. Let $`\gamma_j>1`$ at one of its split embeddings generate the free part, and write $`L_j=\log\gamma_j`$ there. For every fixed $`k\ge2`$,

```math
 \prod_{j=1}^k L_j\ \ge
 \frac{c_k d^{k-1}}{(\log(3d))^{k^2(k+1)^2}} .
 \tag{UF4}
```

Exactly one embedding of $`K_j`$ has $`|\gamma_j|>1`$, and all embeddings extending its restriction to $`\mathbb Q(\gamma_j)`$ are expanding. Consequently $`\mathbb Q(\gamma_j)=K_j`$. The absolute logarithmic height is $`L_j/(2d)`$. On the compositum $`K`$, every $`\sigma\in\mathop{\mathrm{Gal}}(K/F)`$ acts on $`\gamma_j`$ by the exponent $`\chi_j(\sigma)\in\{\pm1\}`$ given by its restriction to $`K_j`$. These sign characters are pairwise distinct. In the multiplicative group modulo torsion, applying $`\sum_\sigma\chi_j(\sigma)\sigma`$ to a relation among the generators kills all terms but the $`j`$-th, by character orthogonality. They are therefore multiplicatively independent. Their joint degree is at most $`2^kd`$. Substituting the heights and the degree in the product bound of Amoroso and Viada gives (UF4). [Amoroso and Viada, Corollary 1.6](https://doi.org/10.4171/CMH/256).

In particular, for fixed $`0<\epsilon<1`$ and all sufficiently large $`d`$, at most $`\lfloor1/\epsilon\rfloor`$ such fields over $`F`$ have $`L_j\le d^{1-\epsilon}`$. Otherwise take $`k=\lfloor1/\epsilon\rfloor+1`$ in (UF4), for which $`k\epsilon>1`$. If $`F`$ already supports a Salem field $`E_0`$ with primitive period $`L_\beta`$, every other such field has primitive period at least $`cd/(L_\beta(\log(3d))^{36})`$.

This applies to integral self-returns constructed from a single timelike binary plane. Write $`\tau=\beta+\beta^{-1}`$, $`\delta=\tau^2-4`$. For a totally positive nonsquare $`t\in O_F`$ represented on a quaternion record, the plane in (ICR3) has quadratic field $`K_t=F(\sqrt{\delta t})\ne E_0`$. A determinant-one, time-preserving boost on this plane fixing its orthogonal complement pointwise has expanding eigenvalue in the norm-one group of $`K_t/F`$, by the binary norm form. If it preserves the full integral lattice, both it and its inverse have integral characteristic coefficients. Its eigenvalue is consequently a unit. Every such nonidentity boost has length at least $`cd/(L_\beta(\log(3d))^{36})`$, independently of the sufficient congruence used to construct particular boosts. For that explicit congruence (RO3) already gives $`(d/2)\log 5`$. Other isometries can yield shorter returns on the same quaternion record. [Integral planes and sufficient congruence, ICR3–5](individual-collars-from-quaternion-fourier-coefficients.md#a-same-record-return-for-every-represented-norm).

In the square-root example (UF2) there is an exact length interpretation. Write $`\alpha=\sqrt\beta`$, $`u=\alpha+\alpha^{-1}`$, $`v=\alpha-\alpha^{-1}`$, and $`F=\mathbb Q(\tau)`$. Then $`u^2=\tau+2`$, $`v^2=\tau-2`$. The field $`E'=F(u,v)`$ has degree four over $`F`$, with commuting involutions $`\sigma(\alpha)=-\alpha`$ and $`\iota(\alpha)=\alpha^{-1}`$. Its quadratic subfields are $`E_0,F_s=F(u)`$, and $`K_-=F(v)`$. The field $`F_s`$ is totally real, and $`K_-`$ has one split real place. For $`x\in U^1(E'/F_s)`$ the norm to $`K_-`$ is $`x\,\sigma\iota(x)=x/\sigma(x)`$, whose log absolute value at the primary place is the difference of the two log coordinates at $`\alpha,-\alpha`$. The norm image lies in $`U^1(K_-/F)`$ and contains its squares, since units from that group already belong to $`U^1(E'/F_s)`$. Orthogonal projection transverse to the equal-coordinate ray divides the coordinate difference by $`\sqrt2`$. Thus, for an index $`i\in\{1,2\}`$ on the free units,

```math
                    \ell=iL_{K_-}/\sqrt2 .
 \tag{UF5}
```

The length in (UF5) is the primitive period of the same quadratic field as the physical twist $`t=\tau+2`$, because $`\delta t=(\tau+2)^2(\tau-2)`$. This $`t=N_{E_0/F}(1+\beta)`$ is totally positive and is nonsquare in $`F`$ since $`[E':F]=4`$. A quaternion record contributes this particular plane when it represents $`t`$.

For example, take $`\varphi=(1+\sqrt5)/2`$, $`\tau=1+\varphi`$, and $`\beta>1`$ of polynomial $`P=x^4-3x^3+3x^2-3x+1`$. Then $`K_-=\mathbb Q(\sqrt\varphi)`$, since $`\tau-2=1/\varphi`$. The primitive norm-one generator is $`\gamma=\varphi+\sqrt\varphi`$, with polynomial $`x^4-2x^3-2x^2-2x+1`$. In PARI/GP, computing certified fundamental units for $`P,x^4-x^2-1,P(x^2)`$ and taking the integer kernel of the norm on unit exponents, including the torsion congruence, gives free coordinates of absolute value one for both $`\beta`$ and $`\gamma`$. The two basis vectors for the relative units of $`P(x^2)`$ map under $`x\mapsto x/\sigma(x)`$ to exponents $`0,-2`$ of $`\gamma`$ modulo torsion. Hence $`i=2`$ and $`\ell=\sqrt2\log(\varphi+\sqrt\varphi)`$ in this example.

## A quartic check of the normalization

Take $`F=\mathbb Q(\sqrt2)`$, $`E=F(\sqrt3)`$, and $`\alpha=(\sqrt2+\sqrt3)^2(2+\sqrt3)`$. Its polynomial is $`x^4-40x^3+114x^2-40x+1`$. Set $`a=\log(\sqrt2+\sqrt3)`$, $`b_0=\log(2+\sqrt3)`$. The primitive ray has vector $`v=(a+b_0/2,a-b_0/2)`$ in the expanding coordinates. In PARI/GP, using $`z=\sqrt2+\sqrt3`$, the involution is $`z\mapsto-1/z`$. Applying it to the certified fundamental units of $`z^4-10z^2+1=0`$ and taking the integral kernel of norm as in the regulator checks gives free exponent basis $`(2,0,0),(1,0,1)`$ in that ordering of the fundamental units. The exponents of $`\alpha`$ in this kernel basis are $`(0,-2)`$. The covolume is $`2ab_0`$, also obtained from $`v`$ and the logarithms of $`2+\sqrt3`$. Thus $`\ell=2ab_0/\|v\|\simeq1.61494030>2/\sqrt8`$. [Quartic regulator computation and torsion convention](class-numbers-relative-regulators-and-the-translated-unit-count.md#numerical-checks-on-the-exact-regulator-factors).

Direct quadrature gives mean divided by peak $`0.26579081`$. At the first four positive characters the Fourier coefficients divided by the zeroth are $`0.83887330,0.46634663,0.11673264,-0.04764909`$. These are coefficients of the convolution before squaring. To compute them, integrate the disk and beta density from (UP5) with the extra factor $`\cos(2\pi j\langle w,e_\perp\rangle/\ell)`$ for a unit vector $`e_\perp`$ perpendicular to $`v`$. For the peak, integrate the positive half-chord specified by $`\sum_i\sinh^2(hv_i/\|v\|)=a(\Theta)^2`$ in the notation of (UP5). Quadrature orders 24, 48 and 96 for both squared radius and beta variable, with four times as many uniformly spaced angular nodes, agree in the eight decimals displayed. The quartic values use the finite-dimensional kernel. Separately, at $`N=6,10,14,18,22,26,30`$ in the construction of (UF2), exact factorization gives Salem degrees $`6,10,12,18,22,24,30`$. In each of these seven instances the square substitution in that Salem factor is already irreducible and has four real roots by Sturm's test.
