# How many frequencies preserve a slow binary Fourier product

Put $`Q=\ln p`$ and $`n=\lceil\log_2p\rceil`$ for an odd prime $`p`$. At a multiplier $`x`$ define the squared Fourier coefficient of the binary walk by
```math
 F_m(l)=\prod_{i=0}^{m-1}\cos^2(\pi lx^i/p).
```
Let $`x`$ be a reduction of a nontorsion algebraic unit $`\alpha`$ of degree $`d\le\sqrt Q`$ and log Mahler measure $`H=\ln M(\alpha)`$. Consider any sequence of such marks with $`H\to0`$. One source of these parameters is the finite test $`|S_L(x)|\le e^{L/2}`$ on ordinary binary sums, with $`L\le\sqrt Q`$ and $`\mathop{\mathrm{ord}}_p(x)>2L^2`$. Every passing mark lifts to a nontorsion unit of degree below $`L`$; the small-measure conclusion below applies whenever the lifted measures tend to one. There are no exceptional primes to remove. [Lifting the whole tested prefix](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#one-common-prime-set-for-growing-prefixes)

Let $`\nu`$ sample uniformly from any multiplicative segment $`\{l_0y^j:0\le j<J\}`$ of at least $`p^\epsilon`$ distinct elements, with fixed $`\epsilon>0`$. The estimates are simultaneous over the choices of segment, including the entire nonzero group. More generally let $`\nu`$ be any probability on $`\mathbb F_p`$ with $`|\widehat\nu(c)|\le p^{-\kappa}`$ at nonzero additive frequencies, for a fixed $`0<\kappa<1`$. Every segment above, and every proper multiplicative coset progression of fixed rank and size at least $`p^\epsilon`$, satisfies this condition for a fixed $`\kappa`$. [Additive bias of multiplicative windows](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

If $`\eta\to0`$ and $`d\ln(2d/\eta)=o(nH)`$, then
```math
 \ln\Pr_\nu\{F_n(l)\ge e^{-\eta n}\}=-(1+o(1))nH.                    \tag{1}
```
In particular $`\eta`$ may tend to zero arbitrarily slowly compared with $`H`$. Equation (1) also holds with $`n`$ replaced throughout by $`m\ge d`$ if $`mH\le(1-\varepsilon)\kappa Q`$ and $`d\ln(2m/\eta)=o(mH)`$, with any fixed $`\varepsilon>0`$. For uniform sampling on the whole field one can use $`\kappa=1`$ here. Thus on every reducing prime the full frequency set contains $`p^{1-c+o(1)}`$ nonzero starts with such a product through $`m\sim cQ/H`$ for each fixed $`0<c<1`$ satisfying the stated error condition.

At the original width define the Fourier-weighted law by $`d\nu_F=F_n\,d\nu/\mathbb E_\nu F_n`$. For absolute constants $`c,C>0`$ and all $`b\ge0`$ it satisfies
```math
 \Pr_{\nu_F}\{-\ln F_n\ge b\}
 \le C\exp[-b/2+C d\ln(2n)+C nH e^{-c/H}]
 =\exp[-b/2+o(nH)]\quad\text{as an upper bound}.                     \tag{2}
```
In particular $`-\ln F_n=o(nH)`$ in $`\nu_F`$-probability even though the overwhelming majority of uniform starts have exponentially smaller Fourier weights. The Brownian limit for the typical logarithm and its fixed-deviation bound treat that majority. [The typical Fourier product](the-typical-fourier-product-at-the-original-binary-width.md)

## Gaussian tests that transfer at each prime

Write $`A_m(l)=\pi^2\sum_{i<m}\|lx^i/p\|_{\mathbb R/\mathbb Z}^2`$, so $`F_m\le e^{-A_m}`$. Take $`r`$ nearest to $`1/(2H)`$, $`\sigma^2=tr/2`$ for a Laplace parameter $`t`$, and $`D_v=\sum_{j\in\mathbb Z}e^{-j^2/(2v^2)}`$. For the applications below $`1\le t/H\le 1/H`$, and
```math
 \gamma=\frac1r\ln\frac{D_\sigma}{D_{\sigma e^{-rH}}},
 \qquad 0\le H-\gamma\le C H e^{-c t/H}.                              \tag{3}
```
Indeed Poisson summation gives $`D_v=\sqrt{2\pi}v(1+2\sum_{j\ge1}e^{-2\pi^2v^2j^2})`$, and $`rH\to1/2`$.

Here is the finite-field transfer in detail. Choose $`k=re`$ with $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$ and write $`\beta=\alpha^k`$, so $`\ln M(\beta)=rH`$. Such $`k`$ is obtained by iterating $`k\mapsto r[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$ starting at $`r`$; each term divides the next and all are at most $`rd`$. Group the $`k`$ residue classes into $`r`$ consecutive groups of $`e`$ classes and apply Hölder with exponent $`r`$. Within one group the native character variables on its progressions are independent Haar characters of copies of $`\mathbb Z[\beta]`$, since $`1,\alpha,\ldots,\alpha^{e-1}`$ are linearly independent over $`\mathbb Q(\beta)`$. Poisson summation majorizes $`e^{-tr\pi^2\|z\|^2}`$ by the characteristic function $`G_\sigma(z)`$ of the centered discrete Gaussian of parameter $`\sigma`$. For a group with $`m_j`$ sites the native integral of its product of $`G_\sigma`$ is at most $`e^{-r\gamma m_j}`$, by the reflected Gaussian estimate on each progression, including the incomplete final progression. [Power-field groups and the native Gaussian integral](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#a-separated-family-of-prime-characters)

For the actual reduction, move all digit mass outside $`[-B,B]`$ to zero, with $`B=\lceil Q^2\rceil`$. The resulting trigonometric polynomial $`G_{\sigma,B}`$ has nonnegative Fourier coefficients summing to one and
```math
 G_\sigma(z)\le G_{\sigma,B}(z)\le (1+e^{-Q})G_\sigma(z).
```
For the lower inequality use symmetry and $`\cos(2\pi jz)\le1`$. For the upper inequality the omitted tail is $`O(e^{-B^2/(4\sigma^2)})`$ and Poisson summation gives $`\inf_z G_\sigma(z)\ge c e^{-C\sigma^2}`$ in this parameter range. Dobrowolski's bound gives $`1/H\ll(\ln(2d))^3`$ for small $`H`$, so these bounds hold uniformly at large $`p`$. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

Every group product now has Fourier coefficient one-norm one. Its full-field mean equals its native Haar mean whenever $`(mB)^d e^{mH}<p`$. Indeed each nonzero native digit sum has nonzero integral norm of absolute value at most this quantity, and a zero at the marked residue would make that norm divisible by $`p`$. The hypothesis holds at the stated widths, since $`d\le\sqrt Q`$, $`m=O(Q/H)`$ and the margin in the exponent is fixed. Replacing the full-field mean by the mean on $`\nu`$ costs at most $`p^{-\kappa}`$ per group. Each $`m_j\le m/r+e`$, so $`r\gamma m_j\le mH+O(d)`$. Thus the bias is exponentially smaller than the group upper bound throughout these widths. Multiplying the bounds and taking the $`r`$-th root gives
```math
 \mathbb E_\nu e^{-t A_m}\le (1+o(1))e^{-\gamma m}.                     \tag{4}
```
At width $`n`$ the needed margin follows from $`nH=o(Q)`$. For the upper bound in (1) choose $`t/H=\min(\eta^{-1/2},H^{-1/2})`$. Then $`\gamma/H\to1`$ and $`t\eta=o(H)`$, so Markov's inequality in (4) gives the claimed exponent.

## The starts with uniformly small phases

For $`0<a\le1/8`$ the full-field fraction of starts satisfying $`\max_{i<m}\|lx^i/p\|\le a`$ is at least $`(ca/d)^d e^{-mH}`$. Indeed let $`I`$ be the evaluation ideal of $`\mathbb Z[\alpha]`$ at $`x`$. Its trace dual has covolume at most $`1/p`$ in the real and complex embedding coordinates. In the box with radii $`(a/d)\min(1,|\sigma'\alpha|^{-(m-1)})`$ every one of the first $`m`$ traces has absolute value at most $`a`$. Translate the half-sized box, obtaining at least its volume divided by the covolume many lattice points for some translate. Their differences from one of them give that many points in the original box. They yield distinct starts since equal starts have integral trace differences of magnitude $`\le2a<1`$ at the first $`d`$ powers. [Trace-box lower bound at an arbitrary reduction](recovering-a-common-integer-recurrence-from-one-narrow-orbit.md#counting-all-starts-in-the-same-box)

Use this estimate first at radius $`a/2`$ on a set of starts $`E`$, then take $`g(l)=|E\cap(E+l)|/|E|`$. This function lies between zero and one, is supported on the radius-$`a`$ event, and has nonnegative Fourier coefficients of sum one with constant term $`|E|/p`$. Hence the probability of the radius-$`a`$ event under $`\nu`$ is at least $`(ca/d)^d e^{-mH}-p^{-\kappa}`$. Taking $`a=c_0\sqrt\eta`$ for a sufficiently small absolute $`c_0`$ makes every such start satisfy $`F_m\ge e^{-\eta m}`$. The dimension cost is $`o(mH)`$ and the bias is smaller by a fixed power of $`p`$, proving the lower bound in (1). Thus requiring every phase to be small already attains the same exponent.

Finally the binary endpoint support is at most $`(Cn)^d e^{nH}`$ by integral-norm separation in the conjugate box. Its full-field collision probability is at least the reciprocal of this support size. Since $`F_n`$ is a characteristic function with nonnegative Fourier coefficients of sum one, the corresponding lower bound on $`\mathbb E_\nu F_n`$ loses at most $`p^{-\kappa}`$. That error is negligible at the original width. With $`t=1/2`$ in (3)–(4),
```math
 \mathbb E_\nu \sqrt{F_n}\le(1+o(1))\exp[-nH+C nH e^{-c/H}].
```
On $`F_n\le e^{-b}`$ one has $`F_n\le e^{-b/2}\sqrt{F_n}`$. Dividing by $`\mathbb E_\nu F_n`$ proves (2). Here $`d\ln(2n)=o(nH)`$ follows from $`d\le\sqrt Q`$ and Dobrowolski's bound. [Integral-norm bound on endpoint support](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#fourier-contraction-just-after-the-native-saturation-time)

## The non-Perron spectrum at every passing prime

Let $`D`$ be the matrix of $`z\mapsto xz+B-B'`$ for independent fair bits, and let $`K`$ be its principal submatrix on $`\mathbb F_p^\times`$. There is an absolute $`c>0`$ such that, for every sufficiently large prime and every marked nontorsion unit with $`d\le\sqrt Q`$ and $`0<H\le .63`$, exactly one eigenvalue of $`K`$, counted with algebraic multiplicity, lies in
```math
                          |\lambda|\ge e^{-c/Q}.                         \tag{5}
```
It is the Perron eigenvalue. This applies to all marks passing the prefix test above: the native Gaussian bound on binary collisions gives $`H<.63`$. Here $`H`$ may stay fixed. The bound controls the whole annulus, including its intersection with any sector at one. [Measure bound from the passing prefix](the-typical-fourier-product-at-the-original-binary-width.md#transferring-the-fourier-tests)

Choose a small fixed $`\varepsilon>0`$, specified below, and $`m=\lfloor(1-\varepsilon)Q/H\rfloor`$. Every binary relation through $`m`$ agrees with the native relation by $`m^d e^{mH}<p`$. In the native model every width $`j`$ contains at least $`c_0 Hj`$ sites with distinct binary subset sums, with an absolute $`c_0>0`$ throughout this range of $`H`$. Choose $`b=\lfloor c_0Q/3\rfloor`$ such sites $`S`$ in the first $`m`$. In particular the ordinary collision probabilities $`u_j=D^j(0,0)`$ obey $`u_j\le 2^{-c_0 H j}`$ through $`m`$, by conditioning on the complementary digits. [Native dissociated powers at every width](periodic-dissociated-powers-and-the-mahler-gap.md)

Take $`r=\lceil1/(2H)\rceil`$ and $`t=A H`$ with $`A`$ a sufficiently large absolute constant depending on $`\varepsilon`$. Here $`1/2\le rH\le1/2+.63`$. The Poisson formula in (3) gives $`\gamma\ge(1-\varepsilon)H`$, uniformly in $`H`$ on this entire interval. The proof of (4) applies on the full field with this fixed $`A`$: the Gaussian parameters are bounded in terms of $`A`$, and $`(mB)^d e^{mH}<p`$. Thus for any sufficiently small fixed $`a>0`$,
```math
 \#\{y:A_m(y)\le a m\}
 \le (1+o(1))\exp[(2\varepsilon+A a)Q].                                \tag{6}
```
Suppose $`l\ne0`$ and $`A_{2m}(l)\le a/H`$. With fresh independent fair differences form $`Y=l\sum_{j\in S}(B_j-B'_j)x^j`$. Every atom has mass at most $`2^{-b}`$ by conditioning on the primed bits. At coordinate $`i`$, the distance of $`Yx^i/p`$ to the nearest integer is at most the absolute value of the signed sum of the centered representatives of $`lx^{i+j}/p`$. The differences are independent, centered, and have variance $`1/2`$, so
```math
 \mathbb E A_m(Y)\le\tfrac12\sum_{j\in S}A_m(lx^j)
       \le ba/(2H)\le a m/2 .
```
At least half the mass would belong to the set in (6). Choose $`\varepsilon`$ so small that $`2\varepsilon<c_0\ln2/12`$, then $`A`$, then $`a`$ so small that $`2\varepsilon+A a<c_0\ln2/6`$. Equation (6) gives fewer than $`2^{b-1}`$ possible values, a contradiction. In particular every nonzero frequency satisfies
```math
                      F_{2m}(l)\le e^{-a/H}.                             \tag{7}
```

Put $`v_j=u_j-1/p`$ and $`V(z)=\sum_{j\ge0}v_jz^j`$. The coefficients are nonnegative decreasing averages of nonprincipal Fourier products. The Fourier action of $`D`$ permutes the nonprincipal characters with the cosine-squared weights, so (7) bounds the operator norm of its $`2m`$th power on mean-zero functions. Consequently the full nonprincipal determinant has no zero in $`|z|\le e^{c/Q}`$ when $`c<a/4`$. On this disk $`|V'(z)|\ll H^{-2}`$. Indeed through time $`m`$ sum the native bound $`j\,2^{-c_0Hj}e^{cj/Q}`$. For $`j=m+2mk+s`$ with $`0\le s<2m`$, use $`v_j\le v_m e^{-ak/H}`$. The remaining derivative sum is bounded by a polynomial in $`Q/H`$ times $`\exp[-c_1 Q+3c/H]=o(1)`$, summing a geometric series with ratio at most $`e^{-a/(2H)}`$. Dobrowolski's bound ensures $`1/H\ll(\ln Q)^3`$.

On the unit circle away from $`z=1`$, the first-return identity gives $`|V(z)+1/[p(1-z)]|\ge1/2`$ by radial limits: the generating function of first returns has modulus at most one inside the circle. When $`|1-z|\ge p^{-1/2}`$ this yields $`|V(z)|\ge1/2-p^{-1/2}`$. Closer to one use $`V(1)\ge1-1/p`$ and the derivative estimate. Radial extension to $`1\le|z|\le e^{c/Q}`$ changes $`V`$ by at most $`O(1/(QH^2))=o(1)`$, giving $`|V(z)|\ge1/3`$ there. A reciprocal eigenvalue in this annulus must be a zero of $`J(z)=1/p+(1-z)V(z)`$, hence satisfies $`|1-z|\le3/p`$. On that small circle replacing $`V(z)`$ by $`V(1)`$ changes $`J`$ by $`O(p^{-2}H^{-2})`$, whereas $`|1/p+(1-z)V(1)|\ge(2-o(1))/p`$. Rouché's theorem counts one simple zero. The nonnegative substochastic matrix has spectral radius at most one, so its unique eigenvalue in (5) is its Perron root. [Zero-hole cofactor and first-return identity](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#counting-zeros-of-the-punctured-cofactor)
