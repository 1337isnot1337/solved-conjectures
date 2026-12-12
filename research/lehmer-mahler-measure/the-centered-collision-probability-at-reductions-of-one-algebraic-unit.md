# The centered collision probability at reductions of one algebraic unit

Let $`\alpha`$ be a fixed nontorsion algebraic unit, let $`H=\ln M(\alpha)`$, and let $`u_j(\alpha)`$ be the probability that two independent fair binary sums on $`1,\alpha,\ldots,\alpha^{j-1}`$ agree. Write $`h=\lim_j -j^{-1}\ln u_j(\alpha)`$. For a prime-field reduction $`x`$ of $`\alpha`$ write $`v_j(p,x)=u_j(x)-1/p`$. These nonnegative numbers measure the excess over the uniform collision probability. At $`\alpha`$ the expanding-conjugate stride and the conjugate box give $`0<h\le\min(H,\ln2)`$.

Fix $`0<b<h`$. There are $`a>2/H`$ and $`c>0`$ such that, outside $`O_{\alpha,b}(X^{1-c})`$ primes in $`X<p\le2X`$, every reduction at each remaining prime satisfies

```math
             0\le v_j(p,x)\le e^{-bj}
             \qquad(1\le j\le\lceil a\ln X\rceil).                      \tag{1}
```

One can take $`a`$ arbitrarily close to $`2/H`$ from above. For $`2h>H`$ the endpoint of this estimate lies strictly beyond the collision mixing time $`(\ln p)/h`$. In particular, for each fixed $`0<w\le2/H`$, at time $`j=\lceil w\ln p\rceil`$ the centered probability is at most $`p^{-wh+o(1)}`$ in density. Up to $`wh<1`$ this is an equality on the logarithmic scale, since reduction preserves all native collisions and $`u_j(\alpha)=e^{-(h+o(1))j}`$. The estimate above stationarity is what permits the spectral continuation below. [Earlier total-variation cutoff and rectangular additive sieve](total-variation-cutoff-at-degree-one-primes-of-a-fixed-algebraic-unit.md)

## The finite-field estimate before and after saturation

Let $`d`$ be the degree of $`\alpha`$. In its Minkowski embedding, the native endpoint law $`\nu_j`$ lies in a box with coordinate radii at most $`O_\alpha((1+j)\max(1,|\sigma\alpha|^j))`$. Count a complex coordinate twice when multiplying the radii. The volume factor is at most $`C_\alpha(1+j)^d e^{Hj}`$. For an odd prime $`p`$ and each nonzero frequency $`l`$, put

```math
 F_j(l)=\prod_{0\le i\lt j}\cos^2(\pi l x^i/p).
```

This is the squared absolute Fourier transform of the reduced law, and Parseval gives $`p v_j(p,x)=\sum_{l\ne0} F_j(l)`$. Apply the rectangular additive large sieve to the native probabilities, whose squared sum is $`u_j(\alpha)`$. Outside the finitely many index and ramification primes each root corresponds to a distinct degree-one prime ideal. Thus for every $`j\ge1`$ at all sufficiently large $`X`$,

```math
 \sum_{X\lt p\le2X}\ \sum_{x:\,P_\alpha(x)=0}p\,v_j(p,x)
 \ll_\alpha \big[X^2+(1+j)^d e^{Hj}\big]u_j(\alpha),                   \tag{2}
```

where $`P_\alpha`$ is the minimal polynomial, and the inner roots are in $`\mathbb F_p`$. The sieve bound for arbitrary coefficients follows by separation in the trace dual and Poisson summation. Removing the trivial character before summing is essential to (2). [Rectangular additive large sieve, equation (2)](total-variation-cutoff-at-degree-one-primes-of-a-fixed-algebraic-unit.md#a-rectangular-additive-large-sieve) · [Huxley's number-field large sieve](https://doi.org/10.1112/S0025579300002540)

Write $`Q=\ln X`$ and $`\Delta=h-b>0`$. Supermultiplicativity of $`u_j(\alpha)`$ gives $`u_j(\alpha)\le e^{-hj}`$ at every length. Choose $`c_0>0`$ small enough that every nonzero native signed difference of length $`j\le c_0 Q`$ has nonzero integral norm of absolute value at most $`j^d e^{Hj}<X`$. Its reduction cannot vanish, so (1) already holds there. At a fixed longer length, (2) bounds the number of failing primes by

```math
 C_\alpha X e^{-\Delta j}
             \left[1+(1+j)^d e^{Hj-2Q}\right].                           \tag{3}
```

Take $`a>2/H`$ sufficiently close to $`2/H`$ that $`Ha-2<c_0\Delta/2`$. For $`c_0Q\le j\le\lceil aQ\rceil`$ the bracket absorbs at most half the exponent saving, up to a fixed power of $`1+Q`$. Summing over these lengths proves (1) at all remaining roots simultaneously.

For the spectral conclusion we require one further estimate. Suppose constants $`s>h`$, $`r\in\mathbb N`$ and $`t>0`$ satisfy $`\gamma-ts>H/2`$ in the fixed-source Gaussian pressure bound. The separation and Haar-measure estimate there gives $`\max_{l\ne0}F_T(l)\le e^{-sT}`$ at $`T=\lceil aQ\rceil`$ for every $`a>2/H`$ sufficiently close to $`2/H`$, outside a power-saving number of primes. We can therefore use exactly the same width in both estimates. This condition holds for Lehmer's degree-ten Salem number with $`s=.19`$, and for every sufficiently small positive $`H`$ with the absolute choice $`s=1/64`$. [Fixed-source pressure criterion, equations (1)–(4)](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#a-separated-family-of-prime-characters)

## The non-Perron radius and the count near its positive edge

Let $`h=\lim_j-j^{-1}\ln u_j(\alpha)>0`$ and suppose the character estimate above holds with some $`s>h`$. Positivity of $`h`$ also follows by choosing a fixed stride whose powers grow by a factor at least two in an expanding embedding. Write $`K_x`$ for the difference matrix $`D_x`$ with the row and column of zero deleted, and $`\rho_2(K_x)`$ for the largest eigenvalue modulus after removing one Perron eigenvalue. On the degree-one reductions, in density over the rational primes and simultaneously in the marked root,

```math
                         \rho_2(K_x)\longrightarrow e^{-h}.
```

There is a local count at that specific point of the complex plane. For every sufficiently small fixed $`\delta>0`$, outside $`O_{\alpha,\delta}(X^{1-c_{\alpha,\delta}})`$ primes in $`X<p\le2X`$,

```math
 \#\{\lambda\in\mathop{\mathrm{spec}}K_x:|\lambda-e^{-h}|<\delta\}
                     \asymp \frac{\delta\ln p}{H}.
```

The count uses algebraic multiplicity, and all these eigenvalues are nonreal. The comparison constants are absolute. Both the admissible radius and the prime threshold may depend on the source, and the prime threshold may also depend on the fixed radius. The assertion takes $`p`$ large after fixing $`\delta`$.

Here are the inputs from the centered estimate. For every fixed $`0<b<h`$ one can choose $`T`$ between $`2\ln X/H`$ and $`3\ln X/H`$, just above $`2\ln X/H`$, so that outside the stated exceptional set $`v_j=u_j(p)-1/p\le e^{-bj}`$ through $`T`$ and $`\max_{\xi\ne0} F_T(\xi)\le e^{-sT}`$. Indeed at short widths the native partition is exact and $`u_j(\alpha)\le e^{-hj}`$ by supermultiplicativity; on the remaining widths the rate margin $`h-b`$ absorbs the divisor-sieve cost and the enlargement of $`T`$. For $`0\le j<T`$, Fourier positivity gives
```math
                       v_{kT+j}\le e^{-ksT}v_j .
```
Consequently $`V_p(z)=\sum_{j\ge0}v_j z^j`$ converges locally uniformly to $`U_\alpha(z)=\sum_{j\ge0}u_j(\alpha)z^j`$ on $`|z|<e^h`$ on the appropriate retained primes for each compact set. The finite coefficients converge there coefficient by coefficient, and the block estimate majorizes the tails. Native first-return probabilities $`f_j\le u_j(\alpha)`$ give $`U_\alpha(z)(1-\sum_{j\ge1} f_j z^j)=1`$ throughout the same disk.

For $`|z|<e^s`$ the zero-entry cofactor
```math
 J_p(z)=p^{-1}+(1-z)V_p(z)=
       \frac{\det(I-zK_x)}{\det(I-zD_x)/(1-z)}
```
has precisely the reciprocal punctured eigenvalues as its zeros. The denominator has no zero there because the norm of $`D_x^T`$ on nonconstant Fourier frequencies is at most $`e^{-sT}`$. The limiting cofactor $`(1-z)U_\alpha(z)`$ has just its simple zero at one in $`|z|<e^h`$. Rouché's theorem on each interior circle of radius greater than one therefore leaves just the Perron zero; it is real since $`(z-1)V_p(z)`$ increases strictly for $`1<z<e^s`$ and exceeds $`1/p`$ at $`1+2/p`$. This proves the upper bound for the limiting non-Perron radius. [Cofactor and Bowen-window estimates](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#counting-zeros-of-the-punctured-cofactor)

Put $`R=e^h`$, so $`1<R\le2`$. Work first in the reciprocal coordinate and fix $`0<d_0<\min(R-1,e^s-R,1)/20`$. Choose $`b=h-d_0/10`$, decreasing the upper bound for $`d_0`$ if necessary. On $`|z-R|\le5d_0`$ the preceding block estimate gives
```math
 \ln |J_p(z)|\le C d_0T+O(\ln(2T))+O_{\alpha,d_0}(1).
```
Indeed $`\ln |z|-b\le C d_0`$ wherever $`|z|>1`$ in this disk, since $`R\ge1`$. Sum the $`T`$ initial terms, then the geometric block ratio $`(|z|e^{-s})^T`$. The coefficient $`C`$ is absolute. Jensen's formula centered at $`R-d_0`$ on a disk of radius $`4d_0`$ now bounds the zero count in $`|z-R|<d_0`$ by $`O(d_0 T)`$. At the center $`J_p`$ tends to $`(1-R+d_0)U_\alpha(R-d_0)\ne0`$, so its log is bounded for the fixed source and radius. This latter convergence can use a second, slightly shorter or longer cutoff on the same dyad; finitely many exceptional sets may be combined.

For the reverse estimate take $`z_+=R+d_0/3`$ and $`j=\lfloor(\ln p)/(2h)\rfloor`$. By preservation of native collisions, $`v_j\ge e^{-(h+o_\alpha(1))j}-1/p`$. Since $`1<R\le2`$, one has $`\ln z_+-h\ge c d_0`$ with absolute $`c>0`$. The single $`j`$-th term in $`V_p(z_+)`$ and positivity of all terms give
```math
                     \ln |J_p(z_+)|\ge c' d_0T .
```
Here $`j/T\ge 1/7`$ for large primes by $`h\le H`$; the threshold may depend on $`\alpha,d_0`$ to absorb the native rate error and the factor $`z_+-1`$.

Rescale $`z=R+d_0 w`$ to the unit disk in $`w`$. For the zeros there divide $`J_p(R+d_0 w)`$ by their finite Blaschke product $`L_p(w)`$. The logarithm of the quotient modulus, divided by $`d_0T`$, is harmonic and bounded above by an absolute constant for sufficiently large primes by the boundary estimate. On a fixed closed subdisk about $`w=-2/3`$ of radius $`1/12`$, the limiting cofactor is nonzero because $`1<|R+d_0w|<R`$. Its unnormalized logarithm is bounded on that subdisk for each fixed source and radius. If the zero count were $`o(d_0T)`$, the normalized harmonic functions would tend to zero in $`L^1`$ there: the integral of each disk Green function $`-\ln |(w-a)/(1-\bar a w)|`$ on the subdisk is uniformly bounded for $`|a|<1`$. Harnack compactness and uniqueness of harmonic continuation then give local convergence to zero everywhere in the unit disk. At $`w=1/3`$ this contradicts the preceding lower bound and $`|L_p|\le1`$. This also gives a common positive lower coefficient: otherwise choose a sequence of fixed sources and radii with arbitrarily small normalized counts at arbitrarily large retained primes, taking each prime past the source- and radius-dependent thresholds so that the unnormalized logarithm bound on the left subdisk is $`o(d_0T)`$. The unit disk, the left subdisk and both normalized bounds are independent of the choices.

Reciprocation compares the disk about $`e^{-h}`$ with disks about $`R`$ of radii bounded above and below by absolute multiples of $`\delta`$, since $`1<R\le2`$. Shrink the admissible $`\delta`$ accordingly. The only positive real cofactor zero in $`(1,e^s)`$ is near one, outside these disks; real negative zeros lie outside them as well. This proves the local count and the complementary lower bound for the limiting spectral radius.

## Resolution on one set of primes

Under the same strict pressure condition $`s>h`$, put $`Q=\ln X`$ and $`R=e^h`$. Fix $`B\ge2`$. Outside $`O_{\alpha,r,t,s,B}(X/Q^B)`$ primes in each dyad, on one set independent of the radius and simultaneously in every marked root, one has
```math
 \rho_2(K_x)=e^{-h}+O_{\alpha,r,t,s,B}\!\left(\frac{\ln Q}{Q}\right).
```
The local count above holds on these primes for every choice of sufficiently small radii $`\delta=\delta(p)`$ satisfying $`\delta Q/\ln Q\to\infty`$, with the same comparison scale $`\delta Q/H`$.

Use $`T=\lceil(2Q+C_\alpha)/H\rceil`$. The trace-dual separation used in the pressure argument only requires $`e^{TH}>C'_\alpha X^2`$: the norm lower bound for a nonzero difference is $`\gg_\alpha X^{-2}`$ and its upper bound inside the small fixed box is $`\ll_\alpha e^{-TH}`$. Thus a fixed $`C_\alpha`$ suffices. At this width the strict pressure margin still gives $`\max_{l\ne0}F_T(l)\le e^{-sT}`$ outside $`O_{\alpha,r,t,s}(X^{1-c})`$ primes. In (2) the volume factor through $`T`$ is $`O_\alpha(X^2Q^d)`$. For $`A=d+B+3`$, Markov's inequality and $`u_j(\alpha)\le e^{-hj}`$ give $`v_j\le Q^A e^{-hj}`$ simultaneously for $`1\le j\le T`$: summing the exceptional counts costs $`O_\alpha(XQ^{d+1-A})`$. The geometric block estimate then gives $`v_j\le Q^A e^{-hj}`$ at every $`j`$ since $`s>h`$.

Here is the uniform interior comparison in the reciprocal coordinate. Choose $`J=\lfloor c_\alpha Q\rfloor`$ so small that the native partition is exact for $`j<J`$ and $`R^J\le X^{1/3}`$. For $`0<y<\min(1,R-1)/10`$ and $`|z|\le R-y`$, summing the exact difference $`-1/p`$ before $`J`$ and the geometric majorant after it gives
```math
 |V_p(z)-U_\alpha(z)|\ll_\alpha QX^{-2/3}
                  +Q^A y^{-1}\exp(-c'_\alpha y Q).
```
This tends to zero uniformly when $`yQ/\ln Q\to\infty`$. Renewal gives $`1/2\le|U_\alpha(z)|\le R/y`$ there: its first-return series has absolute value at most its value at $`|z|`$, which is strictly less than one, and $`u_j(\alpha)\le R^{-j}`$. In particular the Perron zero is the only zero through each such circle $`|z|=R-y`$, by Rouché.

In the rescaled disk argument take $`d_0 Q/\ln Q\to\infty`$. The local log-majorant on $`|z-R|\le5d_0`$ is now $`C d_0T+O_{\alpha,r,t,s,B}(\ln Q)`$, using the polynomial factor $`Q^A`$ in the first block. The left subdisk and the Jensen center satisfy $`|z|\le R-cd_0`$ and are bounded away from $`1`$ for this fixed source. The preceding comparison bounds $`|\ln|J_p(z)||`$ there by $`O_\alpha(1+\ln(1/d_0))=o(d_0T)`$. On the positive side one has $`u_j(\alpha)\ge e^{-hj}(2+j)^{-O_\alpha(1)}`$. This follows by halving a bridge, bounding the number of possible intermediate integral states by a fixed polynomial, and iterating at dyadic lengths. At $`j=\lfloor(\ln p)/(2h)\rfloor`$ the lower log bound at $`R+d_0/3`$ therefore loses only $`O_\alpha(\ln Q)`$. Jensen and the Blaschke argument now apply on the same retained primes to every such moving radius. [Native finite-length collision bound](when-two-binary-affine-walks-first-meet-again.md#an-exponentially-small-loss-in-the-radical-degree)

Finally, if the absolute modulus error divided by $`(\ln Q)/Q`$ were unbounded, extract a subsequence on which that ratio tends to infinity. An outward deviation contradicts the interior Rouché estimate on a circle at a comparable distance inside $`R`$. An inward deviation contradicts the positive lower count at a radius less than half that deviation about $`e^{-h}`$. This proves the asserted error bound without claiming a counting asymptotic at a prescribed constant multiple of $`(\ln Q)/Q`$.

## What the spectral gap measures for a growing prefix

Let $`Q=\ln X`$, $`L_*=\lfloor Q/(100\ln(2Q))\rfloor`$, and $`s_0=1/64`$. Take precisely the good primes of the simultaneous growing-prefix estimate. These omit $`O(X^{2/3})`$ rational primes per dyad. Suppose $`x\in\mathbb F_p^\times`$ has order greater than $`\sqrt p`$, and for some $`1\le L\le L_*`$ its first $`L`$ powers have at most $`e^{L/2}`$ distinct binary sums. The prefix lifts to a root $`\alpha`$ of a monic irreducible factor of a nonzero signed difference, with $`d=\deg\alpha<L`$ and $`0<H=\ln M(\alpha)<\ln2`$. For every such mark and host on the same prime set, with absolute comparison constants,
```math
                        1-\rho_2(K_x)\asymp H .
```
For $`H\le s_0/40`$ there are $`\asymp\ln p`$ nonreal eigenvalues in $`|1-\lambda|<6H`$, counted with algebraic multiplicity. In particular the lower gap is unconditionally $`\gg(\ln\ln(10+L)/\ln(10+L))^3`$. [Simultaneous prefix lifting and the common exceptional set](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#one-common-prime-set-for-growing-prefixes)

For the lower gap, the native character integral with $`r=t=1`$ gives $`u_j(\alpha)\le e^{-Hj/8}`$. Indeed the exponent is $`\gamma(H)=\ln(D_{1/\sqrt2}/D_{e^{-H}/\sqrt2})`$. Its derivative is $`\mathbb E_v[k^2]/v^2`$ for the integer Gaussian of parameter $`v=e^{-H}/\sqrt2`$. The two terms at $`k=\pm1`$ and $`D_{1/\sqrt2}<2`$ give $`\gamma'(H)\ge y e^{-y/2}\ge8e^{-4}>1/8`$ with $`y=v^{-2}\in[2,8]`$. [Native character integral](when-a-fixed-algebraic-unit-forces-logarithmically-many-punctured-eigenvalues.md#a-separated-family-of-prime-characters)

Put $`m=\lfloor Q/(4H)\rfloor`$ and $`T=\lceil9Q/(4H)\rceil`$. The degree bound on $`1/H`$ above gives $`1/H\ll(\ln Q)^3`$. Thus $`d\ln(Cm)\le(.01+o(1))Q`$ for every fixed $`C\ge1`$, uniformly. At lengths $`j\le m`$ every nonzero signed difference has integral norm bounded by $`j^d e^{Hj}<p`$, so $`v_j=u_j(\alpha)-1/p`$. For $`m<j<T`$ we have $`v_j\le u_m(\alpha)\le e^{-Hm/8}`$ by Fourier monotonicity. Beyond $`T`$ we have $`v_{kT+j}\le e^{-ks_0T}v_j`$ for $`0\le j<T`$ on the common prime set.

Take $`a=1/1024`$ and $`|z|=e^{aH}`$. Summing the short error costs at most $`(m+1)e^{aHm}/p`$. The intermediate reduced terms cost at most $`T\exp(aHT-Hm/8)`$, and the native tail costs $`O(H^{-1})\exp[-(1/8-a)Hm]`$. The remaining reduced blocks cost at most $`T e^{aHT}/(e^{(s_0-aH)T}-1)`$. Therefore $`|V_p-U_\alpha|\le\exp(-cQ)`$ on the circle for an absolute $`c>0`$ and sufficiently large $`X`$. Native renewal gives $`|U_\alpha|\ge1/2`$ throughout this disk. On its boundary $`|1-z|\ge e^{aH}-1\ge aH`$. Rouché leaves exactly the Perron zero in the disk, since $`aH<s_0`$ and $`J_p=p^{-1}+(1-z)V_p`$. This proves $`\rho_2(K_x)\le e^{-aH}`$.

For the other direction it suffices to consider $`H\le s_0/40`$, since $`1-\rho_2\le1`$. The native support at $`m`$ has size at most $`(Cm)^d e^{Hm}`$ with absolute $`C`$. At each real or complex embedding cover the endpoint interval or disk by boxes of diameter less than one. Any two distinct endpoints in a common product box would differ by a nonzero algebraic integer of absolute norm below one. The bound follows by multiplying the coordinate counts, with complex places counted twice. Cauchy–Schwarz gives $`v_m\ge e^{-.28 Q}`$ for all sufficiently large $`X`$. In the disk $`z=1+H+4Hw`$, $`|w|\le1`$, the block bound gives $`\ln |J_p|\le C'Q`$ with an absolute constant. At $`w=1/2`$ the positive $`m`$-th term and $`\ln(1+3H)>2.9H`$ give $`\ln|J_p|>.4Q`$. On the fixed subdisk $`|w+2/3|\le1/12`$ one has $`|z|\le1-4H/3`$ and $`|1-z|\gg H`$. Here $`J_p=(1-z)\sum_j u_j(x)z^j`$. The finite-state renewal identity bounds its logarithmic modulus in absolute value by $`O(1+|\ln H|)=o(Q)`$ uniformly. If the number of zeros divided by $`Q`$ could tend to zero, the same Blaschke and Harnack argument on the unit disk in $`w`$ would give a harmonic limit identically zero, contradicting the bound at $`w=1/2`$. Hence the disk contains $`\gg Q`$ zeros, only one of which can be real. They map into $`|\lambda-1|<6H`$. Conversely, the reciprocal image of that eigenvalue disk lies in $`|z-(1-H)|<8H`$. Jensen at $`1-H`$ with outer radius $`16H`$ gives $`O(Q)`$ zeros there, because $`|J_p(1-H)|\ge H/2`$ and the block bound gives $`\ln\max|J_p|=O(Q)`$ inside the outer circle. This proves the count and the upper gap.

Consequently, fix any prescribed integer $`L(p)\to\infty`$ up to $`L_*`$, using dyads $`X=2^j`$. Lehmer's conjecture is equivalent to the existence of $`\varepsilon>0`$ such that, on a density-one set of primes, every mark of order above $`\sqrt p`$ passing this single prefix test has $`\rho_2(K_x)\le1-\varepsilon`$. Under a Mahler gap the lower spectral bound just proved gives this conclusion. Conversely, any fixed nontorsion unit of sufficiently small positive $`H`$ passes all sufficiently long prefixes by its native support bound. It occurs as a host because all the native collisions reduce at every marked root, and at least one nonzero native difference exists for each sufficiently long prefix. Its reductions of order greater than $`\sqrt p`$ occur on a positive proportion of each large dyad. Removing the common exceptional primes preserves that proportion. The upper spectral bound $`1-\rho_2\ll H`$ on these marks contradicts any proposed uniform gap if arbitrarily small $`H`$ exist. [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)
