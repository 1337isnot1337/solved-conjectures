# When repeated fair binary words have the homogeneous Gaussian profile

Let $`P=\sum_{i=0}^d P_iT^i`$ be the monic irreducible polynomial of a nontorsion algebraic unit $`\alpha`$, and let $`x`$ be any root modulo a prime $`p`$. For $`n\ge d`$, let $`\nu_n`$ be the law of $`\sum_{i=0}^{n-1} B_i x^i`$ for independent fair bits. The probability that two independent sums of $`k`$ such words agree is

```math
 C_{n,k}=\sum_{a\in\mathbb F_p}\nu_n^{*k}(a)^2.
```

Write $`W=\sum |P_i|`$, $`H=\ln M(P)`$, and let $`u`$ count the roots of $`P`$ on the unit circle, counting both members of each complex pair. Repeating the same sites $`k`$ times gives integer carries. Their contribution to the collision probability can be bounded relative to the Gaussian sum of the solutions with zero carries. For a fixed polynomial, logarithmically many copies suffice at every reduction. The golden ratio requires this order of repetition. A unit-circle conjugate gives a smaller sufficient number of copies.

## A finite comparison at every prime

On $`\mathbb R^n`$ put $`(Dy)_j=\sum_{i=0}^dP_i y_{j+i}`$ for $`0\le j\lt n-d`$, and $`S=\ker D`$. Its first $`d`$ coordinates parametrize $`S`$. In $`S`$ take the lattice $`\Lambda`$ whose initial coordinates belong to $`\mathbb Z^d+p^{-1}\mathbb Z(1,x,\ldots,x^{d-1})`$, using integer lifts. The recurrence gives $`v_i\equiv h x^i/p\bmod1`$ for one common $`h\in\mathbb F_p`$ and all coordinates of every $`v\in\Lambda`$. Set $`\ell_i=(\mathrm{pr}_S)_{ii}`$, where the projection is orthogonal, and $`\Theta_k=\sum_{v\in\Lambda}e^{-\pi^2 k\|v\|_2^2}`$. With an absolute $`C`$, for every $`k\ge1`$ one has

```math
 1-\frac Ck\sum_{i=0}^{n-1}\ell_i^2
 \ \le\ \frac{p C_{n,k}}{\Theta_k}
 \ \le\ \left(\sum_{a\in\mathbb Z}e^{-\pi^2 k a^2/W^2}\right)^{n-d}.
 \tag{1}
```

This includes $`n=d`$, with upper bound one. Since $`0\le\ell_i\le1`$ and $`\sum_i\ell_i=d`$, both errors vanish, for example, whenever $`d/k\to0`$ and $`(n-d)e^{-\pi^2 k/W^2}\to0`$.

For a Fourier frequency $`h`$ let $`y_i`$ be the centered representative of $`hx^i/p\bmod1`$. Parseval gives $`pC_{n,k}=\sum_h\prod_i\cos^{2k}(\pi y_i)`$. Each carry vector $`c=Dy`$ is integral. The phases with a prescribed $`c`$ are contained in one affine translate of $`\Lambda`$. Its perpendicular displacement $`z_c`$ from $`S`$ satisfies $`Dz_c=c`$, hence $`\|z_c\|\ge\|c\|/W`$ by the convolution norm bound. The Gaussian mass of any shift inside $`S`$ is at most its mass at zero by Poisson summation. Using $`\cos^2(\pi y)\le e^{-\pi^2 y^2}`$ on the centered interval and summing over integer $`c`$ gives the upper bound.

For the reverse inequality, vectors of $`\Lambda`$ with $`\max_i|v_i|\le1/4`$ give distinct frequencies. On this box $`-\ln\cos^2(\pi y)\le\pi^2 y^2+C y^4`$. Each product is at least $`e^{-\pi^2k\|v\|^2}(1-Ck\sum_i v_i^4)`$, and outside the box the latter expression is nonpositive if $`C\ge256`$. Under the normalized lattice Gaussian, completing the square and using the same shifted-mass bound gives $`\mathbb E e^{t v_i}\le e^{t^2\ell_i/(4\pi^2k)}`$. Integrating its two-sided tail gives $`\mathbb E v_i^4\ll\ell_i^2/k^2`$, proving (1).

Site $`i`$ may have its own positive integer number $`k_i`$ of repetitions. Use the Gaussian $`e^{-\pi^2\sum_i k_i v_i^2}`$ and let $`\ell_i`$ be the diagonal of the projection onto $`\mathrm{diag}(\sqrt{k_i})S`$. Then the lower error in (1) becomes $`C\sum_i\ell_i^2/k_i`$. The upper bound is the product of the one-dimensional sums in (1), with $`k`$ replaced in factor $`j`$ by $`m_j=\min_{i:P_i\ne0}k_{i+j}`$. Indeed, weighted Cauchy–Schwarz gives $`\sum_j m_j(Dy)_j^2\le W^2\sum_i k_i y_i^2`$ for every $`y`$. This bounds the least weighted norm of every affine carry class.

## The size of the Gaussian term

Put $`V_n=e^{nH}n^{u/2}`$. Uniformly over all reductions, widths $`n\ge d`$ and $`k\ge1`$,

```math
 \Theta_k\asymp_P 1+\frac{p}{V_n k^{d/2}},\qquad
 1\ll_P \frac{C_{n,k}}{p^{-1}+(V_n k^{d/2})^{-1}}
 \ll_P \exp(C_P n e^{-c_P k}).
 \tag{2}
```

Here are the lattice details. In $`K=\mathbb Q(\alpha)`$ set $`O=\mathbb Z[\alpha]`$ and $`I=\ker(O\to\mathbb F_p)`$. The trace pairing identifies $`\Lambda`$ with $`I^\vee=\{t:\mathrm{Tr}(tI)\subseteq\mathbb Z\}`$ via $`v_i=\mathrm{Tr}(t\alpha^i)`$. In real coordinates a full block of $`d`$ traces starting at $`j`$ is the fixed invertible Vandermonde matrix applied to $`((\sigma t)(\sigma\alpha)^j)_\sigma`$. Summing complete disjoint blocks compares $`\|v\|^2`$ above and below with $`\sum_\sigma|\sigma t|^2\sum_{i<n}|\sigma\alpha|^{2i}`$, with indices $`0\le i\lt n`$. The last incomplete block costs a fixed factor. The determinant of this scaling is comparable to $`V_n`$, counting the two real dimensions at a complex embedding. The resulting lattice has covolume comparable to $`V_n/p`$. Choose a fixed integer $`a>0`$ with $`aO^\vee\subseteq O`$. For $`0\ne t\in I^\vee`$, one has $`atI\subseteq O`$, so $`p|N(at)|\ge1`$. The arithmetic–geometric mean inequality gives minimum length $`\gg_P (V_n/p)^{1/d}`$. Minkowski's second theorem gives $`d`$ independent vectors of length $`\ll_P (V_n/p)^{1/d}`$, hence also a covering radius of that order. [Trace coordinates for the phases](the-best-spectral-gap-of-several-dilated-power-lists.md#trace-coordinates-for-the-phases)

Packing gives the first upper bound in (2). The zero term and the zero term after Poisson summation give its lower bound. For the lower bound on $`C_{n,k}`$ even when $`k`$ is small, restrict to $`\|v\|\le c/\sqrt k`$ with a fixed small $`c`$. These frequencies are distinct and their cosine products are bounded below. The ball contains $`\gg_P1+p/(V_n k^{d/2})`$ vectors by the covering-radius bound when its radius exceeds twice that bound, and by the origin otherwise. Equation (1) gives the remaining upper bound.

There is also an inequality for a single longer binary word. For $`N\ge km`$ and $`m\ge d`$, split its first $`km`$ sites into $`k`$ intervals of width $`m`$. Hölder in the common frequency with exponent $`k`$ on each factor gives $`C_{N,1}\le C_{m,k}`$, since multiplication by each $`x^{jm}`$ permutes the frequencies. Thus

```math
 -\ln C_{N,1}\ \ge
 \min\{\ln p,\ mH+(u/2)\ln m+(d/2)\ln k\}
 -O_P(1+m e^{-c_P k}).
 \tag{3}
```

The height term here is proportional to the width of one interval. The estimate permits $`H`$ to be arbitrarily small as the source varies.

## The golden ratio requires logarithmically many copies

Take $`\phi=(1+\sqrt5)/2`$, $`\psi=-1/\phi`$ and $`P=T^2-T-1`$. There are fixed positive constants $`c,C`$ such that at every reducing prime and for every $`n\ge2`$, $`k\ge1`$,

```math
 C_{n,k}\ \ge\ \frac{c}{k\phi^n}
       (1+e^{-Ck})^{\lfloor(n-2)/L\rfloor},
 \tag{4}
```

with a fixed positive integer $`L`$. At $`n=\lceil\log_2p\rceil`$ we have $`k\phi^n=o(p)`$ for $`k=O(\ln n)`$. Hence $`pC_{n,k}/\Theta_k\to\infty`$ for $`1\le k\le c_1\ln n`$ with sufficiently small fixed $`c_1>0`$. Equation (1) gives convergence to one for $`k\ge C_1\ln n`$ with sufficiently large fixed $`C_1`$. Both assertions apply to marks of order greater than $`\sqrt p`$, which are available for this fixed unit on a positive proportion of the primes in every sufficiently large dyadic interval. [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

To prove (4), first use the unreduced sum in $`O=\mathbb Z[\phi]`$. Fourier inversion for the additive lattice $`O`$ integrates the cosine product over the first two phases on the torus with normalized Haar measure. The subsequent phases follow the recurrence modulo one. The bilateral real sequence

```math
 g_i=-\phi^{i-1}/\sqrt5\quad(i\le1),\qquad
 g_i=-\psi^{i-1}/\sqrt5\quad(i\ge1)
```

satisfies $`Dg=\mathbf1_{\{0\}}`$, has supremum $`1/\sqrt5`$ and decays exponentially at both ends. Choose $`L`$ so large that any sum of translates of $`g`$ with centers $`L`$ apart has supremum at most $`0.48`$. This follows by keeping the nearest center and bounding the rest by the geometric tails. From the multiples of $`L`$ in $`[0,n-2)`$ choose any subset $`J`$ and put $`v_i=\sum_{j\in J}g_{i-j}`$. Young's inequality gives $`\|v\|^2\le\|g\|_1^2 |J|`$. Perturb this sequence on the window by all $`h\in S`$ of norm $`\|h\|\le c/\sqrt k`$ with $`c<0.01`$. All phases stay inside the centered interval and the carry support is exactly $`J`$. Modulo one on the first two coordinates, these patches are injective and distinct patches are disjoint, since the phase path and its carries are determined by its first two phases. The Vandermonde norm estimate in (2) gives each patch area $`\asymp\phi^{-n}/k`$. On the patch the cosine product is $`\ge e^{-Ck|J|-C}`$ since $`-\ln\cos^2(\pi y)\ll y^2`$ for $`|y|\le0.49`$. Summing all choices proves the native lower bound. Reducing modulo $`p`$ preserves every native equality, proving (4) without an approximation of individual patches.

## A unit-circle conjugate reduces the required number of copies

For each fixed $`P`$ with $`u>0`$ there is $`c_P>0`$ such that, as $`n\to\infty`$, at every reduction simultaneously,

```math
 k\ \ge\ \ln(2n)\exp(-c_P\log^* n)
 \quad\Longrightarrow\quad p C_{n,k}/\Theta_k\longrightarrow1.
 \tag{5}
```

Here $`\log^*`$ counts iterated natural logarithms down to one. We use the finite boundary estimate for an integer carry sequence. If the centered phases on a window have squared norm at most $`A`$, every nonzero carry is within $`L(P,A)+d`$ of one end, with $`\log^* L(P,A)\le C_P\ln(2+A)`$. The qualitative statement follows by translating a nonzero carry increasingly far from both ends and extracting a bilateral centered limit of finite squared norm. Its integer carry sequence has finite support, with Laurent polynomial $`m`$ as its Fourier transform. Square integrability of $`m/P`$ forces cancellation at a unit-circle root. Irreducibility and monicity give $`m/P\in\mathbb Z[T,T^{-1}]`$, so the centered limit is identically zero, a contradiction. The effective bound is proved in (7) of the [finite boundary estimate](the-best-spectral-gap-of-several-dilated-power-lists.md#an-effective-lower-bound-at-the-neutral-critical-point).

For $`A\ge1`$ let $`R=2\lceil L(P,A)+d+2\rceil`$. Partition the carry sites into bins of length $`R`$, with a possibly shorter last bin. Exempt the first bin and the last two. If any other bin is occupied, extend it by $`R`$ phase positions on both sides. This interval lies in the phase window, and its squared norm exceeds $`A`$ by the boundary estimate. The enlarged intervals cover every phase position at most four times. Thus if $`j`$ nonexempt bins are occupied, $`\|y\|^2\ge Aj/4`$. A nonzero carry always implies $`\|y\|^2\ge W^{-2}`$. For large $`n/R`$ the number of templates for a given $`j`$ is at most $`\binom nj e^{C_P R(j+3)}`$, since each centered carry has bounded integer size. For each nonzero template retain half the Gaussian exponent for summation over its affine lattice. Its contribution from that half is at most $`\Theta_{k/2}\le2^{d/2}\Theta_k`$ by Poisson summation. The zero template contributes at most $`\Theta_k`$. Consequently

```math
 \frac{p C_{n,k}}{\Theta_k}-1
 \ \le\ C_P e^{C_P R}
 \left[e^{-c_P k}+\exp\{n e^{C_P R-cAk}\}-1\right],
 \tag{6}
```

where $`c>0`$ is absolute. Take $`A=\exp(c'_P\log^* n)`$ with $`c'_P`$ small enough that $`\log^* L(P,A)\le(\log^*n)/2`$ eventually. Iterating the exponential gives $`R=o(\sqrt{\ln n})`$. Choosing the constant in (5) strictly smaller than $`c'_P`$ gives $`Ak/\ln n\to\infty`$ and $`R=o(k)`$. The right side of (6) tends to zero, while (1) gives the matching lower estimate.

These bounds also distinguish the asymptotic collision rates over the integers of the two kinds of source. Write $`h_k=\lim_{n\to\infty}-n^{-1}\ln C_{n,k}^{\mathrm{native}}`$. The limit exists since a return on each of two consecutive blocks implies a return on their union, giving supermultiplicativity of the collision probabilities. The torus integral over the zero-carry ball as in (4), in dimension $`d`$, gives $`h_k\le H`$. For every fixed $`n,k`$ the native collision probability is at most $`C_{n,k}`$ at arbitrarily large reducing primes. Such primes exist by Schur's theorem on prime factors of polynomial values. Sending $`p\to\infty`$ in the bounds (2) and (6) therefore gives

```math
 \begin{aligned}
 c\,e^{-Ck}\le H-h_k\le C e^{-ck} &\qquad(P=T^2-T-1),
 \\0\le H-h_k\le C_{P,B}e^{-Bk} &\qquad(u>0,\ B>0).
 \end{aligned}
 \tag{7}
```

Indeed (4) was proved natively, and (2) gives the opposite golden bound after division of logarithms by $`n`$. For the second line, (6) gives $`H-h_k\le\exp(C_P R-cAk)`$ after taking $`n\to\infty`$ at fixed $`P,A,k`$. Taking $`cA\ge B`$ proves the assertion. The constants depend on the source. This leaves the uniform positive growth exponent for one binary word open.
