# Multiplicative correlations of long runs in a prime cycle

Take a fixed nontorsion algebraic unit $`\alpha`$ with minimal polynomial $`P`$, degree $`d`$ and log Mahler measure $`H>0`$. At a reducing prime $`p`$ let $`x`$ be its image. All starting points are sampled uniformly on $`\mathbb F_p^\times`$. For a fixed $`0<\rho<1/2`$ set
```math
 A=A_n(\rho)=\{h\ne0:\|hx^i/p\|\le\rho\ (0\le i\lt n)\},\qquad
 R=\frac{|A|}{p-1},\qquad R_c=\frac{|A\cap c^{-1}A|}{p-1}.
```
Use $`\rho\|P\|_1<1`$, or take any fixed Salem source from the Coxeter family with $`\rho<1/6`$. Put $`B=nH`$, $`Q=\ln p`$ and let $`n\to\infty`$ along reducing primes satisfying
```math
                   Q-2B-6d\ln(2n)\longrightarrow+\infty .               \tag{1}
```
All constants below may depend on the fixed source and aperture. At $`n=\lceil\log_2 p\rceil`$, condition (1) holds whenever $`H<(\ln2)/2`$. Thus $`\rho=1/8`$ works at the original width for both Lehmer's Salem number and the plastic number. [Fixed-source trace count](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#the-exponential-rate-at-a-fixed-algebraic-unit) · [Periodic corrections for the Coxeter family](the-critical-delay-mass-in-growing-salem-degree.md)

There are two contributions to the multiplicative moments. For every fixed integer $`k\ge2`$,
```math
           \sum_{c\in\mathbb F_p^\times} R_c^k
             \asymp_{P,\rho,k} p\,e^{-2kB}+e^{-kB}.                     \tag{2}
```
The first comes from two typical runs, the second already from $`c=1`$. For Lehmer's number at the original width the first term dominates at $`k=4`$ and the second at $`k=5`$, since $`(\ln2)/H`$ lies between four and five. For the plastic number the change is between two and three. These are fixed-source results at every sufficiently large reducing prime.

More precisely, there is a set $`\mathcal E`$ of at most $`O_P(n^{5d}e^{2B})`$ scalars outside which $`R_c=(1+o(1))R^2`$ uniformly. If $`h,h'`$ are chosen independently and uniformly from $`A`$, their ratio approaches the uniform law on the multiplicative group in the following relative mean square:
```math
 \frac1{p-1}\sum_{c\ne0}
   \big[(p-1)\Pr(h'/h=c)-1\big]^2\longrightarrow0.                       \tag{3}
```
This allows exceptional individual dilations. In particular $`(p-1)\Pr(h'/h=1)=1/R\asymp e^B`$.

## Every correlated dilation has an algebraic height

Put $`K=\mathbb Q(\alpha)`$, $`O=\mathbb Z[\alpha]`$, and $`r_\sigma=\max(1,|\sigma\alpha|)^{n-1}`$ at each embedding, counting a conjugate pair twice in norm products. At a given $`c\ne0`$, look for nonzero $`u,v\in O`$ with
```math
 |\sigma u|,|\sigma v|\le n^3 r_\sigma\quad\text{for all }\sigma,\qquad
                         u(x)=c v(x)\pmod p .
```
Reduction is injective against zero in this box. Two such pairs representing the same scalar give $`uv'-u'v=0`$ over $`K`$, since its absolute norm is at most $`2^d n^{6d}e^{2B}<p`$ eventually. Thus the ratio $`z_c=u/v`$ is unique if present. Set $`w_c=d\,h(z_c)`$ for the absolute logarithmic Weil height, and $`w_c=+\infty`$ when there is no ratio. One has
```math
              R_c\asymp_{P,\rho} \exp[-B-\min(B,w_c)].                  \tag{4}
```
This gives the joint run frequency for each scalar using the same height that controls exceptional sums of dilated endpoint laws. [Ideal fiber and height counts](the-exceptional-dilations-of-a-slow-binary-endpoint-law.md#a-collision-identifies-the-slope-at-the-same-prime)

For the upper bound, on a successful start the centered phases have the form $`b_i+\mathrm{Tr}(\xi\alpha^i)`$ with $`|\sigma\xi|\le C_{P,\rho}/r_\sigma`$. In the first aperture range $`b_i=0`$, by the real recurrence and inversion on the first and last $`d`$ positions. In the Coxeter case the same inversion applies after subtracting one of a fixed finite set of rational periodic sequences. Let $`D`$ clear their denominators, using $`D=1`$ in the first case. In $`D O`$ take all points $`y`$ in the box $`|\sigma y|\le \epsilon r_\sigma`$ with fixed sufficiently small $`\epsilon>0`$. Denote this test set by $`Y`$. It has $`\gg_{P,\rho} e^B`$ points: some translate of the half box contains at least its volume divided by the lattice covolume, and their differences from one of them lie in the stated box. Distinct points stay distinct at the prime. For every successful $`h`$, the mean of $`e^{2\pi i h y(x)/p}`$ over $`Y`$ has real part at least $`1/2`$. Indeed the first $`d`$ phases specify the field character on the power basis, and the periodic term pairs integrally with $`y\in D O`$. The remaining real trace has absolute value at most $`d C_{P,\rho}\epsilon`$.

Multiply the squared moduli of this test at $`h`$ and $`ch`$, and average over the full field. By orthogonality this is the collision probability for $`y(x)+c y'(x)`$ with $`y,y'`$ uniform independent on $`Y`$. If this map is injective the probability is $`|Y|^{-2}`$. Otherwise every colliding pair has the same native ratio $`z=z_c`$. With $`J=\mathcal O_K\cap z^{-1}\mathcal O_K`$, differences in the second argument belong to $`J`$ and have moduli $`\ll r_\sigma/\max(1,|\sigma z|)`$. The norm of a nonzero difference is at least $`NJ`$. Packing the scaled box therefore bounds each fiber by $`O_{P,\rho}(\max(1,e^{B-w_c}))`$, using $`w_c=\ln NJ+\sum_\sigma\ln^+|\sigma z|`$. Multiplying by $`|Y|^{-2}`$ gives the upper bound of (4) also when test collisions are absent.

For the lower bound first include the zero start. For any finite $`z=z_c`$, the module $`M=O+zO`$ reduces onto $`\mathbb F_p`$: $`z`$ is a ratio with denominator invertible at the marked prime and has image $`c`$. Let $`I`$ be the kernel of this reduction in $`M`$. The covolume of its trace dual $`I^\vee`$ in real and complex embedding coordinates is $`O_P(NJ/p)`$, since $`[M:I]=p`$ and $`M\subseteq J^{-1}`$. Inside this dual use the box
```math
 |\sigma\xi|\le\frac{\rho}{4d\,r_\sigma\max(1,|\sigma z|)} .
```
Its elements induce characters of $`M/I`$, hence starting points $`h`$. Both $`\mathrm{Tr}(\xi\alpha^i)`$ and $`\mathrm{Tr}(\xi z\alpha^i)`$ have modulus at most $`\rho/4`$ for $`i<n`$, so these starts survive both tests. Distinct vectors give distinct starts, since coincident starts have integral trace differences on the first $`d`$ powers within $`(-1,1)`$. The half-box translate argument supplies a fraction $`\gg_{P,\rho}e^{-B-w_c}`$. The same construction for $`z=1`$ gives a fraction $`\gg e^{-B}`$ even at half aperture.

For every $`c`$ there is also a fraction $`\gg e^{-2B}`$ of joint starts. Indeed let $`S`$ contain all starts at half aperture, including zero. Its normalized additive autocorrelation $`f(h)=|S\cap(S+h)|/|S|`$ is at most the full-aperture indicator, has nonnegative Fourier coefficients, and has mean $`|S|/p`$. Consequently $`\mathbb E f(h)f(ch)\ge(|S|/p)^2`$. Removing zero costs $`1/p=o(e^{-2B})`$ by (1). These two lower bounds give (4).

## Summing the individual estimates

The number of scalars with finite $`w_c\le s`$ is $`O_P(e^{2s}(2+s)^{2d})`$. To see this, count denominator ideals with norm at most $`e^s`$ using the zeta series at $`1+1/(1+s)`$ and $`\zeta_K(t)\le\zeta(t)^d`$. For each ideal $`J`$, round the conjugate radii $`\max(1,|\sigma z|)`$ up to dyadic powers. There are $`O((2+s)^d)`$ shapes. In each, ideal-norm packing in $`J^{-1}`$ gives $`O_P(e^s)`$ possible numerators expressed as elements $`z`$ of that fractional ideal. Distinct scalars giving a ratio produce distinct $`z`$.

Scalars with $`w_c\ge B`$ contribute $`O_{P,\rho,k}(p e^{-2kB})`$ to (2). Group the others by $`\lfloor w_c\rfloor=j`$. Their total is bounded by a constant times
```math
              e^{-kB}\sum_{0\le j\le B}(2+j)^{2d}e^{-(k-2)j}.
```
For $`k>2`$ this sum is bounded. At $`k=2`$ the factor $`O_P((2+B)^{2d+1})`$ is absorbed by $`p e^{-2B}`$ under (1). The lower bounds for all $`c`$ and for $`c=1`$ give (2).

## Relative independence outside the exceptional set

Here use $`\mathbb E`$ for full-field averaging and include zero in each aperture set. Set $`m=\lfloor\sqrt n\rfloor`$, $`\delta=n^{-1/4}`$ and
```math
 F_m(t)=\left|m^{-1}\sum_{j=0}^{m-1}e^{2\pi i j t}\right|^2,\qquad
 K_0(u)=\prod_{i\lt n} F_m(ux^i/p)^n,\qquad K=K_0/\mathbb E K_0 .
```
On $`A_n(n^{-2})`$ each factor before its $`n`$th power is $`1-O(n^{-3})`$ by the cosine expansion. The trace box at radius $`n^{-2}`$ has full-field fraction $`\gg_P n^{-2d}e^{-B}`$. Hence $`\mathbb E K_0\gg_P n^{-2d}e^{-B}`$. Outside $`A_n(\delta)`$ at least one factor is $`O(1/(m\delta)^2)`$ and all others are at most one, so the normalized mean there is $`\varepsilon\le\exp(-c n\ln n)`$ eventually.

The additive Fourier support of $`K`$ reduces from elements of $`O`$ with moduli at most $`n^{5/2}r_\sigma`$, since at each of the $`n`$ sites the coefficient has magnitude at most $`n(m-1)`$. Norm packing gives at most $`O_P(n^{5d/2}e^B)`$ distinct frequencies. Take $`\mathcal E`$ to be all quotients of nonzero frequencies with a minus sign. For $`c\notin\mathcal E`$ and any functions $`u,v`$ convolved with $`K`$ on the additive field, orthogonality gives
```math
 \mathbb E[(u*K)(h)(v*K)(ch)]=(\mathbb E u)(\mathbb E v).
```
With normalized convolution, let $`f_\pm=\mathbf1_{A_n(\rho\pm\delta)}*K`$. The triangle inequality gives $`f_- -\varepsilon\le \mathbf1_{A_n(\rho)}\le f_+/(1-\varepsilon)`$. For the lower product estimate use $`0\le f_-\le1`$ to lose at most $`2\varepsilon`$.

The single-run fractions at $`\rho\pm\delta`$ are $`(1+o(1))R`$ including zero. In the homogeneous case the bodies in scaled trace space are dilates in $`\rho`$ with a fixed inner and outer ball. The mesh of the trace lattice is $`O_P((e^B/p)^{1/d})=o(1)`$; volume comparison by inner and outer parallel neighborhoods gives the claim. For the Coxeter case only a fixed finite list of carry sequences is possible in a neighborhood of $`\rho`$. Along any subsequence with convergent terminal rotation and fixed terminal residue class, the two-ended trace bodies converge in volume also when the aperture varies to $`\rho`$. Indeed the limiting supremum is the same, the boundary of a full-dimensional convex body has measure zero, and when the periodic correction has maximum magnitude at least $`\rho`$ the limiting body has measure zero. The zero-carry body has uniformly positive volume. This proves the relative statement by compactness. [Limiting bodies and lattice counts for all periodic corrections](the-critical-delay-mass-in-growing-salem-degree.md#all-periodic-contributions-at-the-common-opening)

The two smoothing inequalities now give $`R_c=(1+o(1))R^2`$ outside $`\mathcal E`$, since removing zero costs $`o(R^2)`$. For (3), $`(p-1)\Pr(h'/h=c)=R_c/R^2`$. On $`\mathcal E`$ with $`w_c\ge B`$ the squared ratio is bounded and $`|\mathcal E|=o(p)`$. With $`w_c<B`$ its sum divided by $`p-1`$ is $`O_P(e^{2B}(2+B)^{2d+1}/p)=o(1)`$ by the shell estimate at $`k=2`$. This proves (3). The uniform upper bound $`R_n\le p^{-\delta_0}`$ at logarithmic width for all high-order multipliers, for any fixed $`\delta_0>0`$ independent of the source, remains open.

## Simultaneous runs at an arbitrary multiplier

The following bounds use only the actual finite group. Put $`n=\lceil\log_2 p\rceil`$, $`\rho=1/5`$, and let $`x`$ have order $`q>\sqrt p`$. Write $`G=\langle x\rangle`$. Let $`E`$ be minus the logarithm of the collision probability of the ordinary fair binary sum on $`1,x,\ldots,x^{n-1}`$. There is an absolute $`\eta>0`$ such that every coset of $`G`$ has nontrivial additive Fourier coefficients bounded in modulus by $`\Delta=p^{-\eta}`$ for sufficiently large primes. The compact Fourier test supplies a function $`0\le F\le1`$ supported on the surviving field starts including zero, with nonnegative Fourier coefficients summing to one and mean $`a\ge \exp(-C E)`$ for an absolute $`C`$. [Compact positive Fourier test](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#a-compactly-supported-fourier-test) · [Additive bias on all cosets](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#from-all-starting-points-to-one-prescribed-orbit)

Take any $`\ell\ge2`$ and any prescribed cosets $`g_iG`$. When $`a>\Delta`$, choose $`h_i`$ independently on these cosets with probability proportional to $`F(h_i)`$. These are surviving starts. At every tuple $`c_i\in(g_i/g_1)G`$ for $`2\le i\le\ell`$ one has
```math
 q^{\ell-1}\Pr(h_i/h_1=c_i\text{ for every }2\le i\le\ell)
    \ \ge\ \frac{(a^\ell-\Delta)_+}{(a+\Delta)^\ell}.                   \tag{5}
```
Indeed put $`c_1=1`$. The left side is the mean of $`\prod_i F(c_i h)`$ on $`g_1G`$ divided by the product of the individual coset means. The product test again has nonnegative Fourier coefficients summing to one. Its constant coefficient is at least $`a^\ell`$ by taking the zero frequency in every factor, and its coset mean loses at most $`\Delta`$. Each individual coset mean is at most $`a+\Delta`$. This proves (5).

In particular if $`\ell E=o(\ln p)`$, the relative density in (5) is at least $`1-p^{-\eta+o(1)}`$ everywhere. Here $`E\ge\ln2`$ by conditioning on all but one bit, so the denominator's relative correction is also $`p^{-\eta+o(1)}`$. Since total mass is one, the total variation distance from product uniform measure on the indicated ratio cosets is at most $`p^{-\eta+o(1)}`$. This statement uses the explicit weights $`F`$. The unweighted mean-square assertion (3) has separate fixed-source hypotheses.

A combinatorial consequence is a uniform covering criterion. Given integer shifts $`j_1=0,j_2,\ldots,j_k`$, ask whether any nonzero start $`h`$ survives all $`k`$ length-$`n`$ windows beginning at $`x^{j_i}h`$. Whenever $`CkE<\eta\ln p`$, every tuple of shifts has a common survivor even on each prescribed coset, by positivity of the numerator in (5) (the case $`k=1`$ uses the one-factor test). In the other direction, the following three statements are equivalent:

- Lehmer's conjecture holds.
- For some fixed $`k`$, at every sufficiently large prime and every multiplier of order above $`\sqrt p`$, some $`k`$ shifts have no common surviving start on at least one of its cosets.
- For some fixed $`k`$ there are reals $`u_2,\ldots,u_k\in[0,1)`$ such that, at every sufficiently large prime, the same shifts $`j_i=\lfloor(p-1)u_i\rfloor`$ have no common nonzero survivor at any of those multipliers.

For the middle assertion to hold, (5) forces $`E\ge \eta\ln p/(Ck)`$ at every mark. The binary support has size at least $`e^E`$, which implies Lehmer by the all-prime support criterion. Conversely Lehmer gives a uniform power bound on single-window survival, say $`R_O\le p^{-\delta}`$ on every coset $`O`$. Independently uniform $`u_i`$ give independent uniform shifts modulo $`q`$ since $`q`$ divides $`p-1`$. On $`O`$ the expected number of common starts is $`qR_O^k`$, counting the first window at shift zero. Summing over cosets and over multipliers costs at most $`p^2 p^{-k\delta}`$. For $`k\delta>4`$ this is summable over primes, so almost every such tuple of reals works at every sufficiently large prime by Borel–Cantelli. The last assertion implies the middle one immediately. [Original-width support and survival criteria](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#the-exponential-moment-needed-at-the-binary-width)

Unconditionally, the same conclusion with growing $`k`$ holds for almost every infinite sequence with $`u_1=0`$ and the remaining entries sampled independently and uniformly, using its first
```math
           k(p)=\left\lceil C_0\left(\frac{\ln n}{\ln\ln n}\right)^3
                  \right\rceil
```
entries for sufficiently large absolute $`C_0`$. Indeed the unconditional bound on each $`R_O`$ is $`\exp[-c n(\ln\ln n/\ln n)^3]`$. The same union bound is summable with this choice. Replacing $`k(p)`$ by a fixed integer is the outstanding part of the criterion. [All-prime estimate for long runs](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md)

## The exact number of windows for two fixed sources

Let $`K_{\mathrm{all}}`$ be the least number of scalar dilations of the length-$`n`$ test with no common nonzero start anywhere in the field. Let $`K_{\mathrm{orb}}`$ impose the additional requirement that the scalars be powers of $`x`$. At $`n=\lceil\log_2 p\rceil`$ and $`\rho=1/8`$, for every sufficiently large reducing prime,
```math
 \begin{aligned}
 K_{\mathrm{all}}=K_{\mathrm{orb}}&=5 &&\text{for Lehmer's Salem number},
 \\ K_{\mathrm{all}}=K_{\mathrm{orb}}&=3 &&\text{for the plastic number}.
 \end{aligned}                                                           \tag{6}
```
The minimizing windows can be taken consecutively, starting at exponent $`0,n,\ldots,(K_{\mathrm{orb}}-1)n`$. The lower bounds allow unrestricted scalars chosen separately at every prime.

Indeed take the normalized autocorrelation of the half-aperture starts including zero. Its mean is $`\gg_{P,\rho} e^{-B}`$ and its nonnegative Fourier coefficients sum to one. For any $`k`$ scalar dilations the mean of the product is at least the $`k`$th power of this mean, by the constant term. Removing zero leaves a common survivor whenever $`Q-kB\to+\infty`$ for fixed $`k`$. In the other direction the longest run has length $`Q/H+O_{P,\rho}(1)`$ among all nonzero starts. If $`kn-Q/H\to+\infty`$ the $`k`$ consecutive windows specified above have no common survivor. In fact $`M(\alpha)`$ is an algebraic unit in the normal closure because up to sign it is the product of the conjugates outside the unit circle, including both members of each complex pair. No positive power of this unit equals two. Hence $`(\ln2)/H`$ is nonintegral and the two minima equal its ceiling for every fixed nontorsion unit under the fixed-source aperture hypotheses. This argument for the minima uses no two-run norm margin. For the two examples these ratios are approximately $`4.26926`$ and $`2.46497`$. [Longest run at a fixed unit](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#the-exponential-rate-at-a-fixed-algebraic-unit) · [Common opening for the Salem family](the-critical-delay-mass-in-growing-salem-degree.md#all-periodic-contributions-at-the-common-opening)

There is also an asymptotic at the fixed aperture $`1/5`$ for the small-measure sequences on which the one-window rate is known. For example let the sources be Salem numbers with $`H\to0`$, let $`n=\lceil\log_2 p\rceil`$, $`q\ge p^\gamma`$ with fixed $`\gamma>0`$, and $`d\ln(2dn)=o(nH)`$. Along every such compatible sequence,
```math
                  K_{\mathrm{all}}\sim K_{\mathrm{orb}}\sim\frac{Q}{nH}
                         \sim\frac{\ln2}{H}.                              \tag{7}
```
The existence of such a sequence would itself give a counterexample to Lehmer. The hard-arc count at half aperture gives $`|S|/p=e^{-(1+o(1))nH}`$ for the half-aperture starts. The same product lower bound leaves a common nonzero start for all $`k\le(1-\epsilon)Q/(nH)`$, for fixed $`\epsilon>0`$. The full-aperture survival rate on each coset is $`R_O=e^{-(1+o(1))nH}`$ uniformly. For independent uniform shifts after the first zero shift, the expected total number of common starts is $`\sum_O q R_O^k`$, which tends to zero at $`k=\lceil(1+\epsilon)Q/(nH)\rceil`$. Some tuple of orbit shifts therefore eliminates every start. Sending $`\epsilon`$ to zero proves (7). [Common-aperture escape on individual cosets](when-a-small-mahler-measure-determines-escape-from-a-fixed-arc.md)
