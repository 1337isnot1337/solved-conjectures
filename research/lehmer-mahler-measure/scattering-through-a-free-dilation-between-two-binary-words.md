# Scattering through a free dilation between two binary words

Let $`n=\lceil\log_2p\rceil`$, let $`x\in\mathbb F_p^\times`$ have order $`q>\sqrt p`$, and take $`p`$ sufficiently large. Let $`\nu`$ be the law of the difference of two independent fair binary sums on $`1,x,\ldots,x^{n-1}`$. Write $`u=\nu(0)`$, $`E=-\ln u`$, and put $`v(s)=\nu(s)`$ on the nonzero sites. Between two such observations let the state undergo free dilation $`Ue_s=e_{xs}`$. Its scalar resolvent has positive spectral measure
```math
 F(z)=\langle v,(I+zU)(I-zU)^{-1}v\rangle,\qquad
 \mu(I)=\|\mathbf1_I(U)v\|_2^2 .
```
Here $`I`$ denotes a set of eigenangles. The poles on the circle belong to the free dilation observed between the two words. Its eigenangles are known in advance. The binary endpoint law determines the weight carried by each angle. In the open quantum maps of Dyatlov and Jin the propagation and the trapped sets are different, and their annular resonance bounds use a Fourier restriction estimate for arithmetic Cantor sets. [Dyatlov and Jin](https://arxiv.org/abs/1608.02238)

## The positive Abel mass

Put $`C(k)=\langle v,U^k v\rangle`$. For any integer $`k`$, $`C(k)+u^2`$ is the probability that two independent differences agree after one is multiplied by $`x^k`$. At $`k=n+g`$ this is the ordinary collision for two disjoint blocks of $`n`$ bits with $`g\ge0`$ empty places between them. The term $`u^2`$ is the probability of agreement separately in both blocks. For $`0<r<1`$,
```math
 \Re F(re^{i\phi})=\int\frac{1-r^2}{|1-re^{i(\phi+\theta)}|^2}\,d\mu(\theta),
 \qquad
 \lim_{r\uparrow1}(1-r^q)\sum_{k\ge0}r^k C(k)
 =q\mu(\{0\})=\sum_{A\in\mathbb F_p^\times/\langle x\rangle}\nu(A)^2 . \tag{1}
```
Indeed the correlations are periodic of period $`q`$. Summing through one period pairs every pair of sites on the same multiplicative orbit once. The spectral projection onto angle zero averages over each orbit. Every individual angular atom is at most $`q^{-1}\sum_A\nu(A)^2\le 1/q`$, by the triangle inequality in the discrete Fourier transform on each orbit. Every individual time coefficient is at most $`\|v\|_2^2\le u`$, since $`\nu`$ is an autocorrelation with maximum at zero.

When $`x`$ is primitive, the Abel mass in (1) is exactly $`(1-u)^2`$. It tends to one although every time coefficient tends to zero. In fact $`\nu(x^i)\ge u/2`$ at every original site. Removing that bit difference leaves a symmetric law $`\rho`$ with $`u=(\rho(0)+\rho(x^i))/2`$ and $`4\nu(x^i)=\rho(0)+2\rho(x^i)+\rho(2x^i)`$. The $`n`$ sites are distinct, so $`u\le2/(n+2)`$. The primitive-orbit mass gives the same limit across different rates of binary growth.

## The weighted poles away from the forward direction

Use angles in $`[-\pi,\pi)`$. There are absolute $`c,C>0`$ such that whenever $`C/q\le w\le 1/n`$,
```math
 \mu([-w,w])\ \ge
 c n w\max\!\left(nu^2,\ \frac{u^{\,2-\beta}}{1+E}\right),
 \qquad \beta=\tfrac12\tanh(1/2).
 \tag{2}
```
The upper bounds are $`\mu([-w,w])\le u`$ and $`\mu([-w,w])\le w/\pi+1/q`$. In particular a fixed-power upper bound for the band $`p^{-\eta}\le|\theta|\le1/n`$ for any fixed $`0<\eta<1/2`$ implies a fixed-power upper bound for $`u`$, and conversely. This holds at the same primes and multipliers, with possibly different exponents.

More generally, along any sequence with $`E=o(n)`$, at every fixed $`0<\gamma<\gamma+\eta<1/2`$ the band $`p^{-\gamma-\eta}\le|\theta|\le p^{-\gamma}`$ has mass $`p^{-\gamma+o(1)}`$. It carries at least $`q p^{-\gamma-o(1)}`$ distinct poles of $`F`$. Indeed the inner arc costs at most $`p^{-\gamma-\eta}/\pi+1/q`$, while (2) gives the outer arc at least $`p^{-\gamma-o(1)}`$. The upper bound uses the per-angle cap. One can also take a growing number of disjoint bands. Put $`b=c_1n^2u^2`$ with $`c_1`$ small enough that $`b<1/2`$. Each $`bw\le|\theta|\le w`$ carries mass $`\gg bw`$ when $`w\le1/n`$ and $`qbw`$ exceeds a sufficiently large absolute constant. Iteration starting at $`w=1/n`$ gives a diverging number of such bands when $`E=o(n)`$, since $`\ln(1/b)=o(\ln p)`$.

For the proof take $`K=\lfloor qw/(2\pi)\rfloor`$ and weight the $`l`$th angle by $`(1-|l|/K)_+`$, using centered indices. Its inverse discrete Fourier kernel is
```math
 h(k)=\frac1{qK}\left|\sum_{j=0}^{K-1}e^{2\pi i jk/q}\right|^2 .
```
It is nonnegative everywhere and $`h(k)\gg w`$ for $`|k|\le n`$ by the geometric sum (or by taking real parts after rotating the arc to its midpoint). The weighted spectral mass equals $`\sum_{k\bmod q}h(k)C(k)`$. For $`0\le k\le n/2`$ at least $`n-k`$ sites occur in both original lists, giving $`C(k)\ge(n-k)u^2/4`$. Summing proves the first term of (2).

For the second term put $`K_0=\coth(1/2)`$. We claim
```math
 C(k)+u^2\ \ge\ u^2\exp\!\left[\frac{1-|k|/n}{2K_0} E\right]
 \qquad (|k|\lt n).                                                       \tag{3}
```
Use two independent signed words, each represented by its positive and negative binary tracks, and align the $`n-|k|`$ common powers. Condition temporarily on both endpoints being zero. Complementing both tracks of one word preserves its bridge and exchanges the values of each bit. The two bridges are independent, so each of the $`2(n-|k|)`$ corresponding track positions matches with probability one half. Denote the set of matches by $`T`$.

In the unconditioned sample space fix all other bits, the match pattern, and the orientations of all mismatches. In each resulting class containing a zero pair, every assignment to the shared matching bits gives equal endpoints. Write $`a`$ for the fraction giving zero. The total probability of these classes is $`u^2\mathbb E_{0,0}(1/a)`$, where the expectation uses the two zero bridges. For track site coefficients $`c_i=\pm x^j`$ let
```math
 G(T)=-\ln\mathbb E_{t\in\mathbb F_p}
 \exp\!\left[-\tfrac14\sum_{i\in T}(1-\cos(2\pi t c_i/p))\right].
```
Every shared endpoint atom has probability at most $`e^{-G(T)}`$, by Fourier inversion and $`|\cos(y/2)|\le \exp[-(1-\cos y)/4]`$. This applies to $`a`$. The function $`G`$ is increasing, submodular and zero at the empty set, including for repeated coefficients. Indeed the mixed derivatives of its negative with respect to the nonnegative cosine couplings are nonnegative covariances, by the two-copy expansion. Summing the full-list marginal increments over the retained sites gives $`\mathbb E_{0,0}G(T)\ge G(\text{full overlap})/2`$. The two tracks on this full overlap combine to coupling $`1/2`$ at each power. At that coupling the consecutive interval cost is concave in its length by submodularity and dilation invariance. Its width-$`n`$ cost is at least $`E/K_0`$ by the binary noise inequality. Jensen's inequality now proves (3). For $`0\le k\le n/(1+E)`$ it gives $`C(k)\gg u^{2-\beta}`$ at large $`p`$. Summing against $`h(k)`$ proves (2). [Two-copy covariance argument](what-a-double-root-in-the-original-prime-cycle-says-about-binary-growth.md#a-root-and-its-inverse-in-the-same-word) · [Binary noise inequality (2)](when-one-slow-residue-class-remains-slow-at-all-prime-power-lifts.md#how-many-cheap-lifts-suffice)

## When the forward band has the full collision exponent

At a slow mark $`E=o(n)`$ take a marked irreducible unit polynomial from the original collision comparison. Let $`d`$ be its degree, $`H`$ its log Mahler measure and $`\Delta_+=\max(0,d\ln d-\ln|\mathop{\mathrm{disc}}P|)`$. If $`\Delta_+=o(E)`$, then
```math
              \mu([-1/n,1/n])=\exp[-(1+o(1))E].                         \tag{4}
```
In general, for each fixed $`0<\delta<1`$, band mass at most $`u^{1+\delta}`$ forces $`\Delta_+\ge(2\delta-o(1))E`$ for each such marked polynomial.

Indeed $`C(0)+u^2`$ is the collision probability for two binary layers on the same $`n`$ positions. In the integral power basis their native covariance is $`G_n/2`$, where $`G_n`$ is the sum of the site outer products. Adding uniform noise on one power-basis cell gives a continuous entropy bound for the discrete Shannon entropy. Choose uniformly among the $`\lfloor n/d\rfloor`$ disjoint unimodular power bases as in the cited determinant bound. This gives native collision cost at most
```math
 V+\tfrac12\Delta_++O(d),\qquad V=nH+\tfrac d2\ln(n/d).
```
Reduction to the marked prime can only decrease the cost. The unconditional full-mask bound there gives $`V\le(1+o(1))E`$, and $`d+\ln n=o(E)`$ by the degree bound and the original growth estimate. The term $`k=0`$ of the nonnegative Fejér sum gives $`\mu([-1/n,1/n])\gg C(0)/n`$. Taking logs proves both claims since $`u^2=o(u^{1+\delta})`$. Under the hypothesis of (4) the same exponent holds after discarding $`|\theta|\le p^{-\eta}`$ for fixed $`0<\eta<1/2`$. [Power-basis smoothing and the full-mask bound](what-random-thinning-retains-at-one-slow-prime-multiplier.md)

## Free propagation between disjoint blocks

For a nontorsion algebraic unit $`\alpha`$ put $`H=\ln M(\alpha)>0`$. Let $`d`$ be its degree and $`s>0`$ the number of unit-circle conjugates, counting both members of a complex pair. Define
```math
 P_\alpha=\prod_{|\sigma\alpha|\ne1}
 (1-\min(|\sigma\alpha|,|\sigma\alpha|^{-1}))^{-1},
 \qquad
 B_s(t)=\int_t^\infty(1+2z/t)^s z e^{-z^2/2}\,dz .
```
Use blocks of lengths $`a,b\ge1`$, with a gap of $`g\ge0`$ empty sites. Write $`u_a,u_b`$ for their native collision probabilities and $`u_{a,b,g}`$ for the joint collision. Then for $`m=(1/a+1/b)^{-1}`$,
```math
 1\le \frac{u_{a,b,g}}{u_a u_b}
 \le 1+B_s\!\left(\frac1{\sqrt m}
       \left[\frac{e^{(g+1)H}}{2^{d-s}P_\alpha}\right]^{1/s}\right).   \tag{5}
```
Consequently a gap $`g=(s/(2H))\ln m+O_{\alpha,\epsilon}(1)`$, rounded up and made nonnegative, makes the conditional probability of separate block collisions at least $`1-\epsilon`$ given the final collision. The same norm argument demanding that every pair split uses $`m^s`$ in place of $`m^{s/2}`$ for equal block lengths, up to constants.

For (5) call the signed right-block value $`c`$. Cancellation requires the signed left block to equal $`-\alpha^{a+g}c`$. The ratio in (5) sums over $`c`$ the product of the two required atom probabilities, each divided by its own zero atom. The term $`c=0`$ is one. At an expanding embedding of modulus $`r`$ the left block gives $`|\sigma c|\le r^{-(g+1)}/(1-r^{-1})`$. At a contracting one the right block gives $`|\sigma c|\le1/(1-r)`$. For distinct admissible carries $`c,c'`$, the product of these bounds for their difference off the unit circle is at most $`2^{d-s}P_\alpha e^{-(g+1)H}`$. Its nonzero integral norm makes their neutral coordinate vectors separated in maximum complex modulus by at least $`L=[e^{(g+1)H}/(2^{d-s}P_\alpha)]^{1/s}`$.

Put $`R=\max_{|\sigma\alpha|=1}|\sigma c|`$. Rotating a coordinate attaining the maximum and applying the tilted atom bound to the whole block gives normalized atom at most $`e^{-R^2/(2b)}`$. Its real functional has squared coefficient sum at most $`b`$. The same calculation on the left has coefficient bound $`a`$ and target modulus $`R`$. The product is at most $`e^{-R^2/(2m)}`$. In real dimension $`s`$ the number of admissible carries of radius at most $`R`$ is bounded by $`(1+2R/L)^s`$ by packing disjoint balls of radius $`L/2`$. The first nonzero carry has radius at least $`L`$ since zero is admissible. Integrating the counting bound against the Gaussian derivative proves (5). When $`s=0`$, the norm bound on a single carry makes separate collisions exact as soon as $`e^{(g+1)H}>P_\alpha`$. [Tilted full-atom estimate (4)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#one-bit-after-an-arbitrary-prefix)

The same bound holds if the lower block has arbitrary empty sites, with $`a`$ in $`m`$ replaced by the number of its active bits and its top allowed power kept fixed. Append equal blocks of $`b`$ bits repeatedly, using $`m\le b`$ at every step. Since $`B_s(t)=O_s(e^{-t^2/4})`$ for $`t\ge1`$, a gap
```math
 g=\frac{s}{2H}\big(\ln b+\ln\ln(2k/\epsilon)\big)+O_\alpha(1)
```
suffices to make the collision of $`k\ge2`$ blocks at most $`(1+\epsilon)u_b^k`$ for $`0<\epsilon\le1`$. For a bound on the native collision entropy rate $`h_2=\lim_b(-\ln u_b)/b`$, a fixed error factor of two at each cut suffices. Fill the gaps with independent bits, which can only decrease collision probability, and let the number of blocks tend to infinity. Subadditivity supplies the other side, giving
```math
 b h_2\ \le\ -\ln u_b\ \le\ b h_2+\frac{s h_2}{2H}\ln b+O_\alpha(1).
```

At each original slow prime the marked native comparison applies to every mask of span at most $`n`$. The ratio in (5) for the prime is bounded by its native upper bound times $`\exp[C\min(d_D,a+b)\epsilon(h)]`$, where $`d_D`$ is the degree of the full polynomial supplied by the comparison, $`h=E/n`$, and $`\epsilon(h)=\exp[-c\exp(c'/h)]`$. Use a marked irreducible factor for (5). The native return for that factor lies between the full polynomial return and the original modular return, so the transfer costs a factor only in the numerator. The scales $`H,d,s,P_\alpha`$ in (5) still vary with the marked unit. Neither (2) nor (5) supplies a uniform upper bound on the weighted band mass. A uniform power saving there would give the required binary growth exponent. [All-mask transfer (3)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial)

## Two positive real resolvent measurements

The same bands can be tested at a single angle by changing the Abel regulator. For $`w>0`$ define $`A(w)=\tanh(w/2)\Re F(e^{-w})`$. Its kernel against $`\mu`$ is
```math
 L_w(\theta)=\frac{\cosh w-1}{\cosh w-\cos\theta}.
```
This increases with $`w`$ and equals one at angle zero, so $`A(w)-A(v)`$ for $`0<v<w`$ is positive and cancels the forward pole exactly. For $`0<w\le1`$ the kernel is bounded below by an absolute constant on $`|\theta|\le w`$. Also $`A(w)\le u`$. The single-atom cap and the sum of the Poisson kernel over the $`q`$th roots give
```math
 A(w)\le\frac1q\sum_{l=0}^{q-1}L_w(2\pi l/q)
 =\tanh(w/2)\coth(qw/2)\ \ll\ w+1/q .
```
The equality follows by summing the absolutely convergent Fourier series, retaining precisely the multiples of $`q`$. Consequently for $`0<\eta<1/2`$ the two-radius measurement satisfies
```math
 c\max\!\left(nu^2,\frac{u^{2-\beta}}{1+E}\right)-C(p^{-\eta}+1/q)
 \ \le\ A(1/n)-A(p^{-\eta})\ \le\ u .                                  \tag{6}
```
A uniform bound by $`p^{-a}`$ for some $`a>0`$ on this single difference would give a power saving for $`u`$. To see how this implies Lehmer's gap, fix any nontorsion algebraic unit $`\alpha`$. A positive proportion of primes in each sufficiently large dyadic interval have a reduction of $`\alpha`$ of order greater than $`\sqrt p`$. At these reductions Cauchy–Schwarz gives $`u`$ at least the reciprocal of the native binary support size, which is at most $`C_\alpha(1+n)^{\deg\alpha}M(\alpha)^n`$. Thus a uniform power saving even on a density-one set of primes gives an absolute positive lower bound for $`\ln M(\alpha)`$. [High-order reductions and native support bound](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

Along any slow sequence, at the polynomial scales of (2) the same argument gives $`A(p^{-\gamma})-A(p^{-\gamma-\eta})=p^{-\gamma+o(1)}`$. This statement concerns the radial damping of the measured resolvent. All free-dilation poles themselves have modulus one. [Finite cyclic formulations, Theorems 3 and 4](https://arxiv.org/abs/1810.13363)

## An upper bound from the original word

There are absolute constants $`c,C>0`$ with the following property. Suppose $`h=E/n`$ is sufficiently small. Select the full monic unit polynomial $`D`$ of the collision comparison at width $`2n`$, put $`d=\deg D`$ and $`H=\ln M(D)`$. At every such prime and multiplier,
```math
 0\le A(1/n)-A(p^{-\eta})\le A(1/n)
 \le C u\,\frac{e^{-c d}}{nH+d}.                                       \tag{7}
```
This holds for large $`p`$ and fixed $`0<\eta<1/2`$. The same upper bound holds for $`\tanh(1/(2n))\Re F(e^{-1/n+i\phi})`$ at every angle $`\phi`$, since its time coefficients before modulation are nonnegative. By the Dobrowolski estimate for a marked nontorsion factor, the right side of (7) is at most a constant times $`u e^{-cd}n^{-1}(\ln n/\ln\ln n)^3`$.

Write $`W_m(y)`$ for the return of the sum of $`m`$ independent signed width-$`n`$ words, all using the same sites at $`y`$. Here $`y=D`$ means evaluation in the full integral quotient by $`D`$, including repeated factors. Thus $`W_1(x)=u`$ and $`W_2(x)=C(0)+u^2`$. The following bound also counts large singular values of the original binary transition. For all integers $`L\ge1`$,
```math
 \frac{W_{L+1}(D)}{W_1(D)}
 \le \left(\frac{1.003}{\sqrt{1+L/2}}\right)^d.                         \tag{8}
```
In the prime field the right side in (8) is multiplied by at most
```math
 \left(1-\exp[-e^{2w_0}/(4\pi e(L+1))]\right)^{-d},
 \qquad w_0=\frac{(\ln2)\ln p}{8E_{2n}(x)}.                             \tag{9}
```
In particular the logarithm of this correction is $`o(d)`$ as $`h\to0`$, uniformly for $`1\le L\le e^{c_0/h}`$ for a sufficiently small absolute $`c_0>0`$.

To verify the degree and transfer used here, put $`E_j(x)=-\ln u_j(x)`$. Separate collisions in consecutive blocks give $`E\le E_{2n}(x)\le2E`$. Use the original projected-lattice proof with initial width $`2n\asymp\ln p`$. Its defining subdeterminant bound is $`e^{j w_0}`$ in rank $`j`$. The plateau search fits inside $`4n`$ for small $`h`$, with the codimension and padding argument unchanged at this fixed multiple of $`\ln p`$. It gives $`d\ll E/\ln(2+1/h)`$ and $`H\ll h`$. After shifting and padding, the original $`n`$-site word projects with kernel precisely the $`D`$-multiples, hence with rank $`d<n`$. For a stack of $`L+1`$ copies the linear map adding the copies has squared operator norm $`L+1`$. Apply the tilted modular atom estimate to this stack and sum over its projected lattice. This changes the Gaussian exponent from $`-\|v\|^2/2`$ to $`-\|v\|^2/(2(L+1))`$. The weakly stable lattice mass bound gives (9), using $`W_1(D)\le W_1(x)`$ in the denominator. [Plateau and rank-sensitive transfer](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial) · [Gaussian estimate for a coefficient matrix](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#changing-the-digit-alphabet)

For (8), work in the original $`n`$-dimensional coefficient space. Let $`Q`$ be the orthogonal projection onto the row space of the native remainder map. The first $`d`$ powers span the quotient, so $`Q`$ has rank $`d`$. A signed word with coefficient vector $`t`$ has normalized native atom at most $`e^{-\|Qt\|^2/2}`$ by the tilted atom inequality applied in this row space. With $`S_L`$ the sum of $`L`$ independent signed coefficient vectors, conditioning on these copies bounds $`W_{L+1}(D)/W_1(D)`$ by $`\mathbb E\exp(-\|QS_L\|^2/2)`$.

For each nonzero $`Qe_i`$ write $`Qe_i=\sqrt{a_i}v_i`$ with $`\|v_i\|=1`$. Then $`0<a_i\le1`$, $`\sum_i a_i=d`$ and $`\sum_i a_i v_iv_i^{\mathsf T}=I_d`$ on the row space. Fourier inversion of the Gaussian gives the expectation over a standard Gaussian $`Z`$ in this space of the product of $`|\cos(\sqrt{a_i}\langle v_i,Z\rangle/2)|^{2L}`$. The geometric Brascamp–Lieb inequality bounds this by $`\prod_i I(a_i,L)^{a_i}`$, where for a scalar standard Gaussian $`T`$,
```math
 I(a,L)=\mathbb E|\cos(\sqrt a T/2)|^{2L/a}
 \le (1+L/2)^{-1/2}\sum_{k\in\mathbb Z}
             \exp[-2\pi^2 k^2L/(a(L+2))].
```
Indeed, on the interval closest to $`2\pi k/\sqrt a`$ the integrand before the Gaussian density is at most $`\exp[-L(T-2\pi k/\sqrt a)^2/4]`$. Extend each resulting Gaussian integral over the line. The terms with $`k\ne0`$ sum to at most $`2\sum_{k\ge1}\exp(-2\pi^2 k^2/3)<0.003`$. This proves (8). For any fixed native $`D,n`$ with $`n\ge d`$ its power of $`L`$ is sharp. In the integral power basis let $`G_n`$ be the sum of the site outer products. The squared Fourier weight on the dual torus has unique maximum one at zero since the columns contain the lattice basis. Its logarithm near zero is $`-\pi^2t^{\mathsf T}G_n t+O_{D,n}(\|t\|^4)`$, giving $`W_m(D)\sim(\pi m)^{-d/2}/\sqrt{\det G_n}`$ by Gaussian integration. [Geometric Brascamp–Lieb inequality, Example 1.6](https://arxiv.org/abs/math/0505065)

For the finite scattering bound, (8)–(9) at $`L=1`$ give $`C(0)+u^2\le u e^{-a d}`$ for some absolute $`a>0`$. Cauchy–Schwarz bounds every $`C(k)`$ by $`C(0)`$. There is a second estimate for $`0\le k<n`$. Multiplication of the two binary Fourier weights on overlapping windows uses every factor of the width-$`n+k`$ word and repeats the common ones. Each factor lies in $`[0,1]`$, hence $`C(k)+u^2\le u_{n+k}(x)`$. The one-bit native increment on the same full $`D`$, summed from $`n`$ through $`n+k-1`$, and the all-mask transfer at the two ends give
```math
 \frac{C(k)}u\le\exp[-b k(H+d/n)+C d\epsilon(h)],
 \qquad \epsilon(h)=\exp[-c_1\exp(c_2/h)]
```
for absolute $`b,c_1,c_2>0`$. The native lower increment follows from $`B(\max(e^{2H}-1,2^{d/j}-1))`$ at width $`j\le2n`$, with $`B(t)=\ln(2/(1+e^{-t/2}))`$. Taking the geometric mean with $`e^{-ad}`$ absorbs the transfer loss at small $`h`$ and bounds $`C(k)/u`$ by $`e^{-c d-b k(H+d/n)/2}`$. [Native increments (1) and transfer (3)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md)

Finally put $`r=e^{-1/n}`$. The normalized Poisson kernel at this radius is bounded pointwise by a polynomial of degree $`n-1`$ in both directions,
```math
 \frac{(1-r)^2}{|1-re^{i\theta}|^2}
 \le\frac{(1-r)^2}{(1-r^n)^2}
       \left|\sum_{j=0}^{n-1}r^j e^{ij\theta}\right|^2 .
```
This uses $`|1-r^n e^{in\theta}|\ge1-r^n`$. Every Fourier coefficient on the right is nonnegative and at most $`C/n`$. Integrating against $`\mu`$ and summing the last exponential in $`k`$ proves (7).

In additive Fourier coordinates the ordinary binary transition at time $`n`$ acts as a permutation times diagonal weights. Its squared singular values, with multiplicity, are $`F_n(t)=\prod_{j<n}\cos^2(\pi t x^j/p)`$. Their $`m`$th power sum divided by $`p`$ is $`W_m(x)`$. Thus the same estimate gives, for $`0\le s\le d/4`$,
```math
 \frac{\#\{t:F_n(t)\ge e^{-s}\}}{p u}
 \le e^s\left[C\sqrt{s/d+e^{-c_0/h}}\right]^d .                        \tag{10}
```
Choose $`L=\lfloor(s/d+e^{-c_0/h})^{-1}\rfloor`$, decreasing $`c_0`$ if necessary. Then $`L\ge1`$, $`Ls\le d`$, and each counted frequency contributes at least $`e^{-(L+1)s}`$ to the power sum. Equations (8)–(9) prove (10), including the stationary frequency. The dimension in (7) and (10) is the degree recovered from this specific word. In particular $`d=o(E)`$ along a slow sequence. These relative bounds allow $`E=o(n)`$ and leave the absolute power saving in (6) open.
