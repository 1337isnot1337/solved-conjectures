# When a binary trace difference first reaches an imaginary quadratic direction

Fix a positive integer $`D`$ and an odd prime $`p\nmid D`$ with a square root $`\iota`$ of $`-D`$ in $`\mathbb F_p`$. For a multiplier $`x\ne0,\pm1`$ put
```math
 b_j(x)=\frac{x^j-x^{-j}}{x-x^{-1}},\qquad
 Z_m(x)=\left\{\sum_{0\le j\lt m}e_j b_j(x):e_j\in\{0,1\}\right\}.
```
A hit at width $`m`$ is a pair $`A,B\in Z_m(x)-Z_m(x)`$ with $`B\ne0`$ and $`A=\iota B`$. Its cost is the total number of nonzero coefficients in its two signed representations, minimized over the representations. Negating $`A`$ exchanges the two square roots, so the least width and least cost are the same for both.

Let $`\alpha`$ be a fixed Salem number smaller than the plastic number, the real root of $`T^3-T-1`$. Write $`H=\ln\alpha`$ and $`2s=\deg(\alpha)-2`$. At every sufficiently large prime as above and every reduction $`x`$ of $`\alpha`$, the least width of a hit is
```math
                  m_*=\frac{\frac12\ln p-s\ln\ln p}{H}
                       +O_{\alpha,D}(1).                                 \tag{1}
```
At the primes in any dyad $`X\lt p\le2X`$, hits of bounded cost have a different scale. For any fixed $`w\ge2`$ and $`\theta>0`$, at most $`O_{\alpha,D,w,\theta}(X^{(w+1)\theta})`$ of the primes admit a hit of cost at most $`w`$ and width at most $`p^\theta`$ at any reduction of this source. In particular for every $`\theta<1/(w+1)`$ this excludes only a density-zero set of primes. A positive proportion of each large dyad split completely in the normal closure of $`\mathbb Q(\alpha,\sqrt{-D})`$ and have high-order reductions $`\mathop{\mathrm{ord}}_p x>\sqrt p`$. Indeed Chebotarev supplies the splitting density, and the two order exceptions in the reduction argument have density zero among all primes. Thus (1) and bounded-cost avoidance occur together at genuine high-order reductions. [High-order reduction argument](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## The two sides of the first hit

The native trace field $`F=\mathbb Q(\alpha+\alpha^{-1})`$ is totally real. In its distinguished real embedding the sums of the absolute values of $`b_j(\alpha)`$ up to width $`m`$ are $`O_\alpha(e^{mH})`$. At each other embedding they are $`O_\alpha(m)`$ by the unit-circle formula and the nonzero fixed denominator. Write $`V_m=e^{mH}m^s`$. Thus every signed sum $`C`$ has $`|N_{F/\mathbb Q}C|\ll_\alpha V_m`$. If a modular hit occurred, lift its two signed sums to the same native words. The native $`B`$ is nonzero since its reduction is nonzero. Total reality gives $`A^2+DB^2\ne0`$, whereas its norm is divisible by $`p`$. The same embedding bounds give
```math
                       p\le |N_{F/\mathbb Q}(A^2+DB^2)|
                           \ll_{\alpha,D} V_m^2.                          \tag{2}
```

In the other direction the native trace support has size $`|Z_m(\alpha)|\asymp_\alpha V_m`$. This uses the unshifted case of the sharp native support formula for these Salem numbers. Every distinction in the trace support survives reduction as long as $`C_\alpha V_m<p`$, by the single signed norm bound above. Choose the first integer $`m`$ with $`V_m>K_\alpha\sqrt p`$, for a sufficiently large fixed $`K_\alpha`$. Consecutive ratios of $`V_m`$ stay bounded, so reduction is injective there and $`|Z_m(x)|>\sqrt p`$. Two pairs in $`Z_m(x)^2`$ have the same value of $`z+\iota w`$. Their differences give a hit, since equal second coordinates would force equal first coordinates. Together with (2) this sandwiches $`V_{m_*}`$ between constant multiples of $`\sqrt p`$. Solving $`mH+s\ln m=\tfrac12\ln p+O_{\alpha,D}(1)`$ gives (1). [Unshifted trace support and its norm bound, (3)–(5)](when-one-shift-of-the-reciprocal-power-list-separates-every-binary-sum.md#fibers-of-the-shifted-recurrence)

## Bounded-cost avoidance at all slow marks of a prime

Let $`n=\lceil\log_2 p\rceil`$ and let $`h(x)=-n^{-1}\ln u_n(x)`$, where $`u_n(x)`$ is the collision probability of two independent fair binary words at the original powers $`1,x,\ldots,x^{n-1}`$. For $`0<\eta\le\eta_0`$ and width $`M\ge2`$, the number of primes in $`(X,2X]`$ admitting **any** high-order mark with $`h(x)\le\eta`$ and a hit of cost at most $`w`$ through width $`M`$ is at most
```math
 X^{\,C\eta^2/\ln(2+1/\eta)+o(1)}
         \,O_{D,w}\!\left((1+M)^w(1+M/\ln X)\right).                   \tag{3}
```
Here $`C,\eta_0>0`$ are absolute, $`w,D`$ are fixed and the $`o(1)`$ is uniform in $`\eta`$. In particular for each $`\theta<1/(w+1)`$ there exist constants $`\eta,c>0`$ such that, off $`O(X^{1-c})`$ primes, **every** high-order mark admitting a hit of cost at most $`w`$ through $`p^\theta`$ has $`u_n(x)\le p^{-c}`$. The fixed-source bound following (1) uses the same proof with just one polynomial.

The original-width inverse theorem assigns a marked algebraic unit $`\beta`$ satisfying
```math
        H_\beta=\ln M(\beta)\ll h(x),\qquad
        d=\deg\beta\ll n h(x)/\ln(2+1/h(x)).
```
The uniform Dubickas–Konyagin bound for each degree is $`\exp[O(dH_{\mathrm{cap}}+\sqrt d)]`$ under a common upper bound $`H_{\mathrm{cap}}`$ on logarithmic measure. Summing over these degrees bounds the number of source polynomials by the initial power of $`X`$ in (3). Degree-one reduction gives an evaluation map sending $`\beta`$ to $`x`$. [Original-width inverse theorem](binary-growth-from-the-order-or-a-moving-rational-return.md#separating-a-power-return) · [Uniform count of source polynomials](how-the-depth-of-a-scattering-channel-controls-the-exceptional-multiplier-count.md)

Multiply both signed trace sums by $`\beta-\beta^{-1}`$ and write the resulting Laurent values as $`A',B'`$. If the chosen words give a modular hit then $`B'`$ has nonzero reduction. A native identity $`(A')^2+D(B')^2=0`$ would put $`\sqrt{-D}`$ in $`\mathbb Q(\beta+\beta^{-1})`$, since the ratio of these two antisymmetric sums is invariant under inversion. A trace field containing an imaginary quadratic field forces an absolute positive lower bound for $`H_\beta`$. Choose $`\eta_0`$ small enough to exclude this possibility. In the fixed Salem case total reality gives the same exclusion. [Imaginary quadratic trace obstruction, (3)](binary-growth-from-a-reciprocal-sum-of-two-squares.md#a-native-obstruction-in-the-trace-field)

There are $`O_w((1+M)^w)`$ choices of the two signed words. Discard those for which the native $`B'`$ is zero. After clearing a monomial, the norm of the nonzero integer-polynomial value $`(A')^2+D(B')^2`$ has absolute logarithm at most $`d\ln(4(1+D)w^2)+4M H_\beta`$. Multiplication by the clearing monomial preserves the absolute norm. Each dyadic prime permitting this hit divides the norm, hence there are at most its logarithm divided by $`\ln X`$ possible primes. Summing proves (3). A fixed Salem source, independently of $`\eta`$, has constant $`d,H_\beta`$, yielding the claimed fixed-source bound.

Even unrestricted signed coefficients from $`\{-1,0,1\}`$ give few tests when the original support is small. For any $`\eta=\eta(X)\to0`$, put $`N=\lceil\log_2 X\rceil`$ and take $`2\le M\le N^2`$ with $`M\eta\ln(2/\eta)=o(N)`$. Only $`X^{o(1)}`$ primes in this dyad can have such a hit at any high-order mark with $`h(x)\le\eta`$. For this assertion choose the marked irreducible factor of the all-mask inverse polynomial. Its native collision cost at width $`n`$ is $`O(nh(x))`$ by the full-mask comparison, since projection to a factor only increases the return probability. A dissociated subset of its powers of size $`b`$ bounds that probability by $`2^{-b}`$ by conditioning. The largest such $`b`$ is therefore $`O(nh(x))`$. One lexicographically first representative per distinct binary endpoint has VC dimension at most $`b`$. A signed relation on a shattered set would exclude the lexicographically later of its two patterns while all outside bits are kept fixed in the replacement. Sauer's bound now gives native binary log support $`O(n\eta\ln(2/\eta))`$. Subdivide the $`M`$ sites into blocks of length at most $`n`$. Reversing indices expresses the negative powers using the same native supports, up to a monomial. Each signed track is a difference of two binary tracks. Thus the log number of possible pairs of Laurent values is $`O((1+M/n)n\eta\ln(2/\eta))=o(N)`$. Count distinct native pairs before summing prime factors. Their individual norm logarithms are $`O_D(d\ln(2M)+MH_\beta)`$, polynomial in $`N`$. The source count in (3) is $`X^{o(1)}`$ as well. [Full-mask transfer](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial)

The integer defining the direction can itself be chosen after observing the multiplier. For fixed $`w\ge2`$ and $`2\le M=p^{o(1)}`$, let $`D_*`$ be the least positive integer for which some hit of cost at most $`w`$ occurs through width $`M`$. Only directions with $`p\nmid D`$ and $`-D`$ a square modulo $`p`$ are admitted. On one density-one set of primes,
```math
             \frac{\ln D_*}{\ln p}\longrightarrow 1                      \tag{4}
```
along every sequence of high-order marks with $`h(x)\to0`$. This holds simultaneously for all fixed costs and all subpower width sequences. It holds on a density-one set of primes also for the reductions of each fixed Salem source in (1), without requiring $`h(x)\to0`$.

Indeed the preceding norm count summed over $`1\le D\le R`$ costs at most
```math
 X^{\,C\eta^2/\ln(2+1/\eta)+o(1)}\,
 O_w\!\left(R(1+M)^w\bigl(\ln(2R)+1+M/\ln X\bigr)\right).
```
The native height gap is absolute, including when the imaginary quadratic field varies. For each fixed $`\epsilon>0`$ choose $`\eta,\theta>0`$ small enough in terms of $`\epsilon,w`$. With $`R=(2X)^{1-\epsilon}`$ and $`M=(2X)^\theta`$ the count is $`O(X^{1-c_{\epsilon,w}})`$. In the fixed-source case use the same norm estimate without the source count. For the countably many choices $`w\ge2`$ and $`\epsilon=1/k`$, remove in each successive range of dyads the first $`l`$ exceptional sets, increasing $`l`$ slowly enough that their total fraction tends to zero. Each fixed test then holds eventually outside the removed primes. Any given subpower width eventually fits every fixed $`p^\theta`$, and any sequence with $`h(x)\to0`$ eventually meets each fixed rate cap. This proves the lower bound in (4). Taking $`A=B=b_1(x)=1`$ always gives $`D=p-1`$ with cost two, proving the matching upper bound.

## Forcing a hit from finite-field coverage

For every $`x\ne0,\pm1`$, the identity $`b_{j+1}(x)-x^{-1}b_j(x)=x^j`$ shows that if ordinary binary words of width $`m`$ cover the field, then $`Z_{m+1}(x)-x^{-1}Z_{m+1}(x)=\mathbb F_p`$. Consequently $`|Z_{m+1}(x)|\ge\lceil\sqrt p\rceil>\sqrt p`$. The preceding pair argument forces a hit. If the covering words have at most $`k`$ ones, apply the same argument to trace sums with at most $`k`$ ones. The resulting two signed differences have joint cost at most $`4k`$.

At every fixed $`\theta>0`$ there is a finite $`w_\theta`$ for which a hit of cost at most $`w_\theta`$ occurs through $`p^\theta`$ at **every** sufficiently large split prime and every high-order mark. Indeed the short exponential sum bound for the two bases $`x,x^{-1}`$ applies since their individual orders and the order of $`x^2`$ are at least $`\sqrt p/2`$. Split the positions below $`p^\theta`$ into $`k`$ disjoint consecutive intervals of comparable length, with $`k`$ fixed. For each nonzero additive frequency the normalized Fourier coefficient of $`b_j(x)`$ from any one interval is $`O_\theta(p^{-c_\theta})`$, using interval exponent $`\min(\theta/2,1/8)`$. Taking $`k>2/c_\theta`$ and applying finite Fourier inversion shows that choosing one term in each interval represents every field element, in particular $`\iota`$. This gives $`A=\iota`$ as a binary trace sum and $`B=b_1(x)=1`$ at total cost $`k+1`$. Thus (3) limits how small the cost at a prescribed width can be, even though the available powers have high order. [Short sums with several bases](short-exponential-sums-for-the-value-and-derivatives-of-geometric-powers.md#several-distinct-bases-in-the-same-sum)
