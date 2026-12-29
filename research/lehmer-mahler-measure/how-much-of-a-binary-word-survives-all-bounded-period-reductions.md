# How much of a binary word survives all bounded-period reductions

Let $`\alpha`$ be a nontorsion algebraic unit, $`O=\mathbb Z[\alpha]`$, $`d=[\mathbb Q(\alpha):\mathbb Q]`$, and $`H=\ln M(\alpha)`$. Given a fair binary word $`W(T)=\sum_{i<n}B_iT^i`$, observe $`W(\alpha)`$ in every finite quotient ring of $`O`$ in which the multiplicative order of $`\alpha`$ is at most $`L`$. These are observations of the **same bits**. Write $`E_{n,L}`$ for minus the logarithm of the probability that two independent words agree on all the observations. Denote the ordinary endpoint collision entropy at a prime-field multiplier by $`E_n(x)`$.

Put $`D_L(T)=\prod_{j=1}^{L}\Phi_j(T)`$, with $`\Phi_j`$ the cyclotomic polynomial. All the observations together distinguish precisely the residue classes modulo $`D_L(\alpha)O`$. Write $`K_L`$ for the log index of this ideal. For every $`L\ge1`$, including varying degrees and units,
```math
 \begin{aligned}
 K_L&=H\sum_{j\le L}\varphi(j)+O\big(d(1+H)L\big),
 \\ K_L&\le d\ln(2L)+(4L^2-1)H/3 .
 \end{aligned}                                                        \tag{1}
```
The constants are absolute. Hence $`E_{n,L}\le K_L`$ regardless of the number, sizes, or residue degrees of the quotient rings.

At the original width $`n=\lceil\log_2 p\rceil`$, take any prime-field reduction $`x`$ of the source. Along any sequence satisfying $`H\to0`$, $`d(1+H)=o(H\sqrt n)`$ and $`L/\sqrt n\to c`$ for a fixed $`c>0`$,
```math
             \frac{E_n(x)}{nH}\longrightarrow 1,\qquad
             \frac{E_{n,L}}{E_n(x)}
                   \longrightarrow \min\left(1,\frac{3c^2}{\pi^2}\right).       \tag{2}
```
When $`c>\pi/\sqrt3`$, the observations recover the full binary equality partition for all sufficiently large primes on the sequence. The converse below this threshold in (2) loses a positive fraction of the original collision entropy. The existence of these moving small-measure sources would itself contradict Lehmer's conjecture. Fixed Pisot and Salem sources in $`(1,2)`$ give the same cutoff unconditionally for log support.

## What repeated periods count

For any finite nonempty list of periods $`S`$, put $`J(S)=\{j:j\mid s\text{ for some }s\in S\}`$. All observations with orders dividing a member of $`S`$ factor through the product of the rings $`O/(\alpha^s-1)O`$ for $`s\in S`$. Each such ring is finite since its defining element has nonzero norm. Their joint kernel is
```math
       \bigcap_{s\in S}(\alpha^s-1)O
                         =\left(\prod_{j\in J(S)}\Phi_j(\alpha)\right)O.        \tag{3}
```
To prove equality localize at any maximal ideal, of residue characteristic $`\ell`$. Let $`t`$ be the multiplicative order of the residue of $`\alpha`$. A factor $`\Phi_j(\alpha)`$ is a nonunit there precisely when $`j=t\ell^a`$ for some $`a\ge0`$. Indeed if $`j=h\ell^a`$ with $`\ell\nmid h`$, the roots in characteristic $`\ell`$ are exactly the primitive $`h`$th roots, by reduction of the cyclotomic factorization. The possible nonunit indices in $`J(S)`$ therefore form a divisibility chain. Its largest member, if present, divides one $`s\in S`$. Every nonunit factor thus occurs in that single $`\alpha^s-1`$. The asserted principal ideal is contained in every ideal on the left, and locally it equals this one; if the chain is empty all local ideals are the unit ideal. Finite intersections commute with localization, so (3) holds in the original power order, including at ramified and index primes.

Each principal factor contributes the log of its absolute field norm to the log index, by the determinant of multiplication on the integral power basis. Thus each $`j\in J(S)`$ contributes the nonnegative weight $`\ln|N(\Phi_j(\alpha))|`$ exactly once. Two periods $`a,b`$ duplicate precisely $`\ln|N(\alpha^{\gcd(a,b)}-1)|`$ of their combined log indices. Taking all periods through $`L`$ proves the kernel claim above (1).

## Two degree-uniform bounds for the joint index

Write $`R_s=|N(\alpha^s-1)|`$ and $`a_s=\ln R_s-sH`$. One has $`1\le R_s\le 2^d e^{sH}`$. The degree-uniform mean estimate (DA1) gives $`\sum_{s=X}^{2X-1}a_s\ge -C d(1+H)X`$ for integer $`X\ge d`$, since the mean of $`s`$ on that interval is exactly $`(3X-1)/2`$. The pointwise upper bound $`a_s\le d\ln2`$ then bounds the sum of the absolute values by $`C'd(1+H)X`$. The same absolute-value bound holds for $`1\le X<d`$ by $`-2dH\le a_s\le d\ln2`$. [Degree-uniform cyclic-resultant estimate, (DA1)](degree-uniform-average-of-cyclic-resultants.md)

Let $`\mathcal M(y)=\sum_{r\le y}\mu(r)`$ denote the Mertens function. Inverting the factorization of $`\alpha^s-1`$ and summing gives the exact identity
```math
         K_L-H\sum_{j\le L}\varphi(j)
                 =\sum_{s\le L}a_s\,\mathcal M(L/s).                        \tag{4}
```
Indeed $`\sum_{s\mid j}s\mu(j/s)=\varphi(j)`$. Use the classical estimate $`|\mathcal M(y)|\ll y/\ln^2(2y)`$ for $`y\ge1`$, for example Davenport's Möbius sum bound at frequency zero. For $`X=2^i\le L`$ the absolute contribution from $`X\le s<2X`$, cut off at $`L`$, is at most $`C d(1+H)L/(1+\ln(L/X))^2`$. The denominators give a summable sequence from the largest dyadic block back to the first. This proves the first bound in (1). In particular its leading term is asymptotic to $`3HL^2/\pi^2`$ when $`L\to\infty`$ and $`d(1+H)=o(HL)`$, by the summatory totient estimate. [Davenport's Möbius sum estimate](https://doi.org/10.1093/qmath/os-8.1.313)

For the second bound set $`J=2L`$. The Vandermonde product $`V_J(T)=\prod_{r<J,\ r\ge1}(T^r-1)^{J-r}`$ is divisible by $`D_L(T)^L`$: for each $`j\le L`$, the term $`r=j`$ already provides $`L`$ copies of $`\Phi_j`$. The remaining factors have nonzero integer norms. For $`|z|=1`$, the Vandermonde determinant on $`1,z,\ldots,z^{J-1}`$ gives $`|V_J(z)|\le J^{J/2}`$ by Hadamard. The maximum modulus principle gives the same bound inside the unit disk. Reflection at the exterior embeddings costs at most $`M(\alpha)^{J(J^2-1)/6}`$, the exponent being the degree of $`V_J`$. Taking norms gives $`L K_L\le(dJ/2)\ln J+J(J^2-1)H/6`$, as required. [Vandermonde norm bound](short-period-groups-of-salem-automorphisms.md#what-a-proof-using-short-periods-would-require)

The second bound also gives an obstruction at an arbitrary slow original multiplier. Write $`h=E_n(x)/n`$, assume $`\mathrm{ord}_p(x)>\sqrt p`$, and take the same marked unit source furnished by the scalar inverse theorem, with $`d\ll nh/\ln(2+1/h)`$ and $`H\ll h`$ for small $`h`$. Then the collision entropy of this entire family of observations is at most
```math
          C E_n(x)\left(\frac{\ln(2L)}{\ln(2+1/h)}+\frac{L^2}{n}\right).
```
In particular it is $`o(E_n(x))`$ whenever $`L^2=o(n)`$ and $`\ln(2L)=o(\ln(2+1/h))`$. This comparison observes the same word at the supplied algebraic source. Exact equality of the original and native word partitions is proved below in the range of (2). [Single-mark source and degree bound](binary-growth-from-the-order-or-a-moving-rational-return.md#separating-a-power-return)

## Passing from quotient size to original binary words

The following test applies to any nonzero ideal $`\mathfrak a`$ of the power order. Write $`K=\ln[O:\mathfrak a]`$. If $`w=W(\alpha)\ne0`$ is a signed difference of two $`m`$-bit words and belongs to $`\mathfrak a`$, then the inclusion $`wO\subseteq\mathfrak a`$ and the bounds at the individual conjugates give
```math
                  e^K\le |N(w)|\le m^d e^{(m-1)H}.                         \tag{5}
```
Consequently any prefix with $`d\ln m+(m-1)H<K`$ has exactly its native equality partition after reduction. The collision entropy of this prefix lower-bounds that of the full reduced word, since convolving with an independent suffix cannot increase the squared $`\ell^2`$ norm. The support of the full reduced word also contains the prefix support. Both log support and collision entropy are at most $`K`$ and at most their respective native full-word values.

Uniformly in the unit, the native support at width $`n`$ has log size at most $`nH+d\ln(Cn)`$. To see this, divide each archimedean coordinate by $`\max(1,|\sigma\alpha|)^{n-1}`$. The scaled endpoints lie in a ball of radius $`n`$ in the maximum archimedean norm. Their spacing is at least $`e^{-(n-1)H/d}`$ by the nonzero integer norm of a difference. Comparing disjoint half-spacing balls with the enlarged ball in real dimension $`d`$ proves the bound with an absolute $`C`$. For small $`H`$, the finite reflected Gaussian estimate gives native collision entropy at least $`mH(1-Ce^{-c_1/H})`$ at every width $`m`$, with absolute constants. [Finite native collision bound](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

In (2), $`nH\to\infty`$, $`d\ln(Cn)=o(nH)`$, and the norm bound (5) is strictly smaller than $`p`$ even at $`m=n`$. Thus the given reduction $`x`$ has the entire native binary partition. Meanwhile (1) gives $`K_L/(nH)\to 3c^2/\pi^2`$. Applying (5) with $`\mathfrak a=D_L(\alpha)O`$ and
```math
          m=\max\left(0,\min\left(n,\left\lfloor
                     \frac{K_L-d\ln n-1}{H}\right\rfloor\right)\right)
```
shows that $`m/n\to\min(1,3c^2/\pi^2)`$. The native prefix collision lower bound and the two full-word upper bounds prove (2). Above the threshold (5) applies to all $`n`$ bits.

For fixed real Pisot or Salem $`1<\alpha<2`$, $`H=\ln\alpha`$, and the same proof yields for all widths and period bounds
```math
        \ln\big|\{W(\alpha)\bmod D_L(\alpha)O: W\text{ binary of width }n\}\big|
                         =\min(nH,K_L)+O_\alpha(\ln(2n)).                    \tag{6}
```
Indeed the ordered native real endpoints at width $`m`$ have consecutive gaps at most one. Inductively the next set is the union of the old set and its translate by $`\alpha^m`$, and the old range has length $`(\alpha^m-1)/(\alpha-1)\ge\alpha^m-1`$. This proves that there are at least $`\alpha^m`$ distinct endpoints. The same $`m`$ as above therefore yields (6). Since $`H<\ln2`$, all sufficiently large reducing primes have the native original-width partition by (5). In particular the golden ratio gives an unconditional example with normalized log-support limit $`\min(1,3c^2/\pi^2)`$ at $`L/\sqrt n\to c`$.

## An observation using only prime fields for the golden ratio

For $`\phi=(1+\sqrt5)/2`$, take only reductions into prime fields at which $`\phi`$ has order at most $`L`$. The joint kernel of these reductions has log index at least $`(1/2+o(1))L\ln L`$. Therefore these field observations alone recover the entire original binary partition whenever $`L\ge (2\ln\phi+\epsilon)n/\ln n`$, for any fixed $`\epsilon>0`$ and sufficiently large $`n`$.

To see this, put $`v=1/\phi<1`$. Cyclotomic inversion at the conjugates $`\phi,-v`$ gives
$`\ln |N(\Phi_k(\phi))|=\varphi(k)\ln\phi+O(1)`$: after reflection each error is bounded by $`\sum_{s\ge1}-\ln(1-v^s)<\infty`$. Work in the maximal order $`\mathbb Z[\phi]`$ and take a sufficiently large odd $`k`$. If a prime ideal above $`\ell`$ divides $`\Phi_k(\phi)`$ and the residue order $`t`$ is less than $`k`$, then $`k=t\ell^a`$ with $`a\ge1`$ by (3). Here $`\ell`$ is odd, and the only ramified prime $`5`$ is excluded because the residue $`3\bmod 5`$ has order four. At an unramified odd prime the valuation of $`u^\ell-1`$ exceeds that of $`u-1`$ by exactly one when $`u\equiv1`$ modulo the prime. Apply this to the ratio of successive powers with exponents $`t\ell^{a-1},t\ell^a`$. Its cyclotomic factors other than $`\Phi_k(\phi)`$ are local units since their prime-to-$`\ell`$ index is a proper divisor of $`t`$. Hence every such nonprimitive prime ideal has valuation one. Their total norm contribution is at most $`\prod_{\ell\mid k}\ell^2\le k^2`$. As $`\varphi(k)\ge\sqrt{k/2}`$, there must be a prime ideal with residue order exactly $`k`$.

At an odd inert prime $`\phi^{\ell+1}=-1`$ by the residue norm, excluding odd order. The prime $`2`$ gives order three. Thus for all sufficiently large odd $`k`$ a split prime $`\ell\ge k+1`$ supplies a prime-field observation of order $`k`$. Its other reduction $`-\phi^{-1}`$ has order $`2k`$, so distinct odd indices here give distinct rational primes. The Chinese remainder theorem gives the claimed lower bound upon summing $`\ln k`$ over odd $`k\le L`$. Equation (5) gives full-word recovery. Equation (6) also applies as an upper bound on what these field observations distinguish.
