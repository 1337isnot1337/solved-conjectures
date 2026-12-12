# The density of slow binary jump lists at orders near the square root

Fix $`C>0`$ and put $`n=\lceil C\log p\rceil`$. Write $`S_n(x)`$ for the binary subset sums of $`1,x,\ldots,x^{n-1}`$ and $`b_n(x)`$ for the maximum number of these sites with distinct binary subset sums. An eligible multiplier has order $`q\ge(\log_2p)^2`$. Count a prime just once if it has any eligible multiplier satisfying the test in question.

Here is a quantitative bound at a **fixed** growth threshold, including orders a fixed power above $`\sqrt p`$. Write $`\Delta(\tau)`$ for the limit superior, as $`X\to\infty`$, of the proportion of primes in $`(X,2X]`$ having a passing multiplier of order at most $`p^\tau`$. Use either test below, with $`C`$ fixed and its positive parameter sufficiently small.

| Test | Admissible catalogue exponent $`\Gamma`$ |
| --- | --- |
| $`\lvert S_n(x)\rvert\le p^{Cu}`$ | $`Cu^2/[8(\log(1/u)-K)]`$ for an absolute $`K`$ |
| $`b_n(x)\le\beta n`$ | $`10C(\log64)\beta^2`$ |

A catalogue exponent means that off a set of primes of dyadic relative density zero there are at most $`X^{\Gamma+o(1)}`$ candidate nontorsion algebraic unit polynomials for the whole dyad. The degree is $`O_C(\log X)`$ and the logarithmic Mahler measure is bounded.

Put $`a=(1-\Gamma)/2`$, $`\theta=1-(1+\log\log2)/\log2`$ and $`F(v)=v^\theta/\log^{3/2}(2/v)`$ for $`0<v\le1`$, with $`F(0)=0`$. For $`\Gamma<1/4`$ the following bounds have an absolute implied constant:

```math
 \begin{aligned}
  \Delta(\tau)&=0 &&(0\le\tau\le a),
  \\ \Delta(\tau)&\ll F\big((\tau-a)/a\big) &&(a<\tau\le1/2),
  \\ \Delta(1/2+s)&\ll F\big(v/(1-v)\big),
       \quad v=\max(\Gamma,2s) &&(0\le s\le1/8).
 \end{aligned}                                                          \qquad (1)
```

In particular the bound at $`\sqrt p`$ applies unchanged all the way to $`p^{(1+\Gamma)/2}`$. At each of those orders the fraction of primes with even one slow multiplier has upper limit

```math
 \ll_C \frac{u^{2\theta}}{\log^{3/2+\theta}(1/u)}
 \quad\text{for the support test},\qquad
 \ll_C \frac{\beta^{2\theta}}{\log^{3/2}(1/\beta)}
 \quad\text{for the rank test}.                                        \qquad (2)
```

Thus one can prescribe a small exceptional proportion and retain a fixed positive rank fraction on all remaining primes, uniformly over the order interval. At fixed growth threshold, (1) also bounds the actual dyadic proportions, up to an additive error tending to zero uniformly over $`0\le\tau\le5/8`$. Indeed the proportions increase in $`\tau`$, and the piecewise upper bound is continuous, so upper bounds on a finite mesh suffice. The prime limit in (1) and (2) precedes the limit in the growth threshold. Taking successive fixed thresholds recovers the moving-threshold conclusion up to $`p^{1/2+o(1)}`$.

## A catalogue selected by measured rank

On a dyad there are $`O_C(1)`$ possible widths. Fix one. If the rank is at most $`\beta n`$, the first $`\lfloor\beta n\rfloor+1`$ sites have a signed return. Removing initial zero coefficients and normalizing the leading sign yields a polynomial with leading and constant coefficients $`\pm1`$. Pool all its monic irreducible factors over all such signed words, at cost $`\exp(\beta n\log3+O(\log n))`$. Some pooled factor $`P`$ vanishes at $`x`$. Its degree is at most $`\beta n`$ and its measure is at most $`\sqrt{n+1}`$ by Jensen and Parseval. If $`P=\Phi_j`$, the reduced order divides $`j`$, hence $`\varphi(q)\le\deg P`$. This is impossible for large $`p`$ since $`\varphi(q)\ge q/(1+\log_2q)`$ and $`q\ge(\log_2p)^2`$. The elementary totient inequality follows by bounding the $`i`$th smallest distinct prime divisor below by $`i+1`$.

Let $`M=\sum_{i\le\beta n}\binom ni\le\exp(nh(\beta))`$, where $`h(\beta)=-\beta\log\beta-(1-\beta)\log(1-\beta)`$. A family of lexicographically first words representing the distinct modular sums cannot shatter a dependent set of sites. In a representative with the later of two coincident site patterns one could replace it by the earlier pattern. Sauer's lemma therefore gives $`\lvert S_n(x)\rvert\le M`$. [Binary representatives and rank](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md#one-return-probability-at-exactly-the-word-length)

For each nontorsion $`P`$ choose a root $`\alpha`$. Stop at the first native prefix with more than $`M`$ distinct sums, or at $`n`$ if none exists. The stopped prefix has at most $`2M`$ values. For each pair of different values discard the primes dividing their difference norm. Each log absolute norm is $`O(n\log(2n))`$ by the degree and measure bounds above. In all this discards at most $`X^{C\beta\log3+2Ch(\beta)+o(1)}`$ primes, a zero proportion for sufficiently small fixed $`\beta`$. At a surviving mark, an early crossing would give strictly more than $`M`$ modular sums. The native and modular binary partitions therefore agree at width $`n`$, and the native rank equals the measured rank.

The native rank bound is $`b_n(\alpha)/n\ge\frac1{10}\min(1,\log M(\alpha)/(2\log64))`$. Hence $`\deg P\le\beta n`$ and $`\log M(\alpha)\le20(\log64)\beta`$. For small enough $`\beta`$ the latter cap is strictly below the log of the plastic number. The Dubickas–Konyagin count at this fixed cap $`H_0>0`$ is $`\exp((1/2+o_{H_0}(1))dH_0)`$ in degree $`d\to\infty`$. Bounded degrees cost only a fixed number of labels. Summing over degrees yields the catalogue exponent in the table. Filtering by the measured rank saves a factor of order $`\log(1/\beta)`$ in the exponent compared with using the support ceiling $`\exp(nh(\beta))`$ alone. [Native dissociation bound](periodic-dissociated-powers-and-the-mahler-gap.md) · [Dubickas and Konyagin, theorem (ii)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=3)

## Counting native labels for the support test

Under the support test the same stopped-prefix sieve works with $`M=e^{un}`$ and initial rank bound $`b_n(x)\le un/\log2`$. Its dyadic cost is $`X^{Cu(2+\log3/\log2)+o(1)}`$. Consequently each passing mark has a nontorsion label with native width-$`n`$ support of size at most $`e^{un}`$. We give the degree and measure estimates for these labels to specify the coefficient in the first row of the table.

Write $`S_j=S_j(\alpha)`$, $`H=\log M(\alpha)`$ and $`d=\deg\alpha`$. A native largest atom is at most $`e^{-n I(H)}`$ where $`I(H)=H+O(H^2)`$ near zero and $`I`$ increases. Thus $`H=O(u)`$. Also, $`k`$ disjoint bases of $`d`$ real dimensions have at least $`(1+k)^d`$ subset sums. Indeed the number of subset sums bounds the number of independent sublists from below: adding a nonzero vector gains a sum in every occupied fiber of the projection along its span, so deletion and projection give induction. An independent ordered $`i`$-tuple has at least $`k(d-i)`$ possible continuations. Dividing by the factorial and summing proves the bound. Consecutive blocks of $`d`$ powers give $`d\log(1+\lfloor n/d\rfloor)\le un`$, whence $`d/n\ll u/\log(1/u)`$, using first $`d\le un/\log2`$. [Native atom inequality](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

The following packing estimate retains all the earlier sums. Put $`J=(1-e^{-2H})/2`$. Invert $`\alpha`$ if necessary so that the strictly contracting conjugates have total real dimension $`r\le d/2`$; this preserves support cardinalities by reversal. On these conjugates use the real multiplication matrix $`A`$ in coordinates with $`AA^{\mathsf T}=I-2Jvv^{\mathsf T}`$ and $`\|v\|=1`$, where $`v`$ is the normalized digit vector. Indeed for the original contraction $`T`$ with cyclic digit vector $`v_0`$, conjugate by the inverse square root of $`\sum_{i\ge0}T^iv_0v_0^{\mathsf T}(T^{\mathsf T})^i`$. The difference from the identity has rank one; its size follows from $`|\det A|=e^{-H}=a`$. Let $`h=a\sqrt{2J}`$ and let $`W_j`$ be the stable signed sums with digit vector $`hv`$, with convex hull $`Z_j`$. Equality between native signed words implies equality between their stable images. [Stable companion coordinates](binary-entropy-at-small-mahler-measure.md#stable-companion-and-entropy)

For a sign of mean $`\mu`$, put $`D=\pm1-\mu`$. If $`G`$ is an independent standard Gaussian, the density of $`AG+hDv`$ relative to that of $`G`$ at $`y`$ equals $`a^{-1}e^{-z^2/2}\mathbb E\exp(zD-JD^2)`$, $`z=h\langle y,v\rangle/a^2`$. Since $`|D|\ge1-|\mu|`$ and $`\mathbb E e^{zD}\le e^{z^2/2}`$ by Hoeffding, this is at most $`\exp(H-(1-|\mu|)^2J)`$. Iterate for independent signs and translate by their actual mean.

For $`k\ge m`$ and $`0<\epsilon\le1/2`$ take a maximal $`\sqrt r`$-separated set of $`N`$ centers in $`\epsilon Z_m`$. Choose one uniformly and realize it as the mean of a random $`Y\in W_k`$ by biasing just the first $`m`$ signs, each by at most $`\epsilon`$. The density of $`Y+A^kG`$ is bounded by $`(C_1^r/N)\exp(k(H-J)+2\epsilon mJ)`$. Indeed the sum of Gaussian densities around separated centers is at most $`C_1^r`$ by packing balls of radius $`\sqrt r/2`$ in successive shells of thickness $`\sqrt r`$. Balls of radius $`\sqrt r`$ about the same centers cover $`\epsilon Z_m`$. After dilation, $`2Z_m+B_r(\sqrt{2r})`$ has volume at most $`N(C_2/\epsilon)^r`$, by the Euclidean ball volume formula. Here $`B_r(R)`$ is the radius-$`R`$ ball. Since $`\Pr(\|G\|\le\sqrt{2r})\ge1/2`$, any translate of $`A^k(W_m-W_m)`$ carries $`Y`$-mass at most $`(C_3/\epsilon)^r\exp(-kJ+2\epsilon mJ)`$, using $`|\det A|^k=a^k`$.

Choose a maximal collection of disjoint translates of $`A^kW_m`$ centered in $`W_k`$. Their difference-set translates cover $`W_k`$, so their count is at least the reciprocal of this last bound. Each supplies a disjoint translate of the entire native length-$`m`$ signed support inside the length-$`(m+k)`$ support. Signed and binary supports have the same cardinality. Taking $`\epsilon=\min(1/2,r/(2mJ))`$ gives
```math
 \log|S_{m+k}|\ge\log|S_m|+kJ-O\big(r\log(2+mJ/r)\big).
```

Set $`m=d\lfloor1/u\rfloor`$ and $`k=n-m`$. For small $`u`$ we have $`k\ge m`$, $`mJ=O(d)`$ and $`\log|S_m|\ge d\log(1+\lfloor1/u\rfloor)`$. It follows that $`(d/n)(\log(1/u)-O(1))\le u-J`$. Using $`H=J(1+O(u))`$ and $`J(u-J)\le u^2/4`$ gives $`dH\le nu^2/[4(\log(1/u)-K)]`$ for an absolute $`K`$. Apply the same Dubickas–Konyagin count, binning $`H`$ below its cap at fixed mesh size, then letting the mesh tend to zero after the prime limit. This gives the first catalogue exponent.

## Orders on either side of the square root

Fix $`\xi>0`$ small and set $`Y=X^{a-\xi}`$. Each candidate $`\alpha`$ of degree $`d`$ and log measure $`H`$ satisfies $`0<|N(\alpha^j-1)|\le2^d e^{jH}`$ for $`j\ge1`$. A reduced root of order $`q\le Y`$ makes $`p`$ divide such a norm. Summing the logarithms through $`Y`$ over the entire catalogue costs $`X^{\Gamma+o(1)}O(Y\log X+Y^2)`$. Dividing by $`\log X`$ bounds the number of affected dyadic primes. Its relative proportion tends to zero since $`\Gamma+2(a-\xi)=1-2\xi`$. This proves (1) below $`a`$ by choosing $`\xi<a-\tau`$.

For $`a\le\tau\le1/2`$ it remains to exclude a divisor of $`p-1`$ between $`y=Y`$ and $`z=(2X)^\tau`$. For $`\tau=1/2+s`$ use instead the smaller of $`q`$ and $`(p-1)/q`$. It lies between $`y=\tfrac13\min(Y,X^{1/2-s})`$ and $`z=\sqrt{2X}`$. This single interval covers both sides of the square root, including when their lengths differ. In either case $`y\le\sqrt{2X}`$, $`2y\le z\le y^2`$ for large $`X`$ and sufficiently small fixed $`\xi`$. Ford's shifted-prime divisor bound with shift $`-1`$ and his integer divisor estimate give at most $`O((X/\log X)F(\log(z/y)/\log y))`$ primes. These implied constants are absolute for the fixed shift. Divide by the dyadic prime count and let $`\xi\downarrow0`$. Continuity gives (1), including the endpoint $`\tau=a`$. Substitution gives (2). [Ford, Theorems 1(v) and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12)

There is a limit to removing all primes that have a divisor in a fixed band. For each fixed $`0<s<1/8`$, Bombieri–Vinogradov applied to prime moduli $`l`$ in $`[X^{1/2-3s/5},X^{1/2-2s/5}]`$ gives $`\gg sX/\log X`$ incidences $`p\equiv1\bmod l`$ on the dyad, by Mertens' estimate. Each $`p-1`$ has at most two such prime factors. Its complementary divisor belongs to $`[p^{1/2+s/3},p^{1/2+2s/3}]`$ for large $`X`$. Those primes therefore have lower dyadic proportion $`\gg s`$. Excluding them solely by the divisibility $`q\mid p-1`$ discards a positive proportion. Improving this to a density-one fixed-rate conclusion above $`\sqrt p`$ requires information linking the divisor to the marked root.
