# The positive Abel trace at roots of doubling of growing degree

Write $`Q=\ln p`$, $`r=3/4`$, $`a=\log_2(4/3)`$. On $`\mathbb F_p`$ let $`D`$ be the difference walk $`v\mapsto xv+B-B'`$ for independent fair bits. The Abel trace at a single real probe is $`V=\mathrm{Tr}(I+p^2(rI-D)^*(rI-D))^{-1}`$. Suppose $`x^k=2`$ or $`x^k=-2`$ for a positive integer $`k`$. The same results hold with $`x^{-1}`$ in place of $`x`$, since transposition and a Fourier permutation preserve the singular values at this real probe.

* At every prime, for $`k=o(Q)`$, one has $`V\le p^{a/2+o(1)}`$, where $`a/2=0.207518\ldots`$.
* On one set of relative density one among the primes, every such root with $`k=o(Q)`$ satisfies $`V\le p^{o(1)}`$.
* On that same prime set, uniformly along $`k^2\ln(2+Q/k)+k\ln(2Q)=o(Q)`$, one has $`pV=C_k+o(1)`$. This includes every fixed $`k`$ and also $`k=o(\sqrt{Q/\ln(2Q)})`$. When $`k\to\infty`$ in this range, $`pV\to16/3`$.

Here $`C_k`$ is the explicit constant in the singular-value calculation for fixed radicals. That calculation gives $`pV\to C_k`$ at every prime for $`k\le4`$. No order condition on $`x`$ is imposed here. [Fixed radicals, equation (6)](how-completed-excursions-count-small-singular-values-of-the-affine-walk.md#exact-decay-at-square-cubic-and-fourth-roots-of-doubling)

## The estimate at every prime

In the Fourier basis write $`D^j e_l=F_j(l)e_{x^jl}`$, with $`F_j(l)=\prod_{i<j}\cos^2(\pi l x^i/p)`$. Take $`t=\lfloor\log_2(p)/k\rfloor`$, $`M=2^t`$, $`j=kt`$. In each residue class $`s\bmod k`$, the binary sum is a uniform interval of length $`M`$ times $`x^s`$, up to translation. Its Fourier modulus is at most $`\min(1,(2M\|lx^s/p\|)^{-1})`$, where the norm is distance to the nearest integer. At zero phase use one.

Partition each circle coordinate into $`M`$ equal intervals. Each resulting cube contains at most $`C^k`$ of the vectors $`(lx^s/p)_{0\le s<k}\bmod1`$, for an absolute $`C`$. Indeed these representatives are in $`\Gamma=\mathbb Z^k+p^{-1}(1,x,\ldots,x^{k-1})\mathbb Z`$. Rescale coordinate $`s`$ by $`2p^{1/k}2^{-s/k}`$. The resulting lattice is weakly stable, meaning that each nonzero sublattice has covolume at least one in its span. The image of the cube has side lengths at most four and is contained in a translate of a ball of radius $`2\sqrt{k}`$. The Gaussian lattice point bound for this scale gives $`C^k`$ in any translate. [Dual stability and the Gaussian bound](binary-growth-at-moving-roots-of-two-in-a-prime-cycle.md#counting-and-covering-the-digit-box)

The sum of the suprema of the one-dimensional Fourier bound over the $`M`$ intervals is at most $`C(1+\ln M)`$ by harmonic summation. Multiplying the estimates gives
```math
                  \sum_{l\in\mathbb F_p}\sqrt{F_j(l)}
                     \le [C(1+\ln M)]^k .
```
At most $`2^{1/2}r^{-j/2}[C(1+\ln M)]^k`$ frequencies have $`F_j(l)>r^j/2`$. By the truncated inverse bound these contribute at most their count to $`V`$, and the remaining error is $`O(p^{-1}r^{-2j})`$. Since $`k\ln(2+Q/k)=o(Q)`$ and $`j\le\log_2p`$, this proves the all-prime assertion. [Truncated inverse on the complement of the exceptional Fourier inputs](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions)

## Testing coefficient products instead of a common coefficient bound

On a dyad $`X<p\le2X`$ put $`Q_X=\ln X`$. Fix a sufficiently large absolute $`C_0`$. For every $`1\le k\le Q_X`$ define
```math
 s_k=C_0[k\ln(2+Q_X/k)+\ln(2Q_X)],\qquad L_k=Xe^{-s_k}.
```
We only use $`k`$ with $`s_k<Q_X/2`$. Outside $`O(X/Q_X^2)`$ primes in the dyad, simultaneously for either sign, every such $`k`$, and all the marked roots, no nonzero vector $`c\in\mathbb Z^k`$ with $`\prod_i\max(1,|c_i|)\le L_k`$ obeys $`\sum_{i<k}c_i x^i=0`$.

Indeed, put $`\sigma=1+k/Q_X`$. The number of vectors of the indicated product size is bounded by
```math
 L_k^\sigma
  \left(\sum_{u\in\mathbb Z}\max(1,|u|)^{-\sigma}\right)^k
       \le \exp[Q_X-s_k+O(k\ln(2+Q_X/k))].
```
Each nonzero tested polynomial has nonzero value at a complex root of $`T^k\mp2`$, by Eisenstein at two. Each conjugate value is at most $`2kX`$, so its integral norm costs at most $`k\ln(2kX)/Q_X`$ dyadic prime divisors. Summing over $`k`$ and the two signs proves the exceptional-prime estimate, hence the density assertion.

For $`l\ne0`$ let $`b_i=\lfloor\log_2(1/(2\|lx^i/p\|))\rfloor`$, $`0\le i<k`$, and $`U=\lfloor\log_2 L_k\rfloor`$. For any nonnegative integers $`m_i`$ of sum $`m\le U`$, the box $`b_i\ge m_i`$ contains at most $`C^k p\,2^{-m}`$ frequencies. To see this, majorize its indicator by the product of normalized Fejér kernels of orders $`2^{m_i}`$, multiplied by $`(\pi^2/4)^k2^{-m}`$. The kernel of order $`B`$ has integral one and is at least $`4B/\pi^2`$ on $`\|u\|\le1/(2B)`$. The mean of the product is exactly one since the sieve excludes every nonconstant surviving harmonic.

Write $`A_l=\prod_{i<k}|\sin(\pi lx^i/p)|^{-1}\le 2^{k+\sum b_i}`$. For any fixed $`\beta<1`$ with $`\beta>0`$, summing box counts over profiles with sum $`m<U`$ gives
```math
     \sum_{\sum b_i\lt U}A_l^\beta
       \le C_\beta^k p ,
```
using $`\sum_{m\ge0}\binom{k+m-1}{k-1}2^{-(1-\beta)m}=(1-2^{-(1-\beta)})^{-k}`$. Among the other frequencies, clip each profile to a dominated one of total $`U`$. Their union has size at most $`C^k p\,2^{-U}\binom{k+U-1}{k-1}=\exp(O(s_k))`$.

The identity for a binary interval in each of the $`k`$ residue classes gives $`F_j(l)\le\min(1,4^{-j}A_l^2)`$ at every time. Summing $`r^{-j-1}F_j(l)`$ on either side of $`j=\log_2 A_l`$ bounds the inverse column norm by $`C A_l^a`$. By concavity on squared inverse singular values, its contribution to the trace upper bound is at most $`\min(1,Cp^{-2}A_l^{2a})`$. Use $`\beta=2a<1`$ on the first group and the count on the second. Thus $`V\ll p^{-1}C^k+\exp(O(s_k))`$, including the $`O(p^{-2})`$ stationary contribution. This proves the second assertion. [Column estimate and Schur–Horn bound, equation (4)](how-completed-excursions-count-small-singular-values-of-the-affine-walk.md#short-powers-equal-to-doubling)

## When the whole second moment converges

The same boxes bound the maximum product. If $`\sum b_i>U`$, take the smallest integer $`d`$ for which $`\sum_i(b_i-d)_+\le U`$. This sum is greater than $`U-k`$. All $`2^d`$ multiples $`l,2l,\ldots,2^d l`$ lie in the corresponding clipped box, since multiplication by $`t`$ increases distance to an integer by at most the factor $`t`$. They are distinct since $`d\le\max b_i\le\log_2(p/2)`$. Thus $`2^d\le C^k p\,2^{k-U}`$ and $`\sum b_i\le U+kd`$. In the stated range $`k s_k=o(Q)`$, this gives $`A_l\le p^{1+o(1)}`$ uniformly. The normalized contribution to the $`2a`$ moment from $`\sum b_i\ge U`$ is therefore at most $`p^{-1+2a+o(1)}=o(1)`$. On the other profiles apply the preceding moment estimate at any fixed $`2a<\beta<1`$. Together they give
```math
     \frac1p\sum_{A_l>p^{1/8}}A_l^{2a}=o(1),\qquad l\ne0 .
```

Let $`J=\lfloor(\log_2p)/2\rfloor`$. For $`j<J`$, let $`m_i`$ count the times below $`j`$ in class $`i\bmod k`$. Each harmonic of $`F_j^2`$ in that class has index of magnitude at most $`2(2^{m_i}-1)`$, so its full coefficient product is at most $`2^{j+k}\le L_k`$ eventually. Thus the complete mean of $`F_j^2`$ is its integral on $`k`$ independent circle coordinates. With $`M_i=2^{m_i}`$, that integral is
```math
                 \prod_{i\lt k}\left(\frac{2}{3M_i}+\frac{1}{3M_i^3}\right).
```
This follows from the sum of squared counts of equal pair sums on an integer interval. Subtracting the zero frequency from all these means costs $`O(p^{-1}r^{-2J})=o(1)`$ after weighting and summing.

For $`j\ge J`$ and $`A_l\le p^{1/8}`$, $`\sum_{j\ge J}r^{-2j}F_j(l)^2\ll p^{1/2}3^{-2J}=o(1)`$. For the remaining $`l`$ the whole sum is at most $`C A_l^{2a}`$ by the same geometric series estimate. Its mean on those $`l`$ tends to zero as just proved.

Finally $`q=\mathrm{ord}_p(x)`$ satisfies $`2^q=\pm1\bmod p`$, so $`q\ge\log_2(p-1)>J`$ for large $`p`$. Each nonconstant inverse column has squared norm $`(1-3^{-q})^{-2}\sum_{j<q}r^{-2j-2}F_j(l)^2`$, by the exact Fourier cycle formula. Hence $`p^{-1}\|(rI-D)^{-1}\|_{\mathrm{HS}}^2=C_k+o(1)`$, with $`C_k`$ defined by summing the displayed product against $`r^{-2j-2}`$ for all $`j\ge0`$. Each term is bounded by $`r^{-2}(2r^2)^{-j}`$. In particular the squared inverse operator norm is $`O(p)`$, so regularization changes this normalized squared Hilbert–Schmidt norm by $`o(1)`$ in $`pV`$. For fixed $`j`$ and $`k>j`$, the displayed product equals $`(3/8)^j`$. Summable domination gives $`C_k\to r^{-2}/(1-(3/8)/r^2)=16/3`$.
