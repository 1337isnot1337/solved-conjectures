# One positive Abel trace at three quarters detects slow binary subset sums

Let $`p`$ be an odd prime, let $`x`$ have multiplicative order greater than $`\sqrt p`$ in $`\mathbb F_p`$, and put $`n=\lceil\log_2p\rceil`$. Write $`Y`$ for the number of distinct binary sums of $`1,x,\ldots,x^{n-1}`$. Let $`D`$ be the transition matrix of $`v\mapsto xv+B-B'`$, with independent fair bits $`B,B'`$. Either transpose convention for the transition matrix gives the same singular values. Fix $`r=3/4`$ once for all primes. The positive rational number
```math
  V=\mathrm{Tr}\,(I+p^2S)^{-1},\qquad S=(rI-D)^*(rI-D),
```
is a count of the small singular values of the full walk. A singular value $`s`$ of $`rI-D`$ receives weight $`1/(1+p^2s^2)`$. Equivalently,
```math
 V=\int_0^\infty e^{-t}\,\mathrm{Tr}\, e^{-tp^2S}\,dt .
```
For any sequence of these prime–multiplier pairs with $`p\to\infty`$,
```math
                    Y=p^{o(1)}\quad\Longleftrightarrow\quad V=p^{1-o(1)}.
```
Consequently **Lehmer's conjecture is equivalent to the existence of $`\epsilon>0`$ such that $`V\le p^{1-\epsilon}`$ at every sufficiently large prime and every multiplier of order above $`\sqrt p`$**. The same rational probe works at every prime. Both implications between $`Y`$ and $`V`$ below are pointwise finite-group estimates.

## An upper bound from dissociated positions

Let $`b`$ be the maximum size of a sublist with all binary sums distinct. Then
```math
  2^b\le Y\le\sum_{i=0}^b\binom ni,\qquad
  V\le 2np e^{-b/144}+\frac{C(4/3)^{2n}}p .                            \tag{1}
```
For the first upper bound choose the lexicographically first word for each sum. Any coordinate set on which these representatives realize every binary pattern is dissociated. Otherwise the later of two equal-sum patterns could be replaced by the earlier one in a representative. Apply the Sauer–Shelah inequality. In particular, if $`Y\ge p^\delta`$ for any fixed $`\delta>0`$, then $`b\ge c_\delta n`$.

In the Fourier basis use the convention $`D^j e_l=F_j(l)e_{x^jl}`$, where
```math
 F_j(l)=\prod_{i=0}^{j-1}\cos^2(\pi l x^i/p).
```
Put $`P_n=\sum_{j<n}r^{-j-1}D^j`$ and $`M=rI-D`$, so $`MP_n=I-r^{-n}D^n`$ and $`\|P_n\|\le (r^{-n}-1)/(1-r)`$. Let $`B_n=\{l:F_n(l)>r^n/2\}`$. On inputs supported off $`B_n`$, the error $`r^{-n}D^n`$ has norm at most $`1/2`$. If more than $`|B_n|`$ left singular directions had singular value at most $`1/(3\|P_n\|)`$, their span would contain a unit vector $`w`$ supported off $`B_n`$. Then
```math
  1/2\le |\langle MP_n w,w\rangle|
       \le \|P_n\|\,\|M^*w\|\le1/3 .
```
Bounding the weights of the other directions gives $`V\le |B_n|+9\|P_n\|^2/p`$.

For $`l\in B_n`$, the inequality $`1-u\le-\ln u`$ gives
```math
 \sum_{i\lt n}\cos(2\pi l x^i/p)
       \ge n+2\ln F_n(l)\ge (1+2\ln r)n-2\ln2>n/3
```
for large $`n`$. Fix a dissociated exponent set $`E`$ of size $`b`$ in the full interval. Its translates $`E_h=(E+h)\cap[0,n)`$, for integers $`|h|<n`$, are dissociated because translation of exponents multiplies all field elements by the same nonzero scalar. Every exponent appears in $`b`$ translates. Thus for some $`h`$ the cosine sum on $`E_h`$ is greater than $`b/6`$. Average over all $`l`$ the product of $`1+\theta\cos(2\pi l x^i/p)`$ on $`E_h`$, with $`\theta=1/12`$. Its mean is one by dissociation and character orthogonality. Since $`\ln(1+\theta u)\ge\theta u-\theta^2`$ for $`|u|\le1`$, the product is at least $`e^{b/144}`$ on this event. A union bound over fewer than $`2n`$ translates proves (1). The second term there tends to zero since $`(4/3)^2<2`$.

There is an unconditional saving at every sufficiently large prime. The full cosine sum exceeds $`n/3`$ on $`B_n`$. Since the first $`n`$ powers are distinct, character orthogonality gives the normalized exponential sum mean square $`1/n`$. Hence $`|B_n|\le 9p/n`$ and $`V\le 9p/n+O(p^{-1}(4/3)^{2n})`$. More sharply, the unconditional rank bound $`b\gg n(\ln\ln n/\ln n)^3`$ in (1) gives $`V\le p\exp[-c n(\ln\ln n/\ln n)^3]`$ for an absolute $`c>0`$. [Dissociation rank at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## A lower bound from repeated binary collisions

For all sufficiently large primes in this family there is an absolute $`c>0`$ such that
```math
            Y\le p^{1/16}\quad\Longrightarrow\quad
            V\ge\frac{cp}{(1+n)Y^6} .                               \tag{2}
```
Take $`j=3n`$. Let $`u`$ be the probability that two independent binary words of length $`j`$ have equal sums. At length $`n`$ this probability is at least $`1/Y`$ by Cauchy–Schwarz. Requiring equality separately in each of the three blocks gives $`u\ge Y^{-3}`$. Fourier inversion gives $`p^{-1}\sum_lF_j(l)=u`$, so at least $`pu/2`$ starts have $`F_j(l)\ge u/2`$.

Take $`T=j+1+\lceil64/u\rceil`$, which is below the order of $`x`$ for large $`p`$ because $`u\ge p^{-3/16}`$. For $`F_T(l)>r^T`$, the arithmetic-geometric mean inequality gives
```math
 \mathrm{Re}\,\frac1T\sum_{i\lt T}\exp(2\pi i l x^i/p)>2r-1=1/2 .
```
The mean squared modulus of this normalized exponential sum is $`1/T`$. On expanding the squared modulus of the normalized sum, only the $`T`$ diagonal terms survive the average over $`l`$, since all powers in the block are distinct. Thus the number of such starts is at most $`4p/T\le pu/16`$. Discard them and the zero frequency. Greedy selection gives at least $`c_0pu/T`$ remaining starts $`l`$ with disjoint frequency sets $`\{x^i l:0\le i\le T\}`$. Each choice excludes at most $`2T+1`$ starts on its cycle.

For each selected start form $`f_l=\sum_{i<T}r^{-i-1}D^i e_l`$. These vectors have disjoint supports, as do $`Mf_l=e_l-r^{-T}D^T e_l`$. Therefore $`\|Mf_l\|\le2`$, whereas the $`j`$th coordinate gives $`\|f_l\|\ge r^{-j-1}u/2`$. The same norm ratio holds as an upper bound on their whole span. By the min–max principle at least $`c_0pu/T`$ singular values of $`M`$ are at most $`4r^{j+1}/u`$. Since $`(4/3)^3>2^{19/16}`$, this is $`O(p^{-3\log_2(4/3)+3/16})=o(1/p)`$. Each contributes at least $`1/2`$ to $`V`$ for large primes. Finally $`u/T\gg u^2/(1+n)`$, proving (2).

A bound $`V\le p^{1-\epsilon}`$ would give $`Y\ge p^{\min(1/16,\epsilon/6)-o(1)}`$ by (2), uniformly. Conversely (1) turns any uniform positive support exponent into a power saving in $`V`$. The ordinary high-order binary support criterion is equivalent to Lehmer: a small atom exponent lifts to a unit of small logarithmic Mahler measure, and if the gap fails then fixed units of arbitrarily small measure have high-order reductions on positive proportions of primes with the required slow support. [Original-width criterion and prime quantifiers](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md) · [High-order reductions of fixed units](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

The elementary estimate $`V\le p`$ follows from the weights. The uniform improvement of its exponent remains open.
