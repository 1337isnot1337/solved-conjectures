# A Mahler lower bound from initial power sums and exterior directions

Let $`F`$ be a monic complex polynomial of degree $`D\ge2`$, with roots $`z_i`$ counted with multiplicity. Write $`H=\log\max_i|z_i|>0`$ and $`L=\log M(F)\le1`$. Suppose its power sums satisfy $`|\sum_i z_i^k|\le D`$ for $`1\le k\le t`$. Then
```math
 L\ \ge\ \frac{t}{8\log(16e)}
          \left(H-\frac{4\log D}{t}\right)_+^2 .
```
In particular, if $`t\ge\delta D`$ and $`H\ge b/\sqrt D`$ for fixed positive $`\delta,b`$, then in sufficiently large degree $`L\ge\delta b^2/(32\log(16e))`$. This lower bound applies in every reciprocal signature, and also to nonreciprocal polynomials. The power-sum hypothesis holds whenever the first $`t\le D`$ coefficients after the leading one agree with those of a same-degree monic polynomial with every root in the closed unit disk, by Newton's identities. One possible comparison is $`X^D`$.

For the minimal polynomial of a nontorsion algebraic unit, a long interval satisfying the hypothesis also forces many distinct arguments among the exterior roots. If $`q`$ is the number of those arguments and $`q\le D/4`$, then
```math
                t\ll 6^{q-1}\sqrt{Dq}\,\log(4D) .
```
Thus $`t\ge D^{1/2+\varepsilon}`$ requires $`q\gg_\varepsilon\log D`$ in growing degrees. In particular this length is impossible in large degrees if all roots are real or on the unit circle, even when the number of real expanding pairs grows.

## How many roots must lie near the largest modulus?

For $`0\le a<H`$ let $`s(a)=\#\{i:\log|z_i|>a\}`$, with zero roots excluded. We claim
```math
        \frac{t(H-a)}4\le \log D+s(a)\log(16e).
```
Write $`s=s(a)`$. If $`t<4s`$ this follows from $`H\le L\le1`$. Otherwise take $`b=\lfloor t/(2s)\rfloor\ge t/(4s)`$. Normalize the selected roots to $`w_i=(z_i/e^H)^b`$, with maximum modulus one. Turán's second main theorem for unit coefficients on the index interval $`s<j\le2s`$ gives some $`j`$ for which
```math
               \left|\sum_i w_i^j\right|\ge 2(16e)^{-s}.
```
In the general theorem the factor involving the least modulus of a partial coefficient sum is one here, since all coefficients equal one. Repeated roots are allowed. Put $`k=bj`$, so $`t/4\le k\le t`$. The selected roots contribute a sum of absolute value at least $`2e^{kH}(16e)^{-s}`$. The total sum and the discarded roots give an upper bound of $`D+(D-s)e^{ka}\le2D e^{ka}`$ for that same absolute value. Taking logarithms proves the claim. [Turán's second main theorem, Appendix K.2](https://personal.science.psu.edu/rcv4/571s25/Vol3.pdf#page=342). [Generalisations of Turán's main theorems](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/generalisations-of-turans-main-theorems-on-lower-bounds-for-sums-of-powers/69286B51E04B847490A8ECE2F4B3568B).

Integrate the positive part of the lower bound on $`s(a)`$ over $`0\le a\le H`$. Since $`L=\int_0^H s(a)\,da`$ this gives the theorem. With $`s=s(0)`$ the same claim yields
```math
       tL\le 4s\big(\log D+s\log(16e)\big).
```
In particular, for irreducible nontorsion algebraic units and $`t\ge\delta D`$, one has $`s\gg_\delta\sqrt{DL}`$ in all sufficiently large degrees. Indeed Dobrowolski gives $`DL\gg(\log D)^2`$ eventually, so the displayed inequality excludes $`s\le\log D`$ for large $`D`$, and the quadratic term then controls the bound. Consequently $`s\gg_\delta\sqrt D\,(\log\log D/\log D)^{3/2}`$. Every fixed $`\varepsilon>0`$ excludes all sufficiently large degrees from this class if $`s\le D^{1/2-\varepsilon}`$. At bounded degree, Northcott finiteness gives a uniform gap for the remaining small measures. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401).

## Distinct exterior directions

Write the arguments of the exterior roots, in turns, as $`\theta_1,\ldots,\theta_q`$. Suppose $`t\ge2\cdot6^{q-1}`$ and put $`b=\lfloor t/6^{q-1}\rfloor`$. Dirichlet's simultaneous approximation, applied to the $`q-1`$ numbers $`b(\theta_j-\theta_1)`$ modulo one, gives an integer $`1\le j\le6^{q-1}`$ bringing each within $`1/6`$ of an integer. This follows by partitioning the unit cube into sixths on each axis. When $`q=1`$ use $`j=1`$. At the power $`k=bj`$ all the exterior phases after rotation by $`-k\theta_1`$ have real part at least one half. Their sum therefore has modulus at least $`e^{kH}/2`$. Since the other roots have modulus at most one, the original power-sum bound gives $`e^{kH}/2\le2D`$. Thus
```math
                   tH\le2\cdot6^{q-1}\log(4D).
```
For shorter intervals this holds directly from $`H\le1`$.

For the arithmetic application first suppose squaring preserves the degree of the root. Dimitrov's integral-series criterion gives a radial tree of capacity at least one with endpoints the squares and fourth powers of the conjugates. In the disk-and-slit upper bound, fill the disk of radius $`e^{-1/D}`$. At most $`2D`$ segments have endpoints at modulus at most one, each contributing at most $`1/(4D^2)`$ to the increment in log capacity. All remaining segments lie on at most $`2q`$ rays, each of maximum excess log radius $`1/D+4H`$. Keeping just the longest on a shared ray gives
```math
        0\le-\frac1D+\frac1{2D}+\frac q2(1/D+4H)^2 .
```
If $`q\le D/4`$ this implies $`H\ge1/(8\sqrt{Dq})`$. [Dimitrov's capacity criterion](https://arxiv.org/abs/1912.12545). [Disk-and-slit inequality and the degree-preserving reduction](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md#applying-the-integral-series-criterion).

In general write the irreducible minimal polynomial as $`F(X)=g(X^p)`$ for the largest possible power of two $`p`$. The roots lie in full fibers of $`p`$th roots of the roots of $`g`$. The maximality ensures that squaring preserves the degree for $`g`$. The exterior directions form complete rotation orbits of size $`p`$ over the directions of $`g`$. Its degree, number of exterior directions, and logarithmic house are consequently $`D/p,q/p,pH`$. The degree-preserving bound for $`g`$ gives exactly the same lower bound on $`H`$.

Combining the house lower bound for units with the simultaneous approximation proves the assertion on $`t`$. If $`t\ge D^{1/2+\varepsilon}`$ and $`q\le D/4`$, taking logarithms gives $`q\log6+\tfrac12\log q\ge\varepsilon\log D-O(\log\log D)`$. The complementary case $`q>D/4`$ already has more directions. The number of directions restriction and the number of exterior roots restriction are independent of their Galois group. Neither gives a bounded-trace interval of the required length for every potential small-measure input. [Complementary estimates from the signs and sizes of powered leading coefficients](measuring-all-real-expanding-pairs-from-leading-coefficient-signs.md).
