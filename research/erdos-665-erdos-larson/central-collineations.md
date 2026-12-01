# Parity of fixed points at almost all plane orders

For all positive integers $n$ outside a set of natural density zero, every prime-order collineation of every projective plane of order $n$ either acts without fixed points or has an odd number of fixed points. In particular, almost no odd order admits a plane with a nonidentity elation, and almost no even order admits one with a nonidentity homology. These conclusions apply even to a single symmetry, with no transitivity requirement. They limit the symmetry available to constructions for #665. Existence of a plane or of the required bounded-intersection point set at the remaining orders is a separate question.

## A simultaneous prime divisor sieve

Fix $`s\in\{-1,0,1\}`$. For almost all integers $n$, **every** odd prime $\ell\mid n-s$ has a witness prime $p$ dividing $n$ exactly once for which $p$ is a quadratic nonresidue modulo $\ell$. In particular $p\ne\ell$. We prove the assertion with all three shifts simultaneously by proving each one separately.

Discard $n\le X$ divisible by $p^2$ for any $p>W$. Their upper density is at most $\sum_{p>W}p^{-2}$. We will let $W$ tend to infinity at the end. For any fixed odd $\ell$ the exceptional $n$ have density zero. Take any fixed nonzero **nonsquare** residue modulo $\ell$. Its primes $p>W$ have divergent reciprocal sum. Avoiding exact divisibility by all these primes has density zero by the Chinese remainder theorem applied to finite products of their squares.

It remains to control $\ell>T$ uniformly before letting $T$ grow. In a dyadic interval $R<\ell\le2R$ write $n=m\ell+s$, where $1\le m\le M=\lfloor(X+1)/R\rfloor$, and put $Y=\exp(\sqrt{\log R})$. Take $R$ up to $X\exp(-5\sqrt{\log X})$ so $M\gg Y^4$. The omitted prime factors above this cutoff contribute $o(X)$ integers. They have $m\ll\exp(5\sqrt{\log X})$, and the elementary prime upper bound gives at most $O(X/(m\log X))$ possibilities per $m$. This estimate also covers a dyadic interval crossing the cutoff, with an absolute constant adjustment.

We use the standard upper bound for a length $N$ interval avoiding $\nu(p)\le2$ residue classes at each prime $p\le N$. Its sifted size is at most a constant times $N\prod_{p\le N}(1-\nu(p)/p)$. One can translate the interval without changing the bound. [Tao and Teräväinen, Lemma 3.2](https://doi.org/10.1112/jlms.12663)

**The case $s=0$.** For each fixed $m$, take the divisors $p\mid m$ with $W<p\le Y$, $p$ odd. Write $k$ for their number and $D$ for four times their product. The average of $\log D$ over $m\le M$ is $O(\log Y)$ since $\sum_{p\le Y}\log(p)/p=O(\log Y)$. Thus the fraction with $D>\sqrt R$ is $O(1/\sqrt{\log R})$. For these $m$ simply count all primes in the interval by $O(R/\log R)$.

For the others, failure requires every selected $p$ to be a square modulo $\ell$. Quadratic reciprocity with $\ell\bmod4$ fixed shows exactly a fraction $2^{-k}$ of reduced residues modulo $D$ meet these conditions. Brun–Titchmarsh bounds the number of primes in the interval in this union by $O(2^{-k}R/\log R)$ since $D\le\sqrt R$. [Montgomery and Vaughan](https://doi.org/10.1112/S0025579300004708)

To average $2^{-k}$, select each odd prime $W<p\le Y$ independently with probability one half. For fixed $m$, the probability it avoids divisibility by all the selected primes is $2^{-k}$. The interval sieve bound with one forbidden residue at every selected prime, averaged over the selection, shows that the mean is at most
```math
C\prod_{W\lt p\le Y,\ p>2}(1-1/(2p))\ll_W(\log Y)^{-1/2}.
```
Here and below the elementary Mertens estimates also apply in the fixed reduced progressions modulo four. Since $\ell>Y$, each selected divisor of $m$ divides $n$ exactly once after the global square-divisor exclusion.

**The cases $s=\pm1$.** For a fixed $m$ take those primes $W<p\le Y$ with $p\equiv1\bmod4$ for which $m$ is a nonzero nonsquare modulo $p$. Let $H(m)$ be the sum of their reciprocals. If one of these primes divides $n=m\ell+s$, then $\ell\equiv-s/m\bmod p$ is a nonsquare. Reciprocity gives the required nonsquare $p\bmod\ell$. Thus in counting exceptions $\ell$ must avoid both zero and $-s/m$ modulo each such $p$, as well as zero modulo all other primes up to $R$. The interval sieve gives at most $O(R\exp(-H(m))/\log R)$ choices. Each extra forbidden class changes the Mertens product by a factor $(p-2)/(p-1)\le\exp(-1/p)$.

Over $m\le M$, the mean of $H(m)$ is $\frac14\log\log Y+O_W(1)$ and its variance is $O(1+Y^2/M)$. For a uniform residue modulo $p$, the indicator has mean $(p-1)/(2p)$, and indicators at distinct primes are independent over complete periods. The mean for an interval differs by $O(p/M)$ at one prime, and the mixed moment differs by $O(pr/M)$ at two primes $p,r$. After weighting by $1/(pr)$ the total error is $O(Y^2/M)$. The independent variance is bounded by $\sum_p p^{-2}$. Chebyshev now gives
```math
\frac1M\sum_{m\le M}\exp(-H(m))
 \ll_W(\log\log R)^{-2}+(\log R)^{-1/20}
```
for all sufficiently large $R$. Indeed, outside the exceptional set from Chebyshev, $H(m)$ is at least half its mean and $\log\log Y=\frac12\log\log R$.

Combining the estimates bounds the exceptional fraction in each dyadic block, for either calculation, by $`O_W(1/(\log R\,(\log\log R)^2))`$. This bound is normalized by $X$, using $MR\le X+1$. Its sum over dyadic $R>T/2$ is $O_W(1/\log\log T)$. First let $X$ tend to infinity, then $T$ tend to infinity at fixed $W$, then $W$ tend to infinity. This proves the simultaneous sieve.

## Applying the sieve to fixed configurations

An involution fixes an odd number of points because the whole plane has $n^2+n+1$ points. Let a collineation have odd prime order $\ell$ and a positive even number $f$ of fixed points. It fixes the same number of lines, since the invertible point-line incidence matrix intertwines the two permutation actions. A quadrangle of fixed points would make the fixed points and lines a subplane by closure under joins and intersections, giving an odd number of fixed points. Thus no four fixed points form a quadrangle.

If the fixed points are collinear, their line is fixed. There is a second fixed line since $f\ge2$. It meets the first line at its unique fixed point, and its $n$ other points form $\ell$-cycles. Hence $\ell\mid n$. In the noncollinear case take a fixed triangle. All other fixed points lie on its sides, and extras on two different sides would give a quadrangle by taking two points from each side away from their common vertex. Thus all but one fixed point lie on one line. A line joining the one point off that line to a fixed point on it has exactly two fixed points, giving $\ell\mid n-1$.

The sieve supplies a prime $p$ dividing $n$ exactly once with even multiplicative order modulo $\ell$, since any nonsquare in a finite field of odd prime order has even order. Lander's theorem for symmetric designs then forces the number of fixed points to be odd, a contradiction. An elation fixes exactly the $n+1$ points of its axis and a homology fixes those and its center off the axis. Any nontrivial central collineation generates a subgroup of prime order of the same central type. This proves the claimed density exclusions. [Lander's fixed-point theorem](https://doi.org/10.1112/jlms/s2-24.2.193)

For example the witnesses at order 15 are 5 against 3 and 3 against 5, ruling out every nonidentity elation. At order 40 the prime 2 occurs to odd exponent three and is a nonsquare modulo both 3 and 13, ruling out every nonidentity homology there by Lander's odd-valuation version directly. These are exclusions of symmetries in a hypothetical plane. The case of a prime-order element acting freely, where its order divides $n^2+n+1$, is not covered by the simultaneous divisor sieve.

## A cyclic symmetry on the surviving grid

Consider the [erased-grid formulation](grid-erasures.md), with one coordinate labelled by $\mathbb Z/n\mathbb Z$, and let $g(x,y)=(x+1,y)$. Suppose the partial transversals and their translates induce the same collection of traces of size at least two outside $F\cup gF$. The two completed planes coincide there, and the common erasures meet each axis line at most $2K$ times. The uniqueness theorem allowing entire unreported lines therefore makes $g$ a collineation of the completed plane. No invariance of $F$ itself is required.

The map fixes all $n$ horizontal lines and the line at infinity and has no affine fixed points. Equality of the fixed point and line counts makes it fix every point at infinity. Each nonidentity power still fixes the horizontal lines individually and has no affine fixed points, hence is an elation with the same center at infinity.

For even $n>2$ this is impossible for a full cyclic shift. In every nonhorizontal direction take one representative $x=f_i(y)$. All lines of that direction are its $n$ translates, as a nonzero translation fixing the line would fix its intersection with each horizontal. For different directions $i,j$ the differences $f_i(y)-f_j(y)$ enumerate $\mathbb Z/n\mathbb Z$ exactly once because each translate of the first meets the second once. Choose three directions. The sums for the differences between the first and third and between the second and third both equal $S=\sum_{a=0}^{n-1}a\bmod n$. Their difference is zero, but also equals $S$ by the first and second directions. For even $n$, $S=n/2\bmod n$. This elementary obstruction is the cyclic difference-matrix condition. [Jungnickel on difference matrices and elation groups](https://d-nb.info/128447156X/34)

In fact the possible orders have **upper Banach density zero**, so the periodic obstruction works uniformly in translated intervals. At odd $n$, every odd prime $\ell\mid n$ gives an elation of order $\ell$, with the positive even fixed count $n+1$. Given $\varepsilon>0$, choose a finite set $L$ of odd primes such that the fraction of integers divisible by none is below $\varepsilon/2$, using the divergent sum of prime reciprocals. For each of these finitely many $\ell$ choose enough nonresidue primes $p$ so that the periodic fraction of $n$ with no exact divisor $p$ in its list is below $`\varepsilon/(2\,|L|)`$. This follows from the divergent reciprocal sum in a fixed nonsquare progression and the Chinese remainder theorem modulo the $p^2$. The union of the periodic exceptions has density at most $\varepsilon$. Outside it Lander excludes the elation at every odd order and the sum argument already excludes even orders. Thus partial constructions with even this one cyclic coordinate cannot supply the bounded gaps required by #665.
