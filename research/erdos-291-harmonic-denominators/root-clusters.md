# Short gaps between harmonic roots and stability of the cancellation primes

Write $`B_p`$ for the set of bad digits and $`q_n=L_n/d_n`$ for the denominator shortfall. The following estimates use the harmonic recurrence to control triples of bad digits. They give a power saving in the number of times the set of cancellation primes can change.

**Average root bound.** For all sufficiently large $`P`$,
```math
\sum_{P\lt p\le 2P}|B_p|\ll P^{8/5}/\log P.
```
The classical short-gap method bounds the number of possible locations of a pair of roots of one prime. Here two consecutive short differences produce a nonzero integer resultant independent of the location of the first root and of the prime. [Sanna](https://doi.org/10.1016/j.jnt.2016.02.020) · [Wu and Chen](https://doi.org/10.1016/j.jnt.2016.11.027) · [Yang, Lemma 2.4](https://arxiv.org/abs/2610.26622)

**Triple count.** For positive $`h,k`$ define integer polynomials
```math
F(X)=\frac{d}{dX}\prod_{i=1}^{h}(X+i),\qquad
J(X)=\frac{d}{dX}\prod_{i=h+1}^{h+k}(X+i).
```
If $`d,d+h,d+h+k`$ belong to $`B_p`$, both polynomials vanish at $`d`$ modulo $`p`$. Subtract the two pairs of consecutive harmonic sums and multiply by the corresponding products of unit denominators.

When $`h,k\ge2`$ all complex roots of $`F`$ lie between $`-h`$ and $`-1`$, and all roots of $`J`$ between $`-h-k`$ and $`-h-1`$. This follows by interlacing with the simple real roots of the respective products. The resultant $`R_{h,k}`$ is therefore a nonzero integer. The root product formula gives
```math
1\le |R_{h,k}|\le h^{k-1} k^{h-1}(h+k)^{(h-1)(k-1)} .
```
A gap of length one gives the constant polynomial one, hence no triple. For $`p>\max(h,k)`$, each distinct common root modulo $`p`$ costs one factor of $`p`$ in the resultant. Indeed the polynomials keep their degrees modulo $`p`$. Evaluation at the distinct common roots gives independent linear conditions on the image of the Sylvester map $`(A,B)\mapsto AF+BJ`$ into polynomials of degree less than the sum of the two degrees. The rank loss of its square integer matrix modulo $`p`$ is at most the valuation of its nonzero determinant, by Smith normal form. The assertion follows since $`d`$ lies in $`[1,p-1]`$ and thus has a unique residue.

**Removing the small-prime part of the resultant.** Put $`m=h-1`$, $`n=k-1`$ and $`s=m+n`$. In the Sylvester matrix use the columns
```math
\binom Xi\frac{L_h}{h!}F(X)\ (0\le i\lt n),\qquad
\binom Xj\frac{L_k}{k!}J(X)\ (0\le j\lt m),
```
and evaluate at $`X=0,1,\ldots,s-1`$. Write $`T_{h,k}`$ for this determinant. At every prime $`p>2H`$ these changes of basis and evaluations preserve the valuation of $`R_{h,k}`$. The triangular binomial basis changes have diagonal entries $`1/i!`$, the two scalings are units, and the Vandermonde determinant is a product of differences at most $`s-1`$.

All matrix entries are integers of absolute value $`\exp(O(H))`$. In fact, differentiating the coefficient formula for $`(1+z)^Y`$ with respect to $`Y`$ gives
```math
\frac{d}{dY}\binom Yh
=\sum_{j=1}^h\frac{(-1)^{j-1}}{j}\binom{Y}{h-j}.
```
The factor $`L_h`$ clears all denominators. Apply this with $`Y=X+h`$ for the first group and $`Y=X+h+k`$ and order $`k`$ for the second. At the evaluation points $`0\le Y\le4H`$, the binomials are at most $`2^{4H}`$. The prefactor binomials obey the same estimate and $`L_h,L_k\le\exp(O(H))`$. The new determinant is a nonzero integer and Hadamard's inequality gives $`\log|T_{h,k}|=O(H^2)`$. Consequently for any $`P\ge2H`$ the number of triples over primes $`p>P`$, with both gaps at most $`H`$, is
```math
\ll \frac{1}{\log P}\sum_{2\le h,k\le H}\log|T_{h,k}|
\ll \frac{H^4}{\log P}.
```

For each prime $`p`$ list the bad digits in $`[1,D_p]`$ in order, where $`D_p\le p-1`$. At most $`D_p/H`$ consecutive gaps are longer than $`H`$. Apart from the first two roots, every listed root either completes a triple with both gaps short or belongs to one of at most two positions per long gap. Thus the total root count on any finite set $`S`$ of primes exceeding $`P\ge2H`$ is
```math
\sum_{p\in S}|B_p\cap[1,D_p]|
\ll |S|+H^{-1}\sum_{p\in S}D_p+\frac{H^4}{\log P}.
```
For $`P\lt p\le2P`$ take $`D_p=p-1`$ and $`H=\lfloor P^{2/5}\rfloor`$. The prime-counting upper bound gives the asserted average estimate.

**Stability theorem.** Through $`X`$, the set of distinct prime factors of $`q_n`$ changes at most $`O(X^{4/5}/(\log X)^{1/5})`$ times. Consequently, for every $`f(n)\to\infty`$, on a set of natural density one the prime factors remain the same throughout
```math
[n,n+\lfloor (n\log n)^{1/5}/f(n)\rfloor] .
```
Here the set may be empty. The exponent concerns constancy of the sets of primes and makes no assertion about their multiplicities.

By Shiu's leading-digit criterion, every change at $`n`$ occurs at an endpoint $`dp^e`$ or $`(d+1)p^e`$ with $`d\in B_p`$ and $`e\ge1`$. Count all such endpoints by their pairs and exponents. Put $`H=\lfloor(X\log X)^{1/5}\rfloor`$. Primes $`p\le 2H`$ contribute $`O(H^2\log X)`$, using $`|B_p|\le p`$ and $`e\le\log_2 X`$. For $`2H\lt p\le X^{2/3}`$ there are at most five exponents. Take $`D_p=\min(p-1,\lfloor X/p\rfloor)`$. Then
```math
\sum_{2H\lt p\le X^{2/3}}D_p
\le \sum_{p\le\sqrt X}p+X\sum_{\sqrt X\lt p\le X^{2/3}}1/p
\ll X,
```
by the prime harmonic sum estimate. Apply the triple bound with $`P=2H`$. The three terms are $`O(X^{2/3})`$, $`O(X/H)`$ and $`O(H^4/\log X)`$, respectively.

For $`p>X^{2/3}`$ only $`e=1`$ is possible, and $`d\le X^{1/3}`$. Each such $`p`$ divides $`u_d`$. Since $`u_d\le L_d H_d`$ and $`\log L_d=O(d)`$, the number of such prime factors for each $`d`$ is $`O(d/\log X)`$. The contribution is $`O(X^{2/3}/\log X)`$. Together these bounds prove the claim about changes.

For fixed $`M>0`$, sufficiently large $`n\le X`$ have $`(n\log n)^{1/5}/f(n)\le (X\log X)^{1/5}/M`$. A change through $`2X`$ can spoil at most $`1+(X\log X)^{1/5}/M`$ such starting indices. Divide the count by $`X`$, take the limit superior and then send $`M`$ to infinity. This proves density-one stability.

In particular, if the true weights in the [positivity criterion](positive-density.md) are summable, a positive logarithmic density of starting indices give entire stretches of full denominators of the displayed length. The triple method gives no bound on where a prime has its first nonterminal root. The [covering obstruction](covering-obstruction.md) explains why this matters for the original infinitude question.
