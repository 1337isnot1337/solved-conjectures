# The distribution of individual obstructing primes

**Scope.** First-moment theorem for every fixed length in [Erdős problem 727](README.md). The number of witnesses requires joint information about the obstructing primes.

Write $`A_k(n)=\prod_{j=1}^k(n+j)`$ and $`B(n)=\binom{2n}{n}`$. Call a prime $`p`$ obstructing at $`n`$ if $`v_p(B(n))\lt 2v_p(A_k(n))`$. For $`0<a<b\leq1`$, let $`F_{a,b}(n;X)`$ count the obstructing primes in $`(X^a,X^b]`$.

## Theorem

For each fixed $`k\geq1`$ and $`0<a<b\leq1`$,

```math
\lim_{X\to\infty}\frac{1}{X}\sum_{X\leq n<2X}F_{a,b}(n;X)
=k\int_a^b 2^{1-\lfloor1/u\rfloor}\frac{du}{u}.
```

The same formula holds for $`a=0`$ with all primes up to $`X^b`$. For $`a=0,b=1`$, one can count all primes. In particular, the upper limiting proportion of integers blocked by any prime at most $`X^b`$ is at most the integral times $`k`$. This bound is $`O(k2^{-1/b})`$ as $`b\to0`$.

## A band between reciprocal integers

Legendre's formula gives the number of carries in doubling $`n`$ as

```math
c_p(n)=v_p(B(n))=\sum_{h\geq1}\mathbf{1}_{\{n/p^h\}\geq 1/2}.
```

First suppose $`1/(r+1)\lt a\lt b\lt1/r`$ for an integer $`r\geq1`$. For large $`X`$, every prime $`p`$ in the band satisfies $`p>2k`$, $`p^r\leq X^{br}`$, and $`p^{r+1}>4X`$. Such a prime divides at most one shift. If it divides $`n+j`$ exactly once, there is a units carry because the units digit is $`p-j`$. It is obstructing precisely when there is no carry at any of the next $`r-1`$ digits. Higher positions produce no carry since $`2n<p^{r+1}`$.

Count residues first by treating each occupied units digit as if the exponent of its shift were exactly one. For $`r=1`$, every such residue is counted. For $`r\geq2`$, given the occupied units digit, there are $`(p-1)/2`$ choices for the next digit that avoid a carry from doubling with an incoming carry. With no carry entering the remaining positions, each has $`(p+1)/2`$ choices. Thus the fraction of residues modulo $`p^r`$ counted is $`k f_r(p)/p`$, where

```math
f_1(p)=1,\qquad
f_r(p)=\frac{p-1}{2p}\left(\frac{p+1}{2p}\right)^{r-2}\quad(r\geq2).
```

Correcting for shift valuations of at least two costs at most $`k\sum_{p>X^a}(X/p^2+1)`$, with the sum stopped at $`\sqrt{2X+k}`$. This is $`o(X)`$. A count on $`[X,2X)`$ for one prime differs from $`Xkf_r(p)/p`$ by $`O(kp^{r-1})`$, since the residue classes modulo $`p^r`$ occur within one of equal counts. Summing the errors gives $`O(kX^{br})=o(X)`$. The difference between $`f_r(p)`$ and $`2^{1-r}`$ tends uniformly to zero in the band. Mertens' theorem for primes now gives the limit $`k2^{1-r}\log(b/a)`$.

On an exponent interval with endpoints bounded away from zero, there are finitely many reciprocal breakpoints. For any omitted strip $`(X^c,X^d]`$ with $`0<c<d\leq1`$, at most $`k(X/p+1)\leq2kX/p`$ integers can be blocked by a given prime. The upper limiting contribution of the strip, divided by $`X`$, is at most $`2k\log(d/c)`$. Narrowing the strips to the breakpoints proves the theorem on every interval bounded away from zero.

## Removing the small-prime cutoff

For each fixed prime $`p`$, the proportion of blocked integers tends to zero. To see this, fix a bound $`E`$ on all shift valuations. Its exceptional density is at most $`k/p^{E+1}`$. For every position with digit at least $`\lceil p/2\rceil`$, doubling produces a carry regardless of the incoming carry. For any fixed $`H`$, the first $`H`$ digits converge to independent uniform digits when averaging over $`[X,2X)`$ as $`X\to\infty`$. As $`H\to\infty`$, the probability of fewer than $`2kE`$ such digits tends to zero. Then let $`E\to\infty`$.

For the uniform tail let $`0<b\lt1/2`$ and fix $`Y>2k`$. At primes $`Y<p\leq X^b`$, the normalized total contribution from shift valuations at least two is at most $`k/Y+O_k(X^{-1/2})`$, by summing $`k(X/p^2+1)`$ up to $`\sqrt{2X+k}`$. For the remaining primes and exponents, put $`r=\lfloor\log X/\log p\rfloor`$. Counting obstacles using only the first $`r`$ digits gives an upper bound. Since $`p^r\leq X`$ and $`f_r(p)\leq(2/3)^{r-1}`$, the normalized bound per prime is

```math
\frac{2k}{p}\left(\frac23\right)^{r-1}.
```

Partition the range into bands $`X^{b/2^{i+1}}<p\leq X^{b/2^i}`$ for integers $`i\geq0`$, truncating to $`p>Y`$. The sum of $`1/p`$ over every band is bounded by an absolute constant. This follows from Mertens' theorem in its bounded-error form for bands with left endpoint at least 2, and the band that crosses 2 has a bounded right endpoint. In band $`i`$, $`r\geq\lfloor2^i/b\rfloor`$. The upper limit of the entire tail is at most

```math
\frac{k}{Y}+O\left(k\sum_{i\geq0}(2/3)^{2^i/b-2}\right).
```

Let $`Y\to\infty`$ and then $`b\to0`$. This proves tightness at zero, so the exact band formula gives the exact result down to zero. The sharper $`O(k2^{-1/b})`$ follows directly from the integral by splitting at $`1/m`$ for integers $`m\geq\lfloor1/b\rfloor`$ and bounding each $`\log((m+1)/m)`$ by 1.

Finally, a prime above $`X`$ that divides a shift at $`n\in[X,2X)`$ has cofactor 1 or 2 for large $`X`$. The number of pairs $`(n,p)`$ of this kind is $`O_k(X/\log X)`$ by the prime number theorem, which proves the statement for the full set of primes.

## What still needs proof

For a fixed cutoff $`b`$, the conjecture would follow if the lower density of integers satisfying every prime obligation above $`X^b`$ exceeds $`k\int_0^b 2^{1-\lfloor1/u\rfloor}\,du/u`$. This follows by subtracting the small-prime bound. For fixed $`k`$, it would suffice to find a lower bound for this large-prime success density that stays positive as the cutoff tends to zero. The known two-site smoothness law discards all primes above a threshold, with a Dickman cost. It gives no lower bound of the required size for the joint carry-success event. A product law for carry phases across the occupied prime factors of different shifts would address that gap. The one-site Fourier argument of [Ford and Konyagin](https://doi.org/10.1090/tran/8183) frees a prime variable in one factorization. For multiple shifts, freeing a prime must preserve the difference constraints between the factorizations.
