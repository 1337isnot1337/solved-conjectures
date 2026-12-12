# A stronger scale bound from many prime squares

**Partial result for [Erdős 288](https://www.erdosproblems.com/288), 12 December 2026.** Let $`[a,b],[c,d]`$ be integer intervals with $`1\le a\le b\lt c\le d`$ whose reciprocal sums add to an integer. Write $`L=d-c+1`$, $`B=\log b`$. For sufficiently large $b$,

```math
\log c\gg\frac{B^2}{\log B},\qquad
L\ll\frac{b\log B}{B^2}.
```

There is **no restriction on the integer total** here. These estimates strengthen the [earlier scale bound](scale-separation.md), which used Sander’s large-prime-factor theorem and gave a lower bound of order $`B^{3/2}/\sqrt{\log B}`$ for $`\log d`$. The [growing-total theorem](growing-totals/README.md) uses less scale separation but proves finiteness in its range. This note still permits arbitrarily large $b$.

The new input is a bound for how many integers $n$ around $b$ can have $`c/n^2`$ very near an integer. We use a short arithmetic progression to tune the size of one term in a power series. Weights on the occupied positions cancel all the lower powers. The proof needs only a positive density of order $`1/\log b`$ for the supply of good positions and no particular pattern of gaps between them.

## Integer weights on arbitrary positions

Suppose $`K\ge1`$ and $`W\ge 4K`$ are integers and $`j_1,\ldots,j_{2K}`$ are distinct integers in $`[0,W)`$. There are integers $v_i$ satisfying

```math
\sum_i |v_i|\le 2K W^{2K},\qquad
\sum_i v_i j_i^r=0\quad(0\le r\lt K),\qquad
1\le\left|\sum_i v_i j_i^K\right|\le 2K W^{3K}.
```

Use $`0^0=1`$. Put $`T=W^K`$. For $`0\le u_i\le T`$ integral there are at most

```math
\prod_{r=0}^{K-1}(1+2KT W^r)
\le (3KT)^K W^{K(K-1)/2}\lt (T+1)^{2K}
```

possible lists of the first $K$ moments. For the strict inequality use $`3K\le W`$. Subtract two distinct vectors giving the same list to obtain weights $w_i$. Their first nonzero moment has order $`K\le s\le 2K-1`$ by the Vandermonde determinant. Take $`v_i=w_i j_i^{s-K}`$. This last shift ensures a nonzero moment at exactly the desired order, even if the initial collision canceled more moments than expected.

## Near multiples of large squares

For an integer $N$ let $`A=\log N`$. For real $`x\ge N^2/5`$, put

```math
u=\frac{\log x}{A},\qquad K=\max(6,\lceil u\rceil).
```

Suppose $`K\le A/(500\log A)`$. Then uniformly as $`N\to\infty`$,

```math
\#\{N/2\lt n\le N:\ \lVert x/n^2\rVert\le 10/N\}
\ll K N\exp(-A/(100K))\ll N/A^4,
```

where $n$ is integral and the double bars denote distance to the nearest integer. The constant 10 can be replaced by any fixed positive constant.

Choose the width and step

```math
W=\left\lfloor e^{A/(100K)}\right\rfloor,\qquad
H_0=(N^{K+3/2}/x)^{1/K},\qquad H=\lceil H_0\rceil .
```

We have $`W\ge A^5/2`$, $`W\ge4K`$ and $`H_0\ge e^{3A/(2K)}`$. Thus $`(H/H_0)^K=1+o(1)`$. Also

```math
H/N\ll N^{-1/12}.
```

For $K=6$ use $`x\ge N^2/5`$. For $`K\gt6`$ use $`u\gt K-1`$, giving $`H_0\le N^{5/(2K)}`$.

Partition the integers in $`(N/2,N]`$ first by residue modulo $H$ and then in each class into consecutive groups of $W$ terms, with a possible shorter final group. Their number is at most $`N/W+H`$. Since $`HW=o(N)`$, it suffices to rule out $2K$ good positions in any group.

Suppose we have such positions $`n_i=p+Hj_i`$, where $p$ is the first integer of the group. Use the integer weights above and form

```math
S=\sum_i v_i\frac{x}{n_i^2}.
```

By the assumed approximation,

```math
\lVert S\rVert\le \frac{20K W^{2K}}{N}
\le N^{-0.98+o(1)}.
```

Expand $`(1+Hj_i/p)^{-2}`$ through degree $K$. The first $K$ powers cancel, so

```math
S=(-1)^K Q\sum_i v_i j_i^K+E,\qquad
Q=(K+1)\frac{xH^K}{p^{K+2}}.
```

The step was chosen so that

```math
Q=(K+1)N^{-1/2}(N/p)^{K+2}(H/H_0)^K
=N^{-1/2+o(1)}.
```

This is uniform since $`K=o(A)`$ and $`1\le N/p\lt2`$. For $`0\le z\le1/2`$ the absolute tail of the series for $`(1+z)^{-2}`$ after degree $K$ is at most $`4(K+2)z^{K+1}`$. Here $`HW/p=o(1)`$, giving

```math
\frac{|E|}{Q}\ll \frac{H}{N}W^{K+1}\sum_i|v_i|
\ll K N^{-1/12}W^{3K+1}
\le N^{-1/12+3/100+1/600+o(1)}=o(1).
```

The surviving moment is a nonzero integer. It follows that $`|S|\ge Q/2`$, whereas $`|S|\le Q(2K W^{3K}+1)\le N^{-0.47+o(1)}`$. Consequently $`\lVert S\rVert=|S|`$, contradicting the approximation bound. This proves the count.

## Application to two intervals

We give the arithmetic reduction, following [Ritvik Nayak, Theorems 4.1, 4.2 and 5.1](https://drive.google.com/file/d/1xPjdOaIAuM9qoAhc9JXTzGLpzybF8arc/view). First $`L\lt b`$. If $`c\le L`$, a prime in the upper half through $d$ lies in the later interval and occurs only once. If $`c\gt L\ge b`$, [Sylvester’s theorem](https://pub.math.leidenuniv.nl/~tijdemanr/shoretij.pdf#page=3) gives a prime greater than $L$ dividing the product of the later interval. Again this prime divides just one denominator. Both possibilities contradict integrality. Now every upper denominator divides $`\Lambda_b=\mathop{\mathrm{lcm}}(1,\ldots,b)`$. Otherwise a prime power above $b$ would divide only one denominator, which gives the same contradiction after clearing the largest power of that prime.

In particular $`[c,d]`$ contains no prime. The prime number theorem gives $`d/c\to1`$ along large solutions, so $`L/c\to0`$. Also

```math
L\log c\le\log\Lambda_b+\log((L-1)!)\le(1+o(1))b+L\log L.
```

Indeed the product of an interval of length $L$ divides its least common multiple times $`(L-1)!`$. For each prime remove one term of maximal valuation at that prime. The remaining multiplicity at that level is at most $`\lfloor(L-1)/p^i\rfloor`$ for the power $`p^i`$. As $`c/L\to\infty`$, the displayed inequality gives $`L=o(b)`$. The first sum is at least $`1-o(1)`$, forcing $`a\le(e^{-1}+o(1))b`$ by integral comparison.

For each prime $`b/2\lt p\le b`$, the first interval contains $p$ as its only multiple of $p$. There must be a unique upper multiple $`c+j`$ with $`0\le j\lt L`$. Its valuation is one. Multiply the integer sum by $p$ and reduce modulo $p$ to get

```math
1+\big((c+j)/p\big)^{-1}\equiv0\pmod p,
\qquad p^2\mid c+j+p.
```

In particular $`c\ge p^2-p-j\ge b^2/5`$ for large $b$ and $`\lVert c/p^2\rVert\le(p+j)/p^2\lt 10/b`$. There are $`(1/2+o(1))b/B`$ such primes. Apply the count with $`N=b`$, $`x=c`$. Its hypothesis on $K$ must fail, giving $`\log c\gg B^2/\log B`$. Substitution into $`L\log(c/L)\le(1+o(1))b`$ proves the asserted length bound.

## Sources and audit

The [original question, printed p. 34](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=30) asks for finiteness. See [the earlier source comparison](SOURCES.md), [growing-total audit](growing-totals/audit.md) and [issue record](https://github.com/1337isnot1337/solved-conjectures/issues/1132#issuecomment-7656929389). The prime-power congruences and the product bound predate this argument. The step selection and moment shift are the additional ingredients here. The bounded supplementary search covered reciprocal fractional parts, simultaneous near multiples of squares, integer points near curves, smooth runs, square-divisor estimates and the tracked interval sources. No priority claim for general short-interval estimates is intended.

All estimates are uniform for the stated range of $K$, including $K=6$. The smallest relevant scale for the leading term is $`N^{-1/2+o(1)}`$, which exceeds the error in the distance to the nearest integer. The upper bound on the magnitude of that moment is used separately to put the sum below half. Neither use assumes typical spacing of the primes. The proof is written, with no independent review or Lean verification.
