# A restriction on the array for Erdős 357

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1349>

The [construction](https://github.com/1337isnot1337/solved-conjectures/blob/20ab500e194b024f143b151a6646359c07c74400/research/erdos-357-distinct-consecutive-sums/power-bound.md) gives a list of length at least $`cN^{2/3}`$ with increasing terms bounded by $N$ and distinct consecutive sums. One might try to increase the number of rows in the same proof. With linear slopes and the full within-column test there is a limit to this strategy.

## Hypotheses

Use $`d,p\ge2`$, rows $`0\le k\lt d`$ and columns $`0\le j\lt p`$. Fix positive integers $`B_0,S`$ and integers $`A_k`$. Set
```math
 X_{k,j}=2Sp^2(A_k+B_kj)+2pj^2+j,\qquad B_k=B_0+k .
```
Assume the following.

1. For some real $T$ and a fixed constant $C$ we have $`A_k=T k+U_k`$ with $`|U_k|\le Cpd`$.
2. The differences $`X_{k,j}-X_{\ell,j}`$ for $`k>\ell`$ determine the triple $`(k,\ell,j)`$ throughout the full array.
3. We retain a consecutive segment of at least two marks in every row and read the segments in row order. The resulting marks increase, their successive gaps increase strictly, and their largest gap is $N$.

**Proposition.** The resulting list of gaps has length $`O_C(N^{3/4})`$. This is a restriction on the stated method. The full within-column test on discarded marks and the linear approximation to $`A_k`$ are extra hypotheses.

## Proof

For $`1\le b\lt d`$ and any integer $`|r|\lt p`$, the values
```math
 U_{k+b}-U_k-rk,\qquad 0\le k\lt d-b ,
```
are pairwise distinct. Indeed equality for $`k>\ell`$ would give
```math
 A_{k+b}-A_{\ell+b}-(A_k-A_\ell)=r(k-\ell).
```
Take columns $`j,j'`$ with $`j'-j=r`$. The within-column difference for $`(k+b,\ell+b,j)`$ would equal that for $`(k,\ell,j')`$.

Write $`D_k=A_{k+1}-A_k`$. Suppose a join goes from column $t$ to column $s$ in the next row and put $`m=t-s+1`$. In units of $`2Sp^2`$, that gap is
```math
 D_k-(m-1)B_k+s+\frac{s^2-t^2}{Sp}+\frac{s-t}{2Sp^2}.
```
It lies strictly between $`B_k`$ and $`B_k+4`$, by comparison with the neighboring gaps. Thus
```math
 |D_k-mB_k|\le 2p+5,\qquad -p\lt m\le p.
```
For any fixed $`m\ne p`$ the integer residuals $`D_k-mB_k`$ are distinct by the preceding argument with $`b=1,r=m`$. Consequently all but $`O(p^2)`$ joins have $`m=p`$.

We still have to control these full-width joins, since the columns differ by at most $`p-1`$ in the injectivity argument. Set $`B=B_0+d`$ and suppose $`d\ge8`$. On the first and last $`L=\lfloor d/4\rfloor`$ indices of $`0\le k\le d-2`$, separately, the mean of $`D_k`$ is $`T+O_C(p)`$ by telescoping. On either interval the mean of $`D_k-pB_k`$ is $`O(p+p^3B/d)`$, since each exceptional join contributes $`O(pB)`$ and the rest contribute $`O(p)`$. But the means of $`pB_k`$ differ by exactly $`p(d-1-L)`$. Comparing gives
```math
 d^2\ll_C p^2B .
```
The same estimate is immediate for $`d\lt8`$.

The last row contains an internal gap exceeding $`2Sp^2(B-1)`$, so $`N\ge p^2B`$. The number of gaps is at most $`dp\ll_C\min(pB,p^2\sqrt B)`$. The geometric mean of the two bounds is $`p^{3/2}B^{3/4}\le N^{3/4}`$, as required.

## A restriction on modular lifts

The same injectivity test also restricts the modulus of a quadratic row offset. Suppose $`U_k\equiv ak^2+ck\pmod q`$ with integral coefficients and positive integral $q$. If $`q\le pd/4`$, split the representatives from 0 to $`q-1`$ into blocks of $p$ consecutive integers, the last possibly shorter. Two of the $`\lfloor d/2\rfloor+1`$ values $`2ak\bmod q`$ for $`0\le k\le\lfloor d/2\rfloor`$ share a block. Taking their difference gives $`1\le b\le d/2`$ and $`|r|\lt p`$ with $`2ab\equiv r\pmod q`$. Now all $`d-b`$ distinct values in the injectivity test are congruent modulo $q$ and lie in an interval of length at most $`(4C+1)pd`$. For $`d\ge4`$ this implies $`q\ll_C p`$, which also follows directly when $`d\lt4`$. Thus the modulus satisfies $`q\ll_C p`$ or $`q>pd/4`$.

This is a research note. It leaves the density question in [Erdős 357](https://www.erdosproblems.com/357) open.
