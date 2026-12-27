# Quadratic row offsets give at most the two-thirds exponent

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1349>

Assume the [array hypotheses](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-357-distinct-consecutive-sums/power-limit.md), including the test on the full set of columns and the requirement $`A_k=T k+U_k`$ with $`|U_k|\le Cpd`$. Suppose in addition that
```math
 U_k\equiv ak^2+ck\pmod q
```
for integers $a,c$ and a positive integer $q$.

**Proposition.** If $`q>16C+4`$, then $`d^3\ll_C p(B_0+d)^2`$. In particular the number of retained gaps is $`O_C(N^{2/3})`$.

The [power construction](https://github.com/1337isnot1337/solved-conjectures/blob/20ab500e194b024f143b151a6646359c07c74400/research/erdos-357-distinct-consecutive-sums/power-bound.md) attains this exponent. In the present notation it takes $`S=16`$, $`B_0=16d`$, $`C=1`$, $`T=6pd`$, $`q=d`$ and $`U_k=p(k^2\bmod d)`$. The conclusion concerns this method only.

## Small moduli

Write $`B=B_0+d`$. First, if $`q\le d/2`$, take the row separation equal to $q$. The $`p(d-q)`$ expressions
```math
 A_{k+q}-A_k+qj=Tq+U_{k+q}-U_k+qj
```
are distinct by the within-column test. They all lie in the same residue class modulo $q$ and in an interval of length at most $`(4C+1)pd`$. Since $`p(d-q)-1\ge pd/4`$, this implies $`q\le 16C+4`$, a contradiction.

Thus $`q>d/2`$. If $`q\le pd/4`$, the modular restriction at the end of the array note gives $`q\ll_C p`$. So $`d\ll_C p`$ and the claim follows from $`d\le B`$.

## A count for the other moduli

Suppose $`q>pd/4`$. We can assume $`d\ge 200p`$, since otherwise the claimed bound already holds. Restrict $k$ to the interval
```math
 I=\{\lceil d/4\rceil,\ldots,d-2\},
```
where $`B/4\le B_k\le B`$. Fix any residue class modulo $q$. For only $`O(pB/d)`$ indices $`k\in I`$ can there be an integer $L$ in this class and an integer $n$ such that
```math
 1\le |n|\le 12p,\qquad |nB_k-L|\le 12p. \tag{1}
```
Indeed the possible $L$ lie in $`[-13pB,13pB]`$, giving $`O(1+pB/q)=O(B/d)`$ choices. For a fixed $L$, the inequalities imply
```math
 |n|B/8\le |L|\le 2|n| B.
```
The sum of $`1/|n|`$ over these possible integers is bounded by an absolute constant, as their absolute values lie in an interval of ratio 16. Each $n$ allows at most $`1+24p/|n|`$ indices since $`B_k=B_0+k`$. This gives $`O(p)`$ indices per $L$.

## Two uses of the count

Let $`D_k=A_{k+1}-A_k=m_k B_k+E_k`$ be as in the join calculation, so $`-p\lt m_k\le p`$ and $`|E_k|\le 2p+5\le5p`$. For consecutive indices in $I$,
```math
 D_{k+1}-D_k
 =(m_{k+1}-m_k)B_k+m_{k+1}+E_{k+1}-E_k
 \equiv 2a\pmod q .
```
Use (1) with $`L=D_{k+1}-D_k`$ and $`n=m_{k+1}-m_k`$ whenever $`n\ne0`$. Only $`O(pB/d)`$ indices have a change of $m$. If this accounts for all consecutive pairs, $`d^2\ll p B`$, sufficient for the claim. Otherwise some pair with equal $m$ supplies a representative $`a_0`$ of $`2a\bmod q`$ with $`|a_0|\le11p`$.

Now $`L_k=D_k-a_0 B_k`$ belongs to one residue class modulo $q$ throughout $I$. Use (1) again with $`L=L_k`$ and $`n=m_k-a_0`$. All but $`O(pB/d)`$ indices have $`m_k=a_0`$. If $`a_0`$ is outside the permitted range there are no such indices. If $`|a_0|\lt p`$, at most $`O(p)`$ of them are possible by the distinct residuals in the array note. In either case $`d^2\ll pB`$.

It remains that $`a_0=p`$. Take the first and last $`\lfloor d/8\rfloor`$ indices in $I$. On each interval the mean of $`D_k`$ is $`T+O_C(p)`$ by telescoping. Since at most $`O(pB/d)`$ indices in total have $`m_k\ne p`$, even if they are concentrated in one interval the mean of $`D_k-pB_k`$ is
```math
 O\left(p+\frac{p^2 B^2}{d^2}\right).
```
The means of $`pB_k`$ differ by at least $`pd/3`$, which gives $`d^3\ll_C pB^2`$ as claimed. Finally $`(dp)^3\ll_C p^4 B^2\le N^2`$, using the internal gap in the last row.
