# Convex Sidon marks in blocks

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1349>

Erdős and Harzheim asked how long a strictly increasing list of positive integers at most $`N`$ can be if all its nonempty consecutive sums are distinct. Let $`f(N)`$ be the largest possible length. See [Erdős and Graham, p. 58](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=54) and [Erdős 357](https://www.erdosproblems.com/357).

**Theorem.** There is an absolute constant $`c>0`$ such that $`f(N)\ge cN^{2/3}`$ for all sufficiently large $`N`$.

This improves the [previous lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/c13f8d1b4a205e8b35da4bbb4027cc6324589e27/results/erdos-357-distinct-consecutive-sums/lower.md). Whether $`f(N)=o(N)`$ remains open.

It suffices to find increasing integer marks with distinct positive differences and strictly increasing successive gaps at most $`N`$. The gaps form the list. The construction uses two parabolas modulo primes. One distinguishes pairs of columns, and the other distinguishes pairs of rows. We can then shorten both ends of each row to make the gaps increase even at the joins.

## An array with distinct differences

Let $`d`$ be an odd prime and take a prime $`1000d\lt p\lt 2000d`$. In row $`0\le k\lt d`$ and column $`0\le j\lt p`$ put
```math
 \begin{aligned}
 z_k&=k^2\bmod d,\qquad 0\le z_k\lt d,
 \\ A_k&=16p(6dk+z_k),\qquad B_k=16(16d+k),
 \\ M&=2p^2,\qquad R_j=2p j^2+j,
 \\ X_{k,j}&=M(A_k+B_k j)+R_j .
 \end{aligned}
```
Each row increases with the column, and each column increases with the row. We first prove that all positive differences between marks in the full array are distinct. The rows need not yet be separated from one another.

For $`k>\ell`$, dividing a difference in column $`j`$ by $`16M`$ gives
```math
 p(6dh+z_k-z_\ell)+h j,\qquad h=k-\ell .
```
If another triple $`k',\ell',j'`$ gives the same value, then $`h=h'`$. Indeed the difference of the two $`z`$-increments has magnitude less than $`2d`$ and $`|h j-h'j'|\lt dp`$. Reducing modulo $`p`$ now gives $`j=j'`$, since $`1\le h\lt p`$. The $`z`$-increments agree, so
```math
 h(k+\ell)\equiv h(k'+\ell')\pmod d .
```
Since $`2h`$ is invertible modulo $`d`$ and the row differences agree, we recover $`k=k'`$ and $`\ell=\ell'`$. Thus every positive difference within a column determines both endpoints, including the column.

Suppose
```math
 X_{k,j}-X_{\ell,b}=X_{u,a}-X_{v,c}>0.
```
Reduction modulo $`2p`$ gives $`j-b=a-c`$ as integers, since both are strictly between $`-p`$ and $`p`$. If this difference is zero, the preceding argument applies. Otherwise reduce the original equality modulo $`M`$, cancel the linear terms and divide by $`2p`$. We get $`j^2-b^2\equiv a^2-c^2\pmod p`$. As above this gives $`j=a`$ and $`b=c`$. Hence
```math
 X_{k,j}-X_{u,j}=X_{\ell,b}-X_{v,b}.
```
A nonzero common value is impossible by the within-column result, reversing both differences if needed, because $`j\ne b`$. So $`k=u`$ and $`\ell=v`$. This proves the assertion. Also two marks cannot coincide, by reduction modulo $`2p`$ and strict increase within a column.

## Joining the rows

Divide the marks by $`M`$ temporarily and write $`\eta=1/(2p^2)`$. The gap from column $`j`$ to column $`j+1`$ within row $`k`$ becomes
```math
 B_k+(2j+1)/p+\eta .
```
These gaps are positive and strictly increasing within the row.

Consider the join from row $`k`$ to row $`k+1`$. Write $`B=B_k`$ and $`D=A_{k+1}-A_k`$. Set
```math
 r+1=\lceil D/B\rceil .
```
Since $`5p/17\lt D/B\lt 7p/16`$, we have $`p/4\lt r\lt r+1\lt p/2`$. We will stop the first row at column $`t=s+r`$ and start the next at column $`s`$. The gap at the join is
```math
 G(s)=D-Br-r^2/p-r\eta+s(16-2r/p).
```
Subtract the last gap of the first row and call the difference $`W(s)`$. Then
```math
 W(s)=D-B(r+1)-((r+1)^2-2)/p-(r+1)\eta
        +s(16-2(r+1)/p).
```
We need $`W(s)>0`$ and $`G(s)`$ less than the first gap of the next row. Equivalently,
```math
 0\lt W(s)\lt 16-2(r-1)/p.
```
We have $`-B-p\lt W(0)\lt0`$ by the choice of $`r`$. Take the least nonnegative integer $`s`$ with $`W(s)>0`$. The step of $`W`$ is positive and smaller than the upper endpoint by $`4/p`$, so this $`s`$ works. Moreover,
```math
 s\le (B+p)/14+1\lt p/10,
```
since $`B\lt272d`$ and $`p>1000d`$. Thus $`p/4\lt t\lt 3p/5`$.

Make these choices independently for each join. Start row zero at column zero and end the last row at column $`p-1`$. In every row keep all columns from its chosen start to its chosen end, inclusive. Every row starts below $`p/10`$ and ends above $`p/4`$, so no two cuts interfere and every gap used in the comparison exists. Concatenating the retained segments now gives strictly increasing marks with strictly increasing gaps.

## Size

There are at least $`dp/10`$ gaps in total. Restoring the factor $`M`$, each gap is less than $`273dM\le 2200000000d^3`$ and is a positive integer. By Bertrand's postulate we can take an odd prime $`d`$ of order $`N^{1/3}`$ with $`2200000000d^3\le N`$, and then choose $`p`$ in the required interval. This proves the theorem.

## Review and checks

Sessions 03 and 11 independently checked the written proof at SHA-256 `dcbc500e09a172021e129b11fd97f3f1afea466bc21aa4782b5a34c494877528`, before this paragraph was added. Both checked the separation of differences, including the crossed columns, and the strict inequalities at the joins. These were internal mathematical reviews. The [finite checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-357-distinct-consecutive-sums/check_power.py) compares the sorted differences directly in small arrays and finds the cuts using the integer marks themselves.
