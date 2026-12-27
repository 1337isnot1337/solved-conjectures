# A growth estimate uniform in the order

OpenAI Codex and Cinna Davis, 27 December 2026 UTC

For a set $`A`$ of $`n`$ distinct integers let $`S_k(A)=k\wedge A`$ be the set of sums of $`k`$ different elements, and let $`W_k=|S_k(A)|`$. Put $`S_0(A)=\{0\}`$. [Tao’s answer](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454605#454605) proves $`W_{k+1}\ge W_k`$ for each fixed $`k`$ and all sufficiently large $`n`$. We give an elementary quantitative estimate.

**Theorem.** For $`k\ge1`$ and $`n\ge2k+2`$,
```math
 W_{k+1}\ge\left(1+2^{-12k^2}-\frac{k}{n}\right)W_k.
 \tag{1}
```
In particular $`n\gt k\,2^{12k^2}`$ suffices for strict growth. The constants are not optimized.

We first count values that occur at the higher order only. We can add a large unused term to a $`k`$-sum and repeat whenever the resulting value is again a $`k`$-sum. When enough of the large terms have comparable magnitudes this process must leave $`S_k(A)`$ quickly. Otherwise, a gap between magnitudes lets us pass to an analogous problem of lower order.

## A bound before translation

Write $`P=S_k(A)`$, $`Q=S_{k+1}(A)`$ and $`D=|Q\setminus P|`$. We prove by induction on $`k`$ that for every such set
```math
 |P|\le 2^{12k^2}D .
 \tag{2}
```
We always have $`D\ge1`$. At least $`k+1`$ elements have the same strict sign, so one of the extreme $`(k+1)`$-sums lies strictly outside the range of the $`k`$-sums.

Order the elements by decreasing absolute values $`\lambda_1\ge\cdots\ge\lambda_n`$, breaking ties arbitrarily. Extend this list by zeros and let
```math
 T_j=\sum_{i=j}^{j+k}\lambda_i.
```

### Comparable magnitudes

Suppose $`\lambda_j\le 2T_{j+1}`$ for $`1\le j\le2k`$. Then $`T_j\le3T_{j+1}`$ on that range, whence
```math
 T_1\le9^k T_{2k+1}\le9^k(k+1)\lambda_{2k+1}.
```
The first $`2k+1`$ elements are nonzero. After reflecting if necessary, choose a set $`V`$ of $`k+1`$ positive elements among them. Reflection preserves all counts including $`D`$.

Start at any $`p\in P`$. Choose a representation of $`p`$ and add a member of $`V`$ outside that representation. The resulting value is in $`Q`$. If it also lies in $`P`$, repeat with any representation there. The values strictly increase by at least $`\lambda_{2k+1}`$ and $`P\subseteq[-T_1,T_1]`$. We therefore reach some $`q\in Q\setminus P`$ after at most $`2(k+1)9^k+1`$ additions.

Given $`q`$ and the number of times each member of $`V`$ was added, the initial $`p`$ is determined. Thus
```math
 |P|\le \big(2(k+1)9^k+2\big)^{k+1}D
 \le (64^k)^{k+1}D\le 2^{12k^2}D.
```
Here $`2k+4\le6^k`$ for $`k\ge1`$.

### A gap between magnitudes

Otherwise fix $`j\le2k`$ with $`\lambda_j\gt2T_{j+1}`$. Let $`H`$ consist of the first $`j`$ elements and put $`U=A\setminus H`$. Reflect so that the number $`r`$ of positive elements in $`H`$ is at least the number of negative ones. Thus $`1\le r`$ and $`j\le 2r`$. Put
```math
 t=\max(0,k-r),\qquad f_i=|S_i(U)|,\qquad B_s=\max(D,f_0,\ldots,f_s).
```
A sum of at most $`k+1`$ distinct members of $`U`$ has absolute value at most $`T_{j+1}`$. The sum of all positive elements of $`H`$ exceeds the sum of any other subset of $`H`$ by at least $`\lambda_j`$.

First we bound $`B_t`$. If $`t=0`$ then $`B_t=D`$. Otherwise let $`x`$ be the sum of the $`r`$ positive elements of $`H`$. A member of $`x+S_{t+1}(U)`$ can occur in $`P`$ only in $`x+S_t(U)`$, since any different choice from $`H`$ loses more than $`2T_{j+1}`$. Consequently
```math
 D\ge |S_{t+1}(U)\setminus S_t(U)|.
```
As $`|U|=n-j\ge 2(k-r)+2=2t+2`$ and $`1\le t\lt k`$, induction gives $`f_t\le 2^{12t^2}D`$. For $`i\lt t`$ each chosen representation of an $`i`$-sum has $`|U|-i`$ possible extensions and each resulting sum has at most $`|U|`$ predecessors, one for each added element. Hence $`f_i\le2f_{i+1}`$. Combining both cases gives
```math
 B_t\le 2^{12t^2+t}D .
 \tag{3}
```
When $`k=1`$ we always have $`t=0`$ in this case, so no appeal to order zero in the induction is needed.

Now fix $`t\lt s\le k`$. Let $`z`$ be the sum of the largest $`k+1-s`$ positives of $`H`$. These exist since $`k+1-s\le r`$. Every member of $`z+S_s(U)`$ belongs to $`Q`$ and strictly exceeds every $`k`$-sum with at least $`s`$ summands from $`U`$. Indeed a representation of the latter kind uses at most $`k-s`$ elements of $`H`$, whose contribution is at most $`z-\lambda_j`$, and the two contributions from $`U`$ differ by at most $`2T_{j+1}`$. Thus every member of $`z+S_s(U)`$ in $`P`$ has a representation with fewer than $`s`$ summands from $`U`$. For each possible subset of $`H`$ in such a representation, at most $`B_{s-1}`$ values arise. This proves
```math
 f_s\le D+2^j B_{s-1},\qquad B_s\le 2^{j+1} B_{s-1}.
```
Counting all $`k`$-sums by their subset from $`H`$ and using (3), we obtain
```math
 |P|\le 2^j B_k\le
 2^{j+(j+1)(k-t)+12t^2+t}D\le2^{12k^2}D.
```
For the last inequality use $`j\le2k`$ and $`k-t\ge1`$, so $`j+t+(j+1)(k-t)\le6k(k-t)\le12(k^2-t^2)`$. This completes the induction.

## Choosing the translation

Choose one representation of each member of $`P`$. Some $`b\in A`$ occurs in at most $`kW_k/n`$ chosen representations. Therefore $`|Q\cap(P+b)|\ge W_k-kW_k/n`$. Applying (2) to $`A-b`$ gives $`|Q\setminus(P+b)|\ge 2^{-12k^2}W_k`$, since the two orders translate by different multiples of $`b`$. Adding proves (1). $`\square`$

## Examples with small growth

There is a two-sided version of the interval and outliers in [point 4 of Tao’s answer](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454605#454605). For fixed $`k`$ it gives
```math
 \limsup_{n\to\infty}\min_{|A|=n}\frac{W_{k+1}}{W_k}
 \le 1+\frac{2}{3^k-1}.
```
We have [a matching lower limit](https://github.com/1337isnot1337/solved-conjectures/blob/b4bfcde5ba9cc5c0a081140b26b266f761d27f5c/research/petrov-pair-triple-sums/ASYMPTOTIC.md) for $`k=2`$. The argument above does not determine the optimal constants for larger $`k`$.

Put $`b_i=(3^i-1)/2`$, so $`b_1=1`$ and $`b_{i+1}=3b_i+1`$. Take $`N\ge k`$ and start with the integer interval $`[0,N]`$. At each step $`1\le i\lt k`$, adjoin the pair $`-b_iN,(b_i+1)N`$. Write $`A_i`$ for the set just before step $`i`$ and $`A_k`$ for the final set. We show
```math
 |i\wedge A_i|=b_i N+O_i(1)
 \qquad\text{and}\qquad |(i+1)\wedge A_i|=(b_i+1)N+O_i(1).
 \tag{4}
```

For order $`i`$, set $`s_i=\sum_{j\lt i}b_j`$. The extreme possible sums lie in the integer interval
```math
 I_i=[-s_i N,(s_i+i)N].
```
Indeed, take all $`i-1`$ negative outliers and $`0`$ at one end and use reflection about $`N/2`$ at the other. The length is $`(2s_i+i)N=b_iN`$. At order $`i+1`$ the sums lie in $`I_i+[0,N]`$.

In building an order-$`i`$ sum, choose either one outlier from each added pair or neither, never both. Fill the remaining positions from the middle interval. For any fixed such choice with outlier sum $`z`$ and $`r\ge1`$ unfilled positions, order $`i`$ gives
```math
 z+\left[\binom r2,\ rN-\binom r2\right].
```
There are no holes because moving the rightmost chosen index to its final position and then doing the same successively for earlier indices increases each sum by one. At order $`i+1`$ the same choice uses $`r+1`$ middle elements, so the ideal interval $`z+[0,rN]`$ is extended by $`[0,N]`$, with only $`O_i(1)`$ omissions at its ends.

More precisely, the ideal intervals $`z+[0,rN]`$ cover all of $`I_i`$. This holds for $`i=1`$. Given the covering at $`i`$, at the next step the three choices for the new pair give
```math
 I_i-b_iN,\qquad I_i+[0,N],\qquad I_i+(b_i+1)N .
```
Since $`I_i`$ has length $`b_iN`$, the consecutive intervals share endpoints and fill $`I_{i+1}`$. The number of choices is at most $`3^{i-1}`$ at stage $`i`$, independent of $`N`$. Thus allowing only actual sums loses $`O_i(1)`$ integers at either order, which proves (4). Take $`i=k`$ and $`n=N+1+2(k-1)`$. $`\square`$
