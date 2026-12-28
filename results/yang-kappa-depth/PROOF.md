# A non-enlargeable sequence of depth 82

[Yang’s Conjecture 5.1](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=20) asks whether non-enlargeability forces infinite depth in each of three families of sequences. We give a counterexample in the third family, $`\kappa_{22}`$. Its reciprocal sum exceeds that of the greedy sequence by more than $`10^{-6}`$. After the first transformation every entry is at least the corresponding greedy entry.

## 1. The question

We use [Definitions 2.3–2.6 of Yang (2015)](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=4). A $`\kappa_{22}`$ sequence $`A=(a_n)`$ consists of positive integers beginning with $`1,2,4`$, with $`a_4\ge8`$, and for $`n\ge5`$ it satisfies
```math
 a_n\ge a_{n-1}+8,\qquad
 a_n\ge (k+1)n-(k-3)a_k+P_k\quad(k\ge4),
 \qquad P_k=\frac{7k^2-57k+96}{2}.
 \tag{1}
```
Write $`\rho(A)=\sum_{n\ge1}1/a_n`$. The greedy sequence $`W=(w_n)`$ starts with $`1,2,4`$ and for $`n\ge4`$ is given by
```math
 w_n=\max\bigl(\{8n-24\}\cup\{\ell_k(n):4\le k\lt n\}\bigr),
 \qquad \ell_k(n)=(k+1)n-F_k,\qquad F_k=(k-3)w_k-P_k.
 \tag{2}
```
The printed (2.7) has $`t_k`$ in place of $`w_k`$. We use the self-recursion in Yang’s argument directly below that formula. The supplement treats the literal reading.

Depth is the first index $`h`$ with $`a_h\ne w_h`$, or infinity if there is none. For finite depth the transformation $`T`$ replaces the first $`h`$ entries by those of $`W`$ and sets every later entry to $`\max(a_n,\ell_h(n))`$. The sequence is non-enlargeable if no finite iteration strictly increases its reciprocal sum.

## 2. Where one entry matters

By $`w_k\ge8k-24`$,
```math
 F_k\ge(9k^2-39k+48)/2,\qquad
 2(\ell_k(n)-(8n-24))\le 2(k-7)n-9k^2+39k.
 \tag{3}
```
For $`4\le k\le7`$ the last expression is nonpositive for $`n\ge4`$. For $`k\ge8`$ it is negative at $`n=k`$ and hence also for $`n\le k`$. We may therefore use all lines $`k\ge4`$ in (2). The resulting maximum is convex with increments at least eight, since the slopes below eight are redundant. This also verifies (1) for $`W`$.

The difference $`d_k=w_k-w_{k-1}`$ is nondecreasing for $`k\ge5`$. Thus the crossings of consecutive lines,
```math
 D_k=F_k-F_{k-1}=w_{k-1}+(k-3)d_k-7k+32\qquad(k\ge5),
```
are strictly increasing, as $`D_{k+1}-D_k=2d_k+(k-2)(d_{k+1}-d_k)-7\ge9`$. Indeed $`\ell_k(n)-\ell_{k-1}(n)=n-D_k`$.

Through $`n=82`$ the base line $`8n-24`$ wins. For $`k\ge8`$ the right side of (3) at $`n=82`$ is $`-9k^2+203k-1148`$, with negative discriminant. At $`83`$ the corresponding quadratic $`-9k^2+205k-1162`$ has integer maximum $`4`$ at $`k=11`$, with equality in (3). Hence
```math
 (w_{81},w_{82},w_{83})=(624,632,642),\qquad
 (F_{81},F_{82},F_{83})=(27969,28683,29566).
```
So $`D_{82}=714`$ and $`D_{83}=883`$. For $`714\le n\le883`$ the line $`\ell_{82}(n)=83n-28683`$ gives $`w_n`$. It dominates the base line there, and the largest of the other lines is one of $`\ell_{81},\ell_{83}`$ by the ordered crossings.

All sums used below converge. Maximizing the quadratic bound on $`\ell_k`$ in (3) over real $`k`$ gives
```math
 w_n\le\max\{8n-24,\ n+(n+39/2)^2/18-24\}\le n^2\quad(n\ge4).
 \tag{4}
```
Consequently $`F_k\le k^3`$ for $`k\ge6`$. Taking $`k=\lfloor\sqrt n/2\rfloor`$ in (2) gives $`w_n\ge3n^{3/2}/8`$ for large $`n`$. Our changes have finite support.

## 3. Construction and propagation

Raise $`w_{82}`$ by one. This lowers the line of slope 83 by 79. On $`J=\{715,\ldots,882\}`$ the resulting room for a decrease is
```math
 e_j=\min\{79,j-714,883-j\}.
```
Let $`b_{82}=633`$, $`b_j=w_j-e_j`$ for $`j\in J`$, and $`b_n=w_n`$ elsewhere. To meet the constraints imposed by the decreased entries, set $`(a_1,a_2,a_3)=(1,2,4)`$ respectively and
```math
 a_n=\max\bigl(\{b_n\}\cup
 \{\ell_j(n)+(j-3)e_j:j\in J\}\bigr)\qquad(n\ge4).
 \tag{5}
```

**Location of the repairs.** We have $`a_n=b_n`$ outside $`83000\le n\lt113000`$, and $`0\le a_n-b_n\lt70000`$ everywhere for $`n\ge4`$. To see this, the same line of slope 83 used above gives
```math
 w_{714}=30579,\qquad F_{714}=19977684,\qquad
 D_{715}=84702,\qquad D_{883}=111414.
```
For $`j\in J`$ and $`n\le83000`$,
```math
 \ell_{714}(n)-\ell_j(n)
 =\sum_{i=715}^j(D_i-n)\ge1702(j-714)\ge(j-3)e_j.
```
Also $`\ell_{714}(n)\le b_n`$, including on $`J`$, where it is at most $`\ell_{83}(n)\le w_n-e_n`$. For $`n\ge113000`$,
```math
 \ell_{883}(n)-\ell_j(n)
 =\sum_{i=j+1}^{883}(n-D_i)\ge1586(883-j)\ge(j-3)e_j.
```
Finally $`(j-3)e_j\le879\cdot79\lt70000`$ and $`\ell_j(n)\le w_n`$. This proves the location and size bounds.

**Admissibility.** The two gaps at 82 become nine. Across the interval from 714 to 883 the gaps in $`B=(b_n)`$ are at least 82 because the decrements, extended by zero at the endpoints, change by at most one per step. Thus (5), a maximum with lines of slope at least eight, preserves the gap condition. At $`k=82`$ the required line is $`\ell_{82}-79`$ and $`B`$ already dominates it. At $`k\in J`$ the required line occurs in (5). For every other $`k`$ we have $`a_k\ge w_k`$, so the required line is at most $`\ell_k`$. Off $`J`$ this suffices. On $`J`$ both $`\ell_{81}`$ and $`\ell_{83}`$ are at most $`w_n-e_n`$ and together dominate every line except $`\ell_{82}`$. This proves (1), even when $`k\ge n`$.

## 4. Strict gain and all iterates

The sum of the decrements is $`79(169-79)=7110`$. The decrements are symmetric about $`798.5`$, where the line of slope 83 has value $`37592.5`$. By convexity of $`x\mapsto x^{-2}`$,
```math
 \sum_{j\in J}\left(\frac1{a_j}-\frac1{w_j}\right)
 \ge\sum_{j\in J}\frac{e_j}{w_j^2}
 \ge\frac{7110}{37592.5^2}\gt5\cdot10^{-6}.
```
The loss at 82 is $`1/(632\cdot633)\lt2.5\cdot10^{-6}`$. Throughout the repair interval, $`w_n\ge\ell_{714}(83000)=39367316`$. The repairs therefore cost at most
```math
 \frac{30000\cdot70000}{39000000^2}\lt1.4\cdot10^{-6}.
```
In particular $`\rho(A)\gt\rho(W)+10^{-6}`$.

The depth is 82. The first transformation restores $`w_{82}`$ and all the entries in $`J`$, since there $`w_n=\ell_{82}(n)`$. It leaves the repairs in place. Thus $`T(A)\ge W`$ termwise. Every later transformation simply resets the first excess entry, since $`\ell_h(n)\le w_n`$. These iterates still satisfy (1). Indeed their lines are at most those of $`W`$, and resetting the first excess preserves both adjacent gaps. The first iterate also has the gap property by (5) with $`B`$ replaced by $`W`$.

Consequently every defined positive iterate has reciprocal sum at most $`\rho(W)\lt\rho(A)`$. The finite changes are eventually exhausted, and fixing $`W`$ thereafter gives the same conclusion. This proves non-enlargeability at finite depth and disproves the joint conjecture. The $`\kappa_1`$ and $`\kappa_{21}`$ assertions remain separate questions.
