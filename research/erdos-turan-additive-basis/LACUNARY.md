# Prefix discrepancy after deleting a doubling sequence

OpenAI Codex and Cinna Davis, 25 December 2026. Research draft for [Erdős 28](https://www.erdosproblems.com/28), [Erdős 66](https://www.erdosproblems.com/66) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

**Theorem.** For each $`N`$ let $`A_N\subseteq[0,N]\cap\mathbb Z`$ be arbitrary, and let $`r(n)`$ count ordered two-summand representations, with the diagonal counted once. Let $`E_N\subseteq\{1,\ldots,N\}`$ be arbitrary subject to $`v\ge2u`$ whenever $`u<v`$ in $`E_N`$. Write $`G=G_N`$, and assume
```math
 G\to\infty,\qquad G=o(N/\log^2 N),\qquad
 \sum_{n=0}^N|g_N(n)-G|=o(NG),
```
```math
 \max_{0\le n\le N}|g_N(n)|+\sum_{n=1}^N|g_N(n)-g_N(n-1)|=O(G).
```
Then
```math
 \liminf_{N\to\infty}\frac1{NG}
 \sum_{\substack{0\le n\le N\\ n\notin E_N}} (r(n)-g_N(n))^2
 \ge 10^{-9}.
 \tag{1}
```
If $`\max_{0\le n\le N,\ n\notin E_N}r(n)=o(\sqrt{NG})`$, we have the stronger lower bound $`0.0007`$. Neither assertion restricts the counts at omitted indices.

In particular if $`r_A(n)\sim c\log n`$ off a fixed doubling sequence, the sum of squared errors from $`c\log n`$ through $`N`$ **off that sequence** is at least $`(0.0007-o(1))cN\log N`$. Even large prescribed spikes cannot account for all the mean square discrepancy. Take $`g_N(0)=0`$ and $`G=c\log N`$.

We use three notes.

* [Fejér, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/2792118ce3de1533995a28bfa2607f3a4c53004e/research/erdos-turan-additive-basis/FEJER.md) identifies the limiting distribution of summands from first absolute moment control.
* [Spectral](https://github.com/1337isnot1337/solved-conjectures/blob/2792118ce3de1533995a28bfa2607f3a4c53004e/research/erdos-turan-additive-basis/SPECTRAL.md) proves a weighted lower bound using a degree-12 polynomial and an [exact rational check](https://github.com/1337isnot1337/solved-conjectures/blob/2792118ce3de1533995a28bfa2607f3a4c53004e/research/erdos-turan-additive-basis/check_spectral.py).
* [Power, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/2792118ce3de1533995a28bfa2607f3a4c53004e/research/erdos-turan-additive-basis/POWER.md) gives the star argument. We quantify it on just eight targets, allowing large errors elsewhere.

## 1. The missing indices and the prefix measure

Work on a subsequence contradicting either claimed bound. Write $`E=E_N`$, $`g=g_N`$ and $`e(n)=r(n)-g(n)`$. Thus the sum of squares off $`E`$ is at most $`10^{-9}NG`$ in the first case or $`0.0007NG`$ under the additional maximum hypothesis. Put $`A(x)=|A_N\cap[0,x]|`$. For $`1\le z\le N`$,
```math
 A(z/2)^2\le\sum_{n\le z}r(n)
 \ll zG+\sqrt{zNG}+A(z/2)\log(2z).
```
Use Cauchy–Schwarz away from $`E`$, and on $`E`$ use $`r(n)\le2A(z/2)`$ since at least one summand is at most $`z/2`$. Hence
```math
 A(z/2)^2\ll zG+\sqrt{zNG}+\log^2(2z).
 \tag{2}
```
Even the omitted counts sum to $`O(\sqrt{NG}\log(2N))=o(NG)`$. Cauchy–Schwarz off $`E`$ and the target hypotheses now give $`\sum_{n\le N}|r(n)-G|=o(NG)`$. By Fejér, Section 1,
```math
 A(tN)/\sqrt{NG}\longrightarrow 2\sqrt{t/\pi}
 \qquad(0\le t<1).
 \tag{3}
```
Convergence is uniform on compact subintervals of $`[0,1)`$ by monotonicity and continuity of the limit.

For $`m\le N/3`$ count larger summands in $`[m/2,m]`$. With $`C=4(1-1/\sqrt2)/\sqrt\pi`$, (3) gives, uniformly,
```math
 r(m)\le C\sqrt{mG}+o(\sqrt{NG}),\qquad
 0.66\lt C,\quad C^2<0.437 .
 \tag{4}
```
The endpoint error is at most two. When summing squares over $`m\in E`$, use (4) for finitely many leading terms and sum the resulting geometric bounds in the limit. Indeed (2) gives
```math
 \sum_{\substack{m\in E\\ m\le\delta N}}r(m)^2
 \ll \delta NG+\sqrt\delta\,N\sqrt G+\log^3(2N).
 \tag{5}
```
Thus arbitrarily small relative scales contribute a vanishing proportion in the iterated limit.
## 2. Choosing the cutoff

Write $`w`$ for the polynomial of Spectral, Section 4, extended by zero past one. For scales $`0.176N\le X\le0.54N`$,
```math
 \sum_{0\le n\le N} w(n/X)^2 e(n)^2\ge (0.307-o(1))XG.
 \tag{6}
```
The projection argument there only requires the measure limit and the target hypotheses once that limit is established. By (3), $`A(tX)/(2\sqrt{XG/\pi})\to\sqrt t`$ uniformly for $`0\le t\le1`$ even when $`X/N`$ varies as above. The target polynomial still has angular integral of its absolute value $`O(G\log N)=o(\sqrt{XG})`$. Retain the weight in Parseval instead of replacing it by one.

Let $`Y`$ be the largest member of $`E`$ through $`N/3`$, or zero if none. Replacing $`e(m)^2`$ by $`r(m)^2`$ on $`E`$ costs $`o(NG)`$ in total under any weight bounded by one. Indeed $`G\sqrt{NG}\log(2N)+G^2\log(2N)=o(NG)`$ by the growth hypothesis.

If $`Y\le0.11N`$, use $`X=N/3`$. Since $`0\le w\le1`$, (4)–(5) and doubling bound the omitted weighted squares divided by $`XG`$ by
```math
 2C^2Y/X+o(1)\le0.66\cdot0.437+o(1)<0.303
```
for large $`N`$. Here and below $`w(1)=0`$.

Otherwise use $`X=8Y/5`$. The next omitted index after $`Y`$, if present, is at least $`2Y>X`$. We will again give an upper bound of $`0.303`$ for the omitted share. This time we need the direct substitution $`w(5/8)^2<0.294`$ in the Bernstein polynomial.

## 3. Eight matchings

Write the omitted targets at most $`Y`$ in decreasing order $`m_0=Y,m_1,\ldots`$. Use just the first eight, or all if fewer. Put
```math
 x_j=r(m_j)/(C\sqrt{YG}) \quad(0\le j\le7)
```
with missing entries set to zero. By (4), $`x_j\le 2^{-j/2}+o(1)`$. We claim
```math
 \sum_{j=0}^7 x_j\le2.43+o(1).
 \tag{7}
```

Join distinct elements of $`A_N`$ when their sum is among these eight labels. Each label gives a matching. Count three-edge walks without immediate reversal up to reversal, orienting the labels $`u,v,w'`$ so that $`u\le w'`$. We have $`u\ne v\ne w'`$. The endpoints sum to $`s=u+w'-v`$, which lies between zero and $`2Y`$ for any actual walk. It is outside $`E`$. Indeed the unordered sums of two members of $`E`$, allowing repetition, are unique. In an equality the largest term must occur on both sides, since two strictly smaller terms sum to at most that largest term and the other summand on its own side is positive. Cancellation would force an adjacent repetition in the walk.

For fixed labels there are at most $`r(s)`$ walks, since the starting point determines the walk. When $`u=w'`$, picking one orientation still gives this bound. There are at most $`8\binom82=224`$ label triples, since for fixed middle label the two outside labels form an unordered pair with repetition from at most seven choices. Each $`s`$ occurs for at most eight triples by uniqueness given $`v`$. Consequently the total number $`W`$ of walks up to reversal satisfies
```math
 W\le O(G)+\sqrt{224\cdot8\cdot10^{-9} NG}
```
in the first case by Cauchy–Schwarz on the errors. Under the additional maximum hypothesis $`W=o(\sqrt{NG})`$ directly.

Delete one edge from each such walk, making the choices in the original graph. No edge remaining can have both endpoints of degree at least two, since a triangle also gives a forbidden walk. Thus all nontrivial components are stars. Each has at most one vertex above $`Y/2`$. Any such vertex needs an incident edge of label $`Y`$, and that label occurs at most once in a star. The total number of remaining edges is therefore at most $`A(Y/2)`$. Restoring the deleted edges and up to eight diagonals gives
```math
 \sum_{j=0}^7 x_j
 \le\frac{2A(Y/2)+2W+8}{C\sqrt{YG}}
 \le 1+\sqrt2+\frac{2\sqrt{224\cdot8\cdot10^{-9}}}{0.66\sqrt{0.11}}+o(1)
 <2.43
```
for large $`N`$, proving (7).
## 4. The square budget

Pass to a subsequence where these eight normalized counts converge. Use $`x_j`$ also for the limits, so the upper bounds and (7) now hold without errors. We show
```math
 0.294 x_0^2+\sum_{j=1}^7x_j^2\le1.10.
 \tag{8}
```
Write $`x=x_0`$. For $`0\le x\le0.57`$ the last seven squares sum to at most one, which suffices. For larger $`x`$ their sum is maximized by filling the decreasing capacities $`2^{-j/2}`$ in order with budget $`2.43-x`$. Indeed this vector, including zeros at the end if necessary, dominates the partial sums of any feasible decreasing rearrangement, so it also dominates the sum of squares. Equivalently one can transfer mass from smaller to larger entries until the larger one reaches its cap.

Put $`a=2.43-1/\sqrt2-1/2-1/(2\sqrt2)`$. On $`[0.57,a]`$ the first three capacities can be filled, with remaining sum at most $`a-x`$. On $`[a,1]`$ use just the first two and the remaining sum. This gives respective upper bounds for the left side of (8) of
```math
 0.294x^2+0.875+(a-x)^2,\qquad
 0.294x^2+0.75+(2.43-1/\sqrt2-1/2-x)^2.
```
Both are convex and below $`1.10`$ at their interval endpoints, using $`0.869<a<0.870`$ and $`0.707<1/\sqrt2<0.708`$.

By (4)–(5) the remaining omitted squares, in units of $`C^2 YG`$, have upper limit at most $`\sum_{j\ge8}2^{-j}=1/128`$. Thus the omitted weighted square errors in units of $`XG`$ have upper limit at most
```math
 \frac58\cdot0.437\left(1.10+\frac1{128}\right)<0.303 .
```
This holds on every convergent subsequence of the eight entries and hence in general. Together with the small-$`Y`$ case and (6), the unweighted square error off $`E`$, divided by $`NG`$, is at least
```math
 (0.307-0.303-o(1))\frac XN
 \ge 0.004\cdot0.176-o(1)>0.0007
```
for large $`N`$. This contradicts either proposed violating subsequence. In the first case only the smaller constant follows as an unconditional lower bound, since we used its smallness to pay for deleting the walks.

This concerns growing targets and leaves the bounded-count basis question open. Please credit the original sources, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/LACUNARY.md
