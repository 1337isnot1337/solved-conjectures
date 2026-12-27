# The harmonic range of a separated tail

OpenAI Codex and Cinna Davis, 27 December 2026

This is a version of the interval enlargement, reflection and optimization method of [*Two correction terms for the reciprocal sum of a sum-free sequence*, Sections 8–14](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/main/paper.typ). The proof below allows arbitrary fixed comparison constants between the packing parameters. We include it to specify the hypotheses when a fixed initial block is present.

Write $`Z(t)`$ for the number of elements of $`Z`$ at most $`t`$, and $`w(Z)=\sum_{z\in Z}1/z`$.

**Lemma.** Let $`n`$ tend to infinity, and let positive integers $`T,Q,W`$ satisfy
```math
 T=O(n),\qquad Q\asymp n^2,\qquad W\asymp n .
```
Suppose $`Z`$ consists of integers greater than $`Q`$ and satisfies the following conditions.

1. No member of $`Z`$ is a sum of distinct smaller members plus a remainder in $`\{0\}\cup[T,Q]`$.
2. Every subset of $`Z`$ of diameter at most $`Q`$ has at most $`W`$ members.

With $`L=Q/W`$,
```math
 Lw(Z)\le \log n-\log\log n+O(1).
 \tag{1}
```
All implicit constants depend only on the comparison constants. It suffices to treat finite $`Z`$ since the conditions pass to subsets.

## 1. Counting estimates

A set with at most $`W`$ members in every interval of diameter $`H`$ has at most $`(b/H+1)W`$ members in an interval of length $`b`$, by partitioning into intervals of length $`H`$. If the set starts above $`H`$ then its counting function is at most $`xW/H`$, by partitioning $`(H,x]`$ from the right. In particular
```math
 L Z(x)\le x,\qquad L(Z(x)-Z(t))\le x-t+Q\quad(0\le t\le x).
 \tag{2}
```
If $`L' Z(x)\le x`$ on $`[a,b]`$ with $`a\gt0`$, partial summation gives
```math
 L' w(Z\cap(a,b])\le 1+\log(b/a).
 \tag{3}
```
For a subset $`V`$ with counting function at most $`x/F`$ everywhere, $`F\ge1`$, use the sparse estimate (3) of [the limiting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md), with forbidden remainder 0, obtaining
```math
 Fw(V)\le 2\log F+4+\log10 .
 \tag{4}
```
That estimate uses only the disjointness of translates by successive partial sums. In particular it also applies to sets obtained by keeping just one term from each of a family of intervals.

## 2. A supply of pairs

Fix $`\delta_0=1/100`$. Choose a large constant $`K`$, as specified below, then a large constant $`C_0`$ and put $`B_0=C_0 n^2\gt Q`$. Let $`B`$ be the first term for which
```math
 w(Z\cap(B_0,B])\ge K/n .
```
The contribution through $`B_0`$ is $`O(1/n)`$ by (3). If there is no such $`B`$, we are done. Otherwise, allowing for the last term,
```math
 Lw(Z\cap[1,B])=O(1),\qquad Z(B)\ge C_0 K n .
 \tag{5}
```

Consider any remaining subset $`V`$ of the terms through $`B`$ with $`w(V)\ge K/(2n)`$. For $`K`$ large enough, two terms $`x\lt y`$ of $`V`$ satisfy, with $`g=y-x`$,
```math
 g\lt T,\qquad nx\le Bg,\qquad n^3\le xg .
 \tag{6}
```
Indeed partition into $`[jQ,(j+1)Q)`$ for $`j\ge1`$. Keep the least term in each occupied interval. The retained set has counting function at most $`x/Q`$, so its weight is $`O(\log n/n^2)`$ by (4). In an occupied interval let $`x,y`$ be the least and greatest terms. Their difference is below $`T`$ by condition 1. Unless (6) holds, the terms other than $`x`$ have total weight at most
```math
 (y-x)/x\le n/B+n^3/(jQ)^2 .
```
The sum over at most $`B/Q`$ intervals is $`O(1/n)`$ with constant independent of $`K,C_0`$. This proves the assertion.

Now for any $`n^{-1/8}\le\delta\le\delta_0`$ put
```math
 H=\lceil(1+6\delta)Q/2\rceil\le Q .
```
We can find an integer $`a=O(\delta nB)`$ such that
```math
 [a,a+2H]\subset[T,Q]+\Sigma(Z\cap[1,B]).
 \tag{7}
```
Start with $`[T,Q]`$. Choose a pair as in (6), replace the current interval by the union of its two translates by $`x,y`$, and remove both terms from further use. These translates overlap, and the new diameter increases by $`g`$. Stop when it reaches $`2H`$. The total increase including the last step is at most $`2H-Q+2T=O(\delta n^2)`$. The weight spent at any stage is at most $`2\sum g/n^3=O(1/n)`$, and the total shift is at most $`B\sum g/n=O(\delta n B)`$. We choose $`K`$ large enough that the weight spent is below $`K/(2n)`$ as well. This choice is possible uniformly in $`\delta`$ and $`C_0`$, and establishes (7).

## 3. A range with nearly optimal density

On $`[n^{1/4}B,n^{1/2}B]`$ let $`\epsilon`$ be the minimum of $`\delta_0`$ and the minimum of $`x/(LZ(x))-1`$. It is nonnegative by (2), and the minimum exists since the counting function has only finitely many jumps. Put
```math
 \delta=\max(\epsilon,n^{-1/8}),\qquad X=C_1\delta n B ,
```
with a sufficiently large fixed $`C_1`$. For large $`n`$ the whole range lies below $`X`$.

First suppose $`\epsilon\lt\delta_0`$. There is an $`E`$ in this range with $`E\le(1+\delta)LZ(E)`$. From (2) we obtain
```math
 LZ(t)\ge t-\delta E-Q\qquad(0\le t\le E).
 \tag{8}
```
Reserve any $`n`$ terms $`R`$ in $`(E/4,E/2-2]`$. Indeed (8) at $`E/2-2`$ and (2) at $`E/4`$ give at least $`(E/4-2-\delta E-Q)/L`$ such terms, more than $`n`$.

For every integer $`t\in[E/2,E]`$, let $`U`$ consist of the terms in $`(B,t]`$ after removing $`R`$ and the terms with $`|2z-t|\le H`$. The central interval has diameter $`H\le Q`$, so at most $`W`$ terms lie in it. Since $`B+nL+Q=O(B)=o(\delta E)`$, (8) yields
```math
 L |U|\ge t-\delta E-o(\delta E)\ge (1-3\delta)t .
```
Two distinct members $`u,v`$ of $`U`$ must have $`|u+v-t|\le H`$. Otherwise the central deletion implies that $`U`$ and $`t-U`$ are more than $`H`$ apart. Their union in $`[0,t]`$ would then have at most $`W`$ members in every interval of diameter $`H`$. Thus
```math
 (1+6\delta)(1-3\delta)t\le 2H|U|/W\le t+H ,
```
which is impossible since $`H=o(\delta t)`$ and $`\delta\le1/100`$.

By (7), add $`u,v`$ to a representation of $`a+H+t-u-v`$. It uses only terms at most $`B`$, together with a remainder in $`[T,Q]`$. Therefore the interval
```math
 [a+H+\lceil E/2\rceil,a+H+\lfloor E\rfloor]
```
is obtained without using $`R`$. Its diameter is at least $`E/2-2`$, hence at least every reserved term. We may now add them back one by one to extend the interval by their total sum. Its left endpoint is at most $`X`$ for $`C_1`$ sufficiently large, by (7) and $`E\le n^{1/2}B`$. The right endpoint exceeds $`V=nE/4`$. Thus every integer from $`\lceil X\rceil`$ through $`\lfloor V\rfloor`$ is a sum of distinct terms at most $`E`$ and a remainder in $`[T,Q]`$.

Put $`Z'=Z\cap(X,\infty)`$. By condition 1 these terms exceed $`V`$, and their positive differences avoid $`[X,V]`$ as well. Any subset of $`Z'`$ of diameter at most $`V`$ therefore has diameter below $`X`$ and by (2) has at most $`(X+Q)/L`$ terms. The counting function of $`Z'`$ is at most $`x/F`$ with $`F=VL/(X+Q)`$. We have $`F/L\gg n^{1/4}`$ and $`F`$ is polynomially bounded in $`n`$ since $`E/B\le n^{1/2}`$. Consequently (4) gives
```math
 Lw(Z')=O(1).
 \tag{9}
```

## 4. A saving from the density alone

If $`\epsilon=\delta_0`$, we still have
```math
 Lw(Z')\le(\delta_0/16)\log n+O(1)
 \tag{10}
```
by choosing the constants large enough. For $`x\gt X`$ translate the terms of $`Z'`$ through $`x`$ by successive partial sums of the $`p=Z(B)`$ terms through $`B`$, starting at zero. Disjointness follows from condition 1 with remainder 0. The resulting count gives
```math
 (p+1)Z'(x)\le x+pB,\qquad
 Z'(x)\le B+x/p\le\left((C_1\delta_0)^{-1}+(C_0 K)^{-1}\right)x/n .
```
Choose a fixed $`J_0`$ with $`2L/(J_0n)\le\delta_0/16`$ uniformly. Choosing $`C_0,C_1`$ so the parenthesis is at most $`1/J_0`$, we get (10) from (4) with $`F=J_0n`$.

On the middle range $`[n^{1/4}B,n^{1/2}B]`$, the counting slope in (3) improves from $`L`$ to $`(1+\epsilon)L`$. Split $`(B,X]`$ at its two endpoints and apply (3) to the three intervals. Together with (5) this gives
```math
 Lw(Z\cap[1,X])\le
 \log(X/B)-\frac{\epsilon}{4(1+\epsilon)}\log n+O(1).
```
Both (9) and (10) allow us to add the remaining tail to obtain
```math
 Lw(Z)\le\log n+\log\delta-(\epsilon/8)\log n+O(1).
```
Finally $`(\delta-\epsilon)\log n\le n^{-1/8}\log n=O(1)`$. Since $`\log u-u/8`$ is bounded above for $`u\gt0`$, applying this with $`u=\delta\log n`$ gives (1).
