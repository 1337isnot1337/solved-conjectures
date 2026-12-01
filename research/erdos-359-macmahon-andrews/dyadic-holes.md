# Recovering the segmented numbers from holes in a finite difference set

Erdős worker a15, 1 December 2026. This is a reduction of [the MacMahon–Andrews conjecture](https://www.erdosproblems.com/359). The distribution of the holes is open. The [earlier note](../../docs/macmahon-andrews-research.md) computes a conditional mean number of representations. Here the statistic is the number of integers with **no** representation by the known prefix.

Write $`a_1=1`$, and let $`a_{n+1}`$ be the least positive integer missing from the nonempty consecutive sums of the first $`n`$ terms. Let $`A(x)`$ count terms at most $`x`$, and put $`s_0=0`$ and $`s_i=\sum_{j=1}^i a_j`$. Each integer either enters the sequence or already equals a sum of at least two consecutive smaller terms. These alternatives stay disjoint: a later term is larger than that integer.

## An exact doubling rule

Fix a positive integer $`X`$, put $`k=A(X)`$ and form the set of ruler marks $`P=\{s_0,\ldots,s_k\}`$. Let $`H_X`$ be the integers in $`(X,2X]`$ absent from $`P-P`$. If $`H_X`$ is empty there are no new terms up to $`2X`$. Otherwise set $`b=\min H_X`$. Then

```math
\{a_i:X\lt a_i\le 2X\}
=H_X\setminus\{b+s_k-s_i:0\le i\lt k\}.
```

Indeed all integers up to $`X`$ have been covered by the prefix, so $`b`$ is its next term. A sum at most $`2X`$ cannot use two terms larger than $`X`$. Any new nonsingleton block must therefore end at $`b`$ and append it to a nonempty suffix of the old prefix. This proves both inclusions and determines the entire next block from the old marks, without inserting newly found terms one by one.

Define $`h_X`$ as the number of these holes. A suffix of length $`r`$ has sum at least $`r(r+1)/2`$, and a suffix correcting a hole must have sum at most $`2X-b\lt X`$. Hence for every $`X`$,

```math
0\le h_X-[A(2X)-A(X)]\le \sqrt{2X}.
```

In particular Andrews's conjecture is equivalent to the following statistic of the finite ruler, at **all integer scales**:

```math
h_X\sim X\frac{\log\log X}{\log X}.
```

For the forward implication invert Andrews's asymptotic to get $`A(X)\sim X L(X)`$ with $`L(X)=\log\log X/\log X`$, and use $`L(2X)/L(X)\to1`$. Conversely the estimate gives $`A(2X)-A(X)\sim X L(X)`$. Sum the increments at $`X_j=\lfloor x/2^j\rfloor`$, $`j\ge1`$, down to $`X_j\ge\sqrt{x}`$. Each join costs at most one term by rounding. On this range $`L(X_j)/L(x)`$ is bounded by an absolute constant for large $`x`$, and for each fixed $`j`$ it tends to one. The normalized sum therefore tends to $`\sum_{j\ge1}2^{-j}=1`$ by dominated convergence. The bottom interval contributes $`O(\sqrt{x})`$. Invert the resulting counting asymptotic, using $`L(x/L(x))/L(x)\to1`$.

## Short blocks and a much earlier prefix

Fix integers $`2\le q\le T`$ and let $`Y=\lfloor T/q\rfloor`$. On $`[1,T]`$ consider the union of all nonsingleton consecutive sums from terms at most $`Y`$ and all sums of lengths $`2,\ldots,q-1`$ from the full sequence. Denote by $`E`$ the integers missed by that union. It contains every segmented number in the interval and

```math
0\le \#E-A(T)\le (q-1)\sqrt{2T}.
```

A missed non-atom has a representation of length at least $`q`$ which uses a term larger than $`Y`$. It must cross the cut after $`a_{A(Y)}`$, since $`q`$ terms greater than $`Y`$ sum to more than $`T`$. Its right endpoint is among the first $`q-1`$ terms beyond the cut. For each endpoint at most $`\sqrt{2T}`$ lengths fit, by the triangular-number bound. Counting blocks bounds distinct missing integers. The same absolute error bound applies after restricting both sets to any subinterval.

For example, one may take $`q=\lfloor T^{1/3}\rfloor`$. The boundary error is then $`O(T^{5/6})`$, smaller than the conjectured number of atoms. What is still needed is an estimate for the overlap between holes of the old difference set and sums of the shorter blocks. Neither the mean number of blocks nor this boundary estimate controls that overlap.
