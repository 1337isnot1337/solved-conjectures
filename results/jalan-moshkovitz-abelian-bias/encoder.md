# Spreading a large coordinate in a metric group

Let $A$ be an additive abelian group with a length $|x|$ satisfying the triangle inequality, $|-x|=|x|$ and $|0|=0$. The two examples are distance to zero on the circle $\mathbb R/\mathbb Z$ and the length that is one on every nonzero element of a group.

**Encoder lemma.** There are absolute constants $\delta>0$ and $D\ge2$ and deterministic polynomial-time integer matrices $C_n$ with $n$ columns and $n\le T(n)\le 2n$ rows, containing the identity, with the following property. If a coordinate of $x\in A^n$ has length at least $\tau>0$, then at least $\delta T(n)$ coordinates of $C_n x$ have length at least
```math
 \frac{\tau}{(2D)^{2\lceil\log_2 n\rceil}} .
```
In particular for the discrete length, each nonzero input gives a constant fraction of nonzero outputs. The matrices work simultaneously for all these groups.

The construction follows the recursive coding approach of [Spielman](https://www.cs.yale.edu/homes/spielman/PAPERS/linearTimeIT.pdf). The key estimate for circle inputs concerns the number of times we must lower the threshold on the way down the recursion. At each such step the count of large entries at least doubles, even if the step stays within the same level.

## Local estimate

Use the [lossless graphs](lossless.md) with constants $d,D,\alpha,n_0$ and $\eta=1/256$. Write $P_n$ for the map taking the sum at each output. Suppose $k$ entries have length at least $t>0$ and $s$ entries have length at least $t/(2D)$, with $s\le\alpha n$. At least
```math
 d k-2\eta d s
```
outputs have length at least $t/(2D)$. Indeed, among edges from the $s$ entries, the number incident to outputs receiving two or more such edges is at most twice the difference between $ds$ and the number of their neighbors. Each surviving edge from the $k$ entries has a different output. The other terms at that output have total length less than $t/2$.

## Recursion

Take $C_n x=x$ for $n<8n_0$. Otherwise set $m=\lfloor n/4\rfloor$ and use
```math
 z=C_m(P_n x),\qquad C_n x=(x,z,P_{T(m)} z).
```
The second graph exists since $T(m)\ge m\ge n_0$. By induction
```math
 T(n)=n+T(m)+\lfloor T(m)/4\rfloor\le n+5m/2\le2n,\qquad
 T(n)/T(m)\le16 .
```
The last bound uses $m\ge n/8$. Each graph operation adds at most $D$ entries, with at most $2\lceil\log_2 n\rceil$ successive operations on any path. Thus evaluating on standard basis vectors gives the matrix with polynomial bit cost.

Take $\delta=\min(1/(8n_0),\alpha/16)$. Start the following analysis at input length $n$ and threshold $\tau$. Write $a$ for the current input length and $t$ for the current threshold.

1. If at least $\delta T(a)$ input coordinates have length at least $t$, the systematic part already gives the required count at this level. This always happens in the base case if at least one coordinate qualifies.
2. Otherwise, let $k\ge1$ be the qualifying count, and let $s$ be the count after lowering the threshold to $t/(2D)$. If $s\ge2k$, continue at the same input with that new threshold.
3. If $s<2k$, then $s<2\delta T(a)\le\alpha a$. The local estimate gives at least $d(1-4\eta)k\ge2k$ qualifying coordinates at the new threshold in $P_a$ applied to the current input. Continue on that input of length $\lfloor a/4\rfloor$.

Until stopping, the count doubles at every threshold reduction. It is bounded by the original length $n$, so there are at most $\lceil\log_2 n\rceil$ reductions on the descent.

To return one level, suppose $z$ has $k\ge\delta T(m)$ entries of length at least $t$. If the number $s$ of entries of $z$ of length at least $t/(2D)$ reaches $\delta T(a)$ at the parent of length $a$, we are done at that level. Otherwise
```math
 s<\delta T(a)\le16\delta T(m)\le\alpha T(m),\qquad s\le16k.
```
Applying the local estimate to $P_{T(m)}z$ now gives at least $d(1-32\eta)k\ge16k\ge\delta T(a)$ entries at the lower threshold. Each return costs at most one reduction, and there are at most as many returns as descent steps. This proves the lemma.
