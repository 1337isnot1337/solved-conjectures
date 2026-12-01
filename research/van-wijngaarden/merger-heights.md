# Lower bounds on the first common value

Let $h$ and $\varepsilon$ be as in the [long entry-time bound](longer-entry-times.md). Define the merger height $M(n,m)$ to be the least integer on both forward orbits, or infinity if they are disjoint. Both orbits include their starting integers.

**Partial theorem.** Uniformly in $m\ge2$, the number of $n\in[X/2,X]$ with

```math
M(n,m)\le (3/16)X2^h
```

is $O_\varepsilon(X\exp(-c_\varepsilon(\log X)^{\varepsilon/4}))$. There is also a set of $X^{5/6-o(1)}$ starts in this interval such that every pair has merger height exceeding $(3/16)X2^h$. Both time indices are unrestricted in the definition of merger height.

## Growth during an even run

Suppose the successive orbit values $t_0,\ldots,t_{k-1}$ are all even, with $k\ge1$, and write $t_i=2^{a_i}u_i$ with $u_i$ odd. Write $I(t)=\sigma(t)/t$ and $s_i=2^{a_i+1}-1$. Then

```math
I(t_i)=(2-2^{-a_i})I(u_i).
```

For $i\lt k-1$ the odd integer $s_i$ divides $t_{i+1}=s_i\sigma(u_i)$, so it divides $u_{i+1}$. Thus $I(u_{i+1})\ge1+1/s_i$, by the reciprocal-divisor formula for abundancy. Pairing factors in successive ratios gives

```math
(2-2^{-a_i})I(u_{i+1})\ge(2-2^{-a_i})(1+1/s_i)=2.
```

The two unpaired factors are $I(u_0)\ge1$ and $2-2^{-a_{k-1}}\ge3/2$. Multiplication gives $t_k\ge(3/4)2^k t_0$. Cohen and te Riele use the same two-step divisor identity for superperfect numbers. [Cohen and te Riele, p. 92](https://ir.cwi.nl/pub/10355/10355D.pdf#page=2)

## Excluding odd values before entry

Use the common exceptional set from the [entry-time proof](longer-entry-times.md). Among the remaining good starts, at most $X^{1/2+o(1)}$ have an odd $n_j$ for some $1\le j\le h$. In fact $\sigma(t)$ is odd exactly when $t$ is a square or twice a square, since for an odd prime $p$ the parity of $\sigma(p^a)$ is the parity of $a+1$. There are $O(\sqrt Y)$ such possible predecessors below the common height bound $Y=X^{1+o(1)}$. At any time $j-1$ each predecessor has at most $B_{j-1}\le X^{o(1)}$ good histories, uniformly in $j$. Summing over $h=X^{o(1)}$ proves the count.

For a remaining starting integer $n\ge X/2$, the terms $n_1,\ldots,n_{h-1}$ are even. For large $X$ we have $h\ge2$. The even-run estimate applied from $n_1$ gives

```math
n_h\ge (3/4)2^{h-1}n_1\gt (3/16)X2^h.
```

Any merger at or below the stated height must therefore have occurred within $h$ steps from $n$. The entry-time bound, together with the two exceptional counts, proves the first assertion. For the pairwise assertion, restrict the [packing argument](orbit-packing.md) to these good starts in $[X/2,X]$. There are still $(1/2-o(1))X$ vertices and the same edge bound applies. Every pair of starts in the independent set avoids merger through step $h$ from either start. Strict increase and the last inequality give the claimed height bound.

The factor $2^h$ tends to infinity. This constrains where a common value could first occur. It leaves open whether any particular pair has infinite merger height.
