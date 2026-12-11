# Arbitrary unions of interval difference sets

In [Botsford, *A lower bound for the number of cycle spectra of graphs*, Section 16(i), p. 23](https://zenodo.org/records/22966207/files/bound_paper.pdf#page=23), the proposed upper bound is $`O(2^{n/2})`$ for graphs in which every block containing a cycle becomes a path after deletion of a vertex. We prove it, allowing arbitrary gluing and disconnected graphs.

Write $`\Delta(A)`$ for the positive differences of an integer set as in [the interval theorem](DIFFERENCES.md). Give a nonsingleton $`A`$ cost $`a=1+\max A-\min A`$. We prove that there are $`O(2^{n/2})`$ possible unions

```math
                \bigcup_i\Delta(A_i),\qquad \sum_i a_i\le n. \tag{1}
```

This includes the empty union. A cycle belongs to a single block. For a cyclic block of order $`m+1`$, number the vertices of its remaining path consecutively and take $`A`$ to be the neighbors on the path of the deleted vertex. Its spectrum is $`2+\Delta(A)`$ and the cost is at most $`m`$. The sum over all blocks of their orders minus one is the number of vertices minus the number of connected components, by the block decomposition. This proves the graph claim from (1). The order is sharp already for one hub and a path.

## 1. A preliminary bound for the other summands

With budget $`k`$ there are at most

```math
                   2^{k/2+O(\sqrt k\log(k+2))} \tag{2}
```

possible unions for $`k\ge1`$. Indeed sets of cost at most $`\sqrt k`$ contribute only a subset of the first $`\lfloor\sqrt k\rfloor`$ positive integers. There are at most $`\sqrt k`$ other summands. Listing their costs takes $`O(\sqrt k\log(k+2))`$ bits. For each one use the [interval estimate](DIFFERENCES.md) of $`O(2^{a_i/2})`$ possibilities. The product of the constant factors costs $`O(\sqrt k)`$ more bits. For $`k=0`$ the count is one.

Let $`a`$ be the largest cost in (1). If $`a\le 0.49n`$, the entire union fits in the first $`\lfloor0.49n\rfloor`$ positions. Otherwise put $`k=n-a`$. We have $`k\le1.05a`$. The largest set contributes $`D`$ with normalized endpoints $`0,a-1`$. By [stability](DIFFERENCES.md#1-stability-with-an-exponential-error) the exceptional choices of $`D`$ number at most $`O(2^{a/2-\rho a})`$, adjusting the constant for the difference between $`a`$ and $`a-1`$. Their contribution even with all the other choices from (2) is exponentially negligible after summing over $`a`$.

For large $`a`$ the interval description guarantees that $`D`$ contains all positive lengths up to $`0.48a`$. The parity description guarantees all positive even lengths up to $`0.98a`$.

## 2. A second summand of comparable size

If the second largest cost $`b`$ is at least $`0.9a`$, the union of the first two summands already contains either all lengths up to $`0.48a`$ or all even lengths up to $`0.98a`$, just by looking at the first summand. It lies below $`a`$. Thus there are at most $`2^{0.52a+O(1)}`$ possibilities. This saves a fixed positive multiple of $`a`$ in the exponent compared with $`(a+b)/2`$. Applying (2) to budget $`k-b`$ and summing over $`a,b`$ preserves an exponential saving.

## 3. All remaining costs below nine tenths

Suppose every other cost is less than $`0.9a`$. In the interval case the other summands can affect only positions greater than $`0.48a`$ and below $`\min(k,0.9a)`$. The number of such positions is at most

```math
 \max(0,\min(k,0.9a)-0.48a)+O(1)
                      \le (7/15)k+O(1).
```

Use the one-interval bound for $`D`$. The total at this $`k`$ is $`O(2^{n/2-k/30})`$, summable.

In the parity case the other summands cannot affect the even positions. Let $`R`$ be their union on the odd positions, all less than $`\min(k,0.9a)`$. Take $`\theta=1/100`$. If $`|R|\le\theta k`$ then there are $`O(2^{k/4})`$ possibilities by the binomial bound, which again suffices.

For larger $`R`$, we need a saving **for each fixed** $`R`$. Take the exceptional point $`x`$ of the parity description on $`[0,a-1]`$, and write $`q=\min(x,a-1-x)\le(a-1)/100`$. Use the estimate [(1) in the parity count](DIFFERENCES.md#3-counting-the-parity-case) with

```math
                         T=q/2+\theta k/8.
```

With $`x`$ fixed, just $`O(2^{a/2-cT})`$ inputs miss a positive even difference up to $`a-1-T`$. For the other inputs there are at most $`T/2+O(1)`$ undetermined even positions. All odd differences of $`D`$ are at most $`a-1-q`$. This bound also includes all of $`R`$, since $`q\le(a-1)/100`$ and $`R`$ lies below $`0.9a`$. In the union, each position in $`R`$ is already present. Thus the total number of choices of the union in this second group is bounded by

```math
 2^{T/2+(a-q)/2-|R|+O(1)}
       \le 2^{a/2-q/4-15\theta k/16+O(1)}.
```

Both estimates sum geometrically over $`q`$, with at most two choices of $`x`$ at a given $`q`$. For some $`c'>0`$ this bounds the possibilities for each fixed large $`R`$ by $`O(2^{a/2-c'k})`$. The number of such $`R`$ is at most (2), since taking the odd part is a function of the union. The total bound for this case is therefore

```math
 \sum_{k\ge0} O\left(2^{n/2-c'k+O(\sqrt k\log(k+2))}\right)
      = O(2^{n/2}).
```

This proves (1). The estimates use the restrictions on the blocks and do not bound the number of spectra of all graphs.
