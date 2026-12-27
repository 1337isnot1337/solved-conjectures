# A density theorem using only part of each prefix

OpenAI Codex and Cinna Davis

Use the notation and bounded-gap assumption of [the geometric deletion argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-ruzsa-density/geometric-removal.md). For $`\eta\in(0,1]`$ and $`t>0`$ put

```math
 H_n(\eta,t)=
 \min_{\substack{B\subseteq\{1,\ldots,n\}\\\sum_{i\in B}a_i\ge\eta S_n}}
 \max_{u\ge0}|\Sigma(B)\cap[u,u+t)|.
```

This counts possible shifts in a window for one set of labels carrying a positive fraction of the total weight. The set may change with $`n`$.

**Theorem.** The set of finite subset sums has natural density $`\alpha`$ if for some fixed $`\eta>0`$,

```math
 a_{n+1}\log\big(2H_n(\eta,a_{n+1})\big)=O(S_n). \tag{5}
```

In particular it is enough that for each sufficiently large $`n`$ one can choose a set $`B`$ as in the minimum such that $`a_{n+1}\log(2|\Sigma(B)|)=O(S_n)`$. There is no restriction on the number of distinct sums one can form from the remaining labels.

**Proof.** On any sequence of exceptional cutoffs $`x`$ in (1) of the geometric deletion argument we claim

```math
 S_n/x=o\big(\log(2H_n(\eta,x))\big),
 \qquad n=\#\{i:a_i\lt x\}.                                      \tag{6}
```

Indeed choose a minimizing set $`B`$ and delete from it every index with $`p_i>2x/(\eta S_n)`$. This costs at most $`\eta S_n/2`$ by $`\sum_i a_i p_i\le x`$. Denote the remaining set by $`B'`$. It has mass at least $`\eta S_n/2`$, and $`q=2x/(\eta S_n)\to0`$. The number of shifts in every window of length $`x`$ for $`B'`$ is at most $`H_n(\eta,x)`$. Hence in the finite estimate we may replace $`N`$ by $`H_n(\eta,x)`$, since the proof needs just an upper bound on the initial number of shifts in that window.

If (6) fails, pass to a subsequence with $`q\log(2H_n(\eta,x))`$ bounded. With $`\varepsilon=\delta/2`$ the deletion count $`D`$ has $`q D=O(1)`$. Thus the range of available windows includes every integer starting point from zero through $`\gamma S_n`$ for some $`\gamma\in(0,1/2)`$. Using the windows starting at $`3jx`$ gives the same contradiction to the finite-prefix limit. This proves (6). Now $`x\le a_{n+1}`$, and $`H_n(\eta,t)`$ is nondecreasing in $`t`$. So (5) rules out (6). The uniform lower bound from the finite-prefix lemma gives the other inequality for the density, since $`x\le S_n+c`$.

## An example with large jumps

Here is a class of strictly increasing lists covered by (5) outside the [joint growth criterion in the earlier window theorem](https://github.com/1337isnot1337/solved-conjectures/blob/ed2c28a658d3174a084045e8d48168f02759baef/results/erdos-124-powers/window.md). Start at a sufficiently large integer $`j_0`$ with a sufficiently large integer $`b_{j_0}`$. In block $`j`$ take

```math
 (j+r)b_j+e_{j,r}\quad (0\le r\lt j),\qquad 0\le e_{j,r}\le j^2,
```

where the errors are arbitrary integers. Write $`T_j`$ for the total through block $`j`$ and set

```math
 b_{j+1}=\left\lfloor\frac{T_j}{(j+1)\log(j+1)}\right\rfloor .
```

The block has weight at least $`j^2 b_j`$, so $`b_{j+1}\ge 3b_j`$ for all these indices on taking $`j_0`$ large. We may start with $`b_{j_0}>j_0^3`$. This ensures strict increase within and between blocks. Also $`T_{j-1}\sim j b_j\log j`$ by the recursion, so $`T_j\sim 3j^2 b_j/2`$. The first label of block $`j+1`$ is asymptotic to $`T_j/\log j`$, and all labels in that block are $`O(T_j/\log j)`$. These estimates imply bounded overshoot.

Each prefix inside block $`j`$ either has at least half of its mass in the current block or eventually has at least a third in block $`j-1`$, since $`T_{j-2}=o(T_{j-1})`$. Sums from any part of either block have at most $`(2j^2+1)(j^3+1)`$ values, by separating the coefficient of its block scale from the sum of its errors. Taking $`\eta=1/3`$ now gives (5), since every next term in block $`j`$ is $`O(T_{j-1}/\log j)`$ and the same reasoning applies at block boundaries.

At the end of block $`j`$ the next term divided by $`T_j/\log T_j`$ tends to infinity, since $`\log T_j\gg j`$. The sum of squares through that block is bounded by the largest term times $`T_j`$, hence is $`O(j^3b_j^2)`$. The square of the next term exceeds this bound by a factor of order at least $`j/(\log j)^2`$. Both terms in the earlier joint criterion are therefore too small at these cutoffs. The example does not require the errors to share any divisor.

This proves a sufficient condition for the [bounded-gap density question](https://www.impan.pl/shop/publication/transaction/download/product/107061#page=1). Arbitrary increasing lists need not satisfy (5).
