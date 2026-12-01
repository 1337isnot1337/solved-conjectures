# Bounds for edge rules based on block weights

This is a restriction on a dimension-lifting method for Erdős #86. The conjecture concerns arbitrary edge sets.

Partition the $n$ coordinates into $b$ nonempty blocks. An edge set $M$ obeys the block-weight rule if the presence of an edge in direction $i$ in block $B$ is a function of the following data.

- The direction $i$.
- The entire bit string outside $B$.
- The number of ones in the coordinates of $B$ other than $i$.

The functions can differ arbitrarily between directions. In particular, this condition allows direction-specific selectors on an abelian sum of the other bits, provided the sum has a common increment for every bit of each block. It also allows arbitrary context outside the block.

**Proposition.** Let $H$ be any four-cycle-free subgraph of $Q_n$. If $M$ obeys the block-weight rule, then
```math
e(H)\le (n+b)2^{n-2}+3\lvert M\setminus E(H)\rvert+\lvert E(H)\setminus M\rvert.
```
In particular, if $H=M$, its density is at most $1/2+b/(2n)$. For one block the bound is exact for every positive $n$.

## Proof

Fix a block of size $k$ and an outside assignment. This gives one $k$-cube. Write $a_i(t)$ for the indicator that the model retains direction $i$ at weight $t$ of the other $k-1$ bits. Let $S_t$ be the set of directions with $a_i(t)=1$. Set $s_t=\lvert S_t\rvert$ and $r_t=\lvert S_t\cap S_{t+1}\rvert$. If $k=1$, the desired local base bound is one edge. Otherwise Pascal's identity gives the model edge count as
```math
\sum_{t=0}^{k-1}\binom{k-1}{t}s_t
=\sum_{t=0}^{k-2}\binom{k-2}{t}(s_t+s_{t+1}).
```
A square has bottom weight $t$ when the fixed bits outside its two free directions have $t$ ones. At this weight all four of its edges are in $M$ exactly when its two directions lie in $S_t\cap S_{t+1}$. If $H=M$ is four-cycle-free, this forces $r_t\le1$ for every $t$. Since $s_t+s_{t+1}\le k+r_t$, the model then has at most $(k+1)2^{k-2}$ edges.

For the error bound, let $d_t$ count edges in $M\setminus E(H)$ with lower endpoint at weight $t$. Every model square of bottom weight $t$ contains a missing edge. There are $\binom{k-2}{t}\binom{r_t}{2}$ model squares at that weight. A missing edge in layer $t$ or $t+1$ belongs to at most $r_t-1$ of these squares whenever $r_t\ge2$, because its other direction must be chosen from the remaining repeated directions and that choice determines the square. Hence
```math
\binom{k-2}{t}r_t\le 2(d_t+d_{t+1})\qquad(r_t\ge2).
```
It follows that the model has at most $(k+1)2^{k-2}+4\sum_t d_t$ edges. Indeed, use $s_t+s_{t+1}\le k+1$ when $r_t\le1$ and charge the excess in each remaining term to the two layers in the displayed inequality. Each layer is charged at most twice. To recover the edge count of $H$, subtract the missing edges and add those absent from the model. Each cube edge lies in exactly one of the block slices. The sum of the local base terms is $\sum_B 2^{n-\lvert B\rvert}(\lvert B\rvert+1)2^{\lvert B\rvert-2}=(n+b)2^{n-2}$.

For sharpness with one block, retain all edges in one distinguished direction and retain edges in each other direction when the number of ones outside that direction is even. At most one direction is selected at both adjacent weights of any square. The distinguished direction contributes $2^{n-1}$ edges and each other direction contributes $2^{n-2}$.

## Consequence for constructions

If a family of four-cycle-free subgraphs has density at least $1/2+\varepsilon$, every block-weight approximation with $b=o(n)$ differs from the family on at least $(\varepsilon/3-o(1))n2^{n-1}$ edges. In particular, lifting by repeating a fixed list of increments in a finite group with a per-direction selector on the sum of the other bits cannot disprove the conjecture. This remains true if a sublinear number of distinct increments grows with dimension.

The argument uses only squares with both free directions in the same block. For singleton blocks it gives the trivial density bound of one. The missing step for the full conjecture would be a structural theorem forcing a useful approximation, or an alternative inequality for edge rules using individual bits.
