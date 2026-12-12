# A schedule of quadratic length

Here is a word in which two copies of a letter must have enough larger letters between them. All constants are independent of the requested length. Fix the same sufficiently large integer $M$ as in the [path sum](summation.md) and use
```math
 k_i=(Mi)^4,\qquad S_i=\sum_{j=1}^i k_j,\qquad
 b_i=k_i-(Mi)^3,\qquad D_i=S_i+(Mi)^3.
```
We prove that on letters $1,\ldots,H$ one can build a word of length $\Theta(S_H^2)$ in which between consecutive copies of $i$ the sum of $b_j$ over occurrences of $j>i$ is at least $D_i$.

Starting with an empty word, insert letters in order $H,H-1,\ldots,1$. Insert an $i$ at the front. Scan the previous word, accumulating the weights $b_j$ of the old letters. Whenever the total reaches or exceeds $D_i$, insert another $i$ there and reset the total to zero. This enforces the required separation without changing any earlier higher-letter count.

## Local length bound

The upper bound applies to **any** word with the separation property over $1,\ldots,H$ and hence to every contiguous subword. Write $n_i$ for the number of copies of $i$ and $W_i=\sum_{j\ge i} k_j n_j$, with $W_{H+1}=0$. Then
```math
 n_i\le1+W_{i+1}/S_i,\qquad
 S_{i-1}W_i \le S_{i-1}k_i+S_iW_{i+1}.
```
Indeed the gaps of a given letter are disjoint, and $S_{i-1}(1+k_i/S_i)\le S_i$. Summing gives $S_{i-1}W_i\le S_H^2$ for $i\ge2$. In particular $W_1\le k_1+2S_H^2/k_1\le2S_H^2$ for $M\ge2$. Length is at most $W_1$.

## Controlling overshoots

In the construction the gaps may overshoot their required weights. To estimate the loss, clip each old weight at $C_i=k_i\sqrt i$ for this analysis only. Every complete gap then has clipped weight at most $D_i+C_i$, since before its final letter its original total was below $D_i$. The trailing incomplete gap also satisfies this upper bound. Hence
```math
 n_i\ge\frac{\sum_{j>i} n_j\min(b_j,C_i)}{D_i+C_i}.
```
For $j>i$, $b_j/k_j\ge1-1/(Mi)$. Clipping affects only letters with $k_j>C_i$, or $j>i^{9/8}$. By the local bound the total original $k$-weight of those letters is at most
```math
 S_H^2/S_{\lfloor i^{9/8}\rfloor}
 = O\!\left( i^{-5/8} S_H^2/S_i\right)
```
when the index is in range, and zero otherwise. We used $S_i=\Theta(M^4 i^5)$. Also $D_i+C_i=S_i(1+O(i^{-1/2}))$. Thus
```math
 n_i \ge \frac{W_{i+1}}{S_i}-O\!\left(i^{-1/2}S_H^2/S_i^2\right).
```

Let $z_i=S_{i-1}W_i/S_H^2$ for $i\ge2$. The last inequality implies
```math
 z_i\ge z_{i+1}-O(i^{-3/2}).
```
In detail, substituting into $W_i=W_{i+1}+k_i n_i$ gives the multiplier
$S_{i-1}(1+k_i/S_i)/S_i=1-(k_i/S_i)^2$ on $z_{i+1}\le1$, and the normalized error is $O(i^{-1/2}k_i/S_i)$. Here $k_i/S_i=O(1/i)$.

At $m=\lceil H/2\rceil$, $W_m\ge S_H-S_{m-1}$ since every letter appears at least once, so $z_m$ is bounded below by an absolute positive constant for large $H$. Choose a fixed $i_0$ large enough that the tail of the summable errors leaves half this lower bound at $z_{i_0+1}$, and that the error in the displayed lower bound on $n_{i_0}$ costs at most another half. Then $n_{i_0}=\Omega(S_H^2)$, with a constant depending only on the fixed choices. This proves the length estimate.

For a requested $T$, double $H$ from one until the constructed word has length at least $T$ and use the first $T$ positions. Since $S_{2H}/S_H$ is bounded, the resulting $s=S_H$ is $O(\sqrt T)$. Every operation in the construction uses integer arithmetic of polynomial cost in $T$. The clipping is only in the proof.
