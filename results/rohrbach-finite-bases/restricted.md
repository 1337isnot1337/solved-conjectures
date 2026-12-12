# Restricted bases

A restricted additive 2-basis of range $`2n`$ is a set $`A\subseteq\{0,\ldots,n\}`$ with $`A+A=\{0,\ldots,2n\}`$. See [Kohonen, Section 1](https://arxiv.org/abs/1403.5945) for the definition. Here we count all elements including zero. Write $`g_*(n)`$ for the minimum cardinality, and $`n_*(k)`$ for the greatest range attainable with exactly $`k`$ elements.

**Corollary.** Define

```math
 b_*=\max\left\{b:\ \mu*\mu\ge b\,\mathbf1_{[0,2]}\,dx
 \ \text{for a probability measure }\mu\text{ on }[0,1]\right\}.
```

Then

```math
 \lim_{n\to\infty}\frac{g_*(n)^2}{n}=\frac{2}{b_*},
 \qquad
 \lim_{k\to\infty}\frac{n_*(k)}{k^2}=b_*\ge\frac{\pi}{8}.
```

To see the explicit lower bound, use the symmetric probability density

```math
 f(x)=\frac{1}{\sqrt{8\min(x,1-x)}}\qquad(0\lt x\lt1).
```

For $`0\lt y\le1`$ one can bound both factors in the convolution from below using $`1/\sqrt{8x}`$, which gives $`\pi/8`$. Symmetry gives the bound on the other half. No symmetry of the discrete basis is required or asserted.

## Proof of the limiting formula

As in the [unrestricted proof](README.md), the maximum exists by compactness. A basis for the lower half and its reflection about $`n/2`$ give $`g_*(n)=O(\sqrt n)`$. For optimal bases scale by $`1/n`$. The ordered-pair argument over the whole interval $`[0,2]`$, with at most $`g_*(n)`$ diagonal exceptions, gives $`\liminf g_*(n)^2/n\ge2/b_*`$.

For the other direction, take $`0\lt\eta\lt1/10`$. Apply the same smoothing and compression to a maximizing law. The convolution after adding the noises and before compression dominates at level $`b_*`$ on $`[2\eta,2]`$. After compression it dominates at level $`(1+\eta)b_*`$ on $`[2\eta/(1+\eta),2/(1+\eta)]`$. Thus equal-cell averaging gives a step density with self-convolution at least $`b_*`$ on $`[2\eta,2-2\eta]`$.

Run the [graph argument](graph.md) with $`\beta`$ replaced by $`b_*`$ and with central sums defined by

```math
 2\eta\le(s+1)/M\le 2-2\eta.
```

The mean, variance and deletion estimates hold verbatim. There are now at most $`2M`$ terms in the expected deficit bound, so we can still make the number of deficient central sums at most $`\eta M`$. Among the integers $`0\le m\lt 2M`$, the two extreme intervals lose at most $`4\eta M+3`$ indices, the deficient central sums at most $`2\eta M`$, and the bucket boundaries at most $`2M/B+1`$. At most $`10\eta M`$ indices are therefore exceptional for large $`M`$. We retain $`|V|/\sqrt{Mg}\le\sqrt{2/((1-2\eta)b_*)}`$.

Fix this graph with $`M\ge10/\eta`$. Use the [covering lemma](cover.md) and take the largest available $`P`$ with $`(M+2)P\le n`$. Eventually $`0\le n-(M+2)P\lt P`$. Translating all points by $`P`$ puts them between zero and $`(M+1+o(1))P\le n`$. Their sums cover every required target except possibly in at most $`10\eta M+10`$ blocks of length $`P`$, accounting for the shift by two blocks and both ends of the target interval.

Repair missing targets at or below $`n`$ by the same shared remainder set as in the unrestricted proof, discarding repair summands above $`n`$. For targets $`S\gt n`$ apply that repair to $`2n-S`$ and reflect the resulting summands by $`x\mapsto n-x`$. A reflected interval of at most $`P`$ consecutive integers intersects at most two aligned blocks. Thus each repair needs at most $`2(10\eta M+10)`$ blocks. Both repairs together have size $`O(\sqrt{\eta M P})+O(M)`$ with absolute constants.

Divide by $`\sqrt n`$, let $`n`$ grow and then let $`\eta`$ decrease to zero. This proves the first formula. For the inverse formula, fix $`0\lt\delta\lt b_*/2`$ and take $`n=\lfloor(b_*/2-\delta)k^2\rfloor`$. For large $`k`$ the first formula gives $`g_*(n)\le k`$ and there is room to pad the basis to size $`k`$ inside $`[0,n]`$. Conversely, $`g_*(n_*(k)/2)\le k`$. These bounds give the second formula as $`\delta`$ decreases to zero, without any monotonicity assumption on $`g_*`$.
