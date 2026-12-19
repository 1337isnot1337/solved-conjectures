# Restricted bases at every fixed order from three on

For fixed $`h\ge3`$ let $`G_h(N)`$ be the least size of $`A\subseteq\{0,\ldots,N\}`$ with $`hA=\{0,\ldots,hN\}`$. The upper endpoint is $`hN`$ here. Define

```math
 B_h^*=\sup\left\{b:\ \mu^{*h}\ge b\,\mathbf1_{[0,h]}\,dx
 \ \text{for a probability measure on }[0,1]\right\}.
```

**Corollary.** We have $`G_h(N)^h/N\to h!/B_h^*`$. Equivalently the maximum full restricted range for $`k`$ elements, divided by $`k^h`$, tends to $`B_h^*/(h-1)!`$. The corresponding order-two theorem was already given by [GPT Astra, Discovery Lab, Section 6, last paragraph](https://github.com/yukari-C-byte/restricted-additive-2-bases/blob/7e6d7095bf8c2e5163e844cbd27347dd651d3528/paper/sections/limits.tex).

First $`B_h^*\gt0`$. Mix the [power density](README.md) equally with its reflection about $`1/2`$. Each component gives a positive lower bound for the convolution on its respective end interval of length one. The mixture also dominates a positive constant on $`(0,1)`$, and the sum density of $`h`$ independent uniform variables is continuous and positive inside $`(0,h)`$. This gives a positive bound on the remaining compact portion.

For the lower bound on $`G_h(N)`$, consider any subsequence where $`G_h(N)^h/N`$ has finite limit. Scaling optimal bases by $`1/N`$ gives compactly supported laws, and the [necessity argument](limit.md) with the Riemann sum through $`hN`$ gives the bound. The proof of sufficiency below gives a finite limsup.

Fix $`0\lt b\lt B_h^*`$ and small $`\eta\gt0`$. The same smoothing, compression and averaging as in [the limiting argument](limit.md) produces a step density supported on $`[0,1]`$ with convolution power at least $`b`$ on $`[\eta,h-\eta]`$. Before averaging the available interval is $`[h\delta/(1+\delta),h/(1+\delta)]`$, which suffices for $`\delta\lt\eta/(2h)`$.

Apply [placement](placement.md) with $`A=h`$, taking the fixed graph with $`M\ge h/\eta`$. In the [lift](lift.md) choose the largest available $`P`$ with $`(M+2)P\le N`$. Translate the points by $`P`$. They now lie in $`[0,(M+1+o(1))P]\subseteq[0,N]`$, and integer sums move up by $`hP`$. Since eventually $`0\le N-(M+2)P\lt P`$, the missing targets in $`[0,hN]`$ lie in at most $`k=O_h(\eta M)`$ blocks of width $`P`$.

## Repair at any height

Suppose $`k\ge1`$. Put $`r=\lceil(kP)^{1/h}\rceil`$ and $`D=r^{h-1}`$. For fixed graph and large $`P`$, $`D\lt N`$. Take the $`h-1`$ small digit sets

```math
 \{r^i d:0\le d\lt r\},\qquad i=0,\ldots,h-2,
```

and also their reflections by $`x\mapsto N-x`$. This costs at most $`2(h-1)r`$ entries and stays in $`[0,N]`$. Write a target as $`\ell N+T`$ with $`0\le\ell\le h-1`$ and $`0\le T\le N`$. Reflect exactly the first $`\ell`$ digit sets. Their sums together with the remaining small digits give every integer in

```math
 \ell N-C+[0,D-1],\qquad C=\sum_{i=0}^{\ell-1}(r-1)r^i .
```

Indeed each reflected digit can be rewritten using the complementary digit $`r-1-d`$. It suffices to add a final summand

```math
 y=\min\{N,D\lfloor(T+C)/D\rfloor\}.
```

If clipping at $`N`$ is used then $`0\le T+C-N\le C\le D-1`$, so the same small digits still work. Within each missing block and each choice of $`\ell`$, at most $`P/D+3`$ distinct values of $`y`$ are needed. Use the union of those choices. The whole repair has cost $`O_h((kP)^{1/h}+k)`$.

The main sets have size at most $`(1+o(1))(h!MP/((1-2\eta)b))^{1/h}`$. Divide by $`N^{1/h}`$, let $`N`$ grow, then let $`\eta`$ go to zero and $`b`$ increase to $`B_h^*`$. This proves the first limit. For the range assertion, let $`N_k`$ be the largest such endpoint parameter with a basis of size exactly $`k`$. For every fixed $`0\lt c\lt B_h^*/h!`$, taking $`N=\lfloor ck^h\rfloor`$ eventually gives $`G_h(N)\le k\le N+1`$, so we may pad the basis to size $`k`$. Conversely $`G_h(N_k)\le k`$. These inequalities give $`hN_k/k^h\to B_h^*/(h-1)!`$, with no monotonicity assumption on $`G_h`$.
