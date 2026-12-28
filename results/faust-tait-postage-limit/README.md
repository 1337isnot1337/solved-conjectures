# The postage stamp limit for every fixed order

**Faust–Tait Conjecture 1.5.** Fix $`h\ge2`$. Let $`F_h(N)`$ be the minimum number of integers needed so that each $`1,\ldots,N`$ is a sum of at most $`h`$ of them, with repetition allowed. Do the liminf and limsup of $`F_h(N)^h/N`$ agree?

[Faust and Tait, v1, pp. 2, 3 and 5](https://arxiv.org/pdf/2507.23627v1#page=5) take the ambient group to be $`\mathbb Z`$. Write $`F_h^+(N)`$ for the classical version with nonnegative denominations. The [preprint was withdrawn](https://arxiv.org/abs/2507.23627) for a gap in the lower-bound proof. We take the question from that version and use none of its estimates. See also [Nathanson, Sections 3, 4 and 8](https://arxiv.org/abs/2605.26425) for the classical range functions and the distinction between the two settings.

The [Lean proof](../../lean/Conjectures/PostageMain.lean) establishes convergence for every fixed order at least two in both conventions. It starts from a finite basis and transfers it to larger ranges. The identities for the constants and the restricted version below use the written argument.

**Later use in cyclic groups.** [Xingde Jia and Jian Shen, Theorem 2](https://arxiv.org/pdf/2612.35261v1#page=2) prove that the smallest size of a basis of fixed order $`d\ge2`$ for the cyclic group of order $`N`$ is asymptotic to $`(d!N)^{1/d}`$. They explain how they adapt the sparse differences, the two levels of labels and the replacement of vertices by sets of integers. Their [references 2 and 3](https://arxiv.org/pdf/2612.35261v1#page=22) cite both the [discussion of Green’s Problem 33](https://github.com/1337isnot1337/solved-conjectures/issues/1556#issuecomment-7639060704) and the interval construction here.

## The theorem

For $`S=[0,1]`$ or $`\mathbb R`$, define

```math
 B_h(S)=\sup\left\{
 b:\ \mu^{*h}\ge b\,\mathbf1_{[0,1]}\,dx,\quad
 \mu\ \text{a compactly supported probability measure on }S
 \right\}.
```

The inequality is domination of measures and permits atoms. The convolution power is the distribution of the sum of $`h`$ independent random variables with law $`\mu`$.

**The answer is yes in both conventions.** More precisely,

```math
 \lim_{N\to\infty}\frac{F_h(N)^h}{N}
   =\frac{h!}{B_h(\mathbb R)},\qquad
 \lim_{N\to\infty}\frac{F_h^+(N)^h}{N}
   =\frac{h!}{B_h([0,1])}.
```

For either support the coefficient lies between $`h!`$ and $`h!/\Gamma(1+1/h)^h`$. In particular

```math
 \lim_{h\to\infty}\lim_{N\to\infty}
 \frac{F_h(N)}{hN^{1/h}}
 =
 \lim_{h\to\infty}\lim_{N\to\infty}
 \frac{F_h^+(N)}{hN^{1/h}}=\frac1e .
```

The inner limit fixes the order. We assert no uniformity in the order as a function of the range. The formulas do not assume that the two continuous optima are equal. The nonnegative case at order two is the [two-stamp result](https://github.com/1337isnot1337/solved-conjectures/tree/25a329bbc126b2b5b9ad210ad30cc033fa3ab6f4/research/rohrbach-finite-bases) and is included in the general proof for clarity.

The [restricted version](restricted.md) for orders at least three extends the [known two-stamp limit](https://github.com/yukari-C-byte/restricted-additive-2-bases/blob/7e6d7095bf8c2e5163e844cbd27347dd651d3528/paper/sections/limits.tex). It covers the full interval up to the largest possible sum. There are [finite brackets](brackets.md) for the two constants above, including a finite search procedure when the allowed locations are unbounded. See [the proof audit](REVIEW.md) for attribution, related results and computational checks.

## Proof guide

The obstruction is the mass required to represent the targets. The difficult direction converts any feasible distribution to an integer basis covering **every** target, with asymptotically no extra cost. All parameters except the final scale are held fixed during this last conversion.

1. [Almost unique sums with sparse signed sums](signed.md). For every finite number of labels we encode digits so that almost every positive sum on any $`h`$ distinct labels is uniquely represented in that product. Any choice of both signs has a sparse image. Interpolation with integral coefficients controls carries, including an initially unknown incoming carry.
2. [Sparse simultaneous differences](joint.md). For three or more groups of summands an extra block makes their simultaneous differences lose a dimension while retaining injectivity of positive sums. This uses disjoint labels across the groups.
3. [Placement](placement.md). We give each vertex an auxiliary label from a first digit. With a small deletion, edges with nearby sums use disjoint auxiliary labels. This is what permits the previous step to apply when a fixed edge's vertices are distributed over several other edges. We obtain a hypergraph with a prescribed number of representations for almost every central sum.
4. [Exact integer lift](lift.md). One residue selects a slot. Another $`h-1`$ residues determine which of $`h`$ possible coarse sums is needed. A shift in a lattice then corrects the last carry exactly.
5. [The limiting argument](limit.md). A small shared set of lower digits repairs the exceptional intervals. Smoothing in the converse handles even integer bases with arbitrarily large cancellations.

These arguments give the two limit identities. Here are the deductions concerning the size of the constants.

## Factorial scale and the withdrawn estimate

Trivially $`B_h(S)\le1`$. For a bound in the other direction, use the probability density $`f(x)=x^{1/h-1}/h`$ on $`0\lt x\lt1`$. For $`0\lt y\lt1`$, convolution never needs a summand above one. Repeated use of [Euler's beta integral](https://dlmf.nist.gov/5.12.E1) gives

```math
 f^{*j}(y)=\frac{\Gamma(1+1/h)^j}{\Gamma(j/h)}y^{j/h-1}
 \qquad(1\le j\le h).
```

Thus $`B_h(S)\ge\Gamma(1+1/h)^h`$. This continuous test is also recorded in [Eriksson, Theorem 4, v2](https://airr.science/papers/ARR-2026-643KK6P9W68AEBEB/). The passage to a discrete basis is essential for the upper estimate on $`F_h`$. Taking $`h`$-th roots and applying Stirling's formula proves the iterated limit.

In fact, writing $`\gamma`$ for Euler's constant, [the logarithmic derivative of the gamma function at one](https://dlmf.nist.gov/5.4.E12) gives

```math
 \lim_{h\to\infty}\Gamma(1+1/h)^{-h}=e^\gamma
 \lt \tfrac12\sqrt{2\pi e}.
```

For instance $`\gamma\lt0.6`$ gives $`e^\gamma\lt2`$, whereas $`\pi e\gt8`$. Hence the large-order lower estimate with coefficient arbitrarily close to $`\sqrt{2\pi e}/2`$ times $`h!`$ in the withdrawn v1 cannot hold. The discrepancy follows from the discrete upper construction, independently of the reason given for withdrawing that manuscript.

## Status

Written proof developed with OpenAI Codex under the direction of Cinna Davis. The work is tracked in [issue 1642](https://github.com/1337isnot1337/solved-conjectures/issues/1642). The [formal proof of Conjecture 1.5](../../docs/verification/shared-lean-20261218.md#postagemain) passed the Lean axiom audit and kernel replay. There has been no independent mathematical review.
