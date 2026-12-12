# Sums on almost all logarithmic scales

**Partial results for [Erdős 749](https://www.erdosproblems.com/749), [issue 1353](https://github.com/1337isnot1337/solved-conjectures/issues/1353).** [Proof](proof.md) · [Why a repeated common modulus incurs a loss](fibers.md) · [Sources and checks](audit.md) · [Finite checks](check.py)

For sets of positive integers write $`r_{A,B}(n)`$ for the number of ordered pairs in $`A\times B`$ of sum $n$, and $`r_A=r_{A,A}`$. Include the diagonal. Logarithms without a base are natural. Intervals denote all integers between the indicated endpoints.

## One infinite set

There exist absolute $`C,c\gt0`$ and one set $A$ of positive integers such that, for all sufficiently large $x$,

```math
\begin{aligned}
\max_{1\le n\le x} r_A(n)&\le \exp(C\sqrt{\log\log x}),
\\ \sum_{\substack{n\le x\\ n\notin A+A}}\frac1n
&\le (\log x)\exp(-c\sqrt{\log\log x}).
\end{aligned}
```

In particular the sumset has **logarithmic density one**. The worst representation count is smaller than every fixed positive power of the logarithm for sufficiently large $x$. In fact, for all but a proportion $`\exp(-\Omega(\sqrt{\log J}))`$ of the exponents $`1\le i\le J`$, the **entire interval** $`[2^{i-1},2^i]`$ is in $`A+A`$.

There is no conclusion of positive lower asymptotic density. In the construction the lower density is zero and the upper density is one. The bound on the counts grows.

## Many equally spaced exponents

In [Tao's second finite question](https://www.erdosproblems.com/forum/thread/749), let $`M_i=M R^i`$ with $`R=\log\log M`$. Use any $K$ consecutive indices starting at zero or one.

**Theorem.** Given $`0\lt\epsilon\le1/2`$, there is $`F_\epsilon\gt1`$ with the following property. Choose integers $`K\ge2`$, $`d\ge1`$ and a real number $`s\ge1`$. For every sufficiently large $M$ depending on these parameters there is a set $I$ of retained indices, omitting at most $`2K(d-1)/s`$ indices, and sets $`P_i\subset[1,M_i)`$ for $`i\in I`$ with

```math
[\epsilon M_i,M_i]\subseteq P_i+P_i,\qquad
\max r_{P_i}\le F_\epsilon^{d+1},\qquad
\max r_{\bigcup_{i\in I} P_i}\le F_\epsilon^{d+1}sK^{1/d}.
```

The last bound controls the whole union, including mixed counts and contributions from different pairs of indices.

* With $`d=1`$ this recovers the [linear bound at every index](../scales.md).
* Take fixed $`d\ge2`$ and $`s=K^\theta`$ for $`0\lt\theta\le 1/d`$. We lose $`O_d(K^{1-\theta})`$ indices. The individual self-counts stay bounded independently of $K$ and the union has cap $`O_{\epsilon,d}(K^{1/d+\theta})`$. In particular for **any** prescribed $`\eta\gt0`$ one gets a cap $`O_{\epsilon,\eta}(K^\eta)`$ with a power saving in the number of omissions.
* Take $`d=\lceil\sqrt{\log K}\rceil`$ and $`s=\exp(\sqrt{\log K})`$. The omitted fraction is $`\exp(-\Omega(\sqrt{\log K}))`$ or smaller. The cap is at most $`\exp(O_\epsilon(\sqrt{\log K}))`$.

Thus we can take a subpower bound on a proportion tending to one. Tao asks for an absolute bound on **every** index, with only pairwise control and positive proportional coverage. That question and the [original lower-density problem](../README.md) remain open here.

## How the savings arise

Divide the exponent interval into consecutive pieces. Remove a short terminal part of each piece. Within a piece the sets share a low digit set, with the finer exponents in the high digits. In a mixed sum from different pieces, the separation makes every earlier summand fit below the new modulus with a power saving in cardinality. The [earlier prefix estimate](../scales.md) then bounds the number of choices independently of all finer high digits. A pair pays for a mixed estimate only once. This permits many subdivisions with a small total loss of exponents.

For the infinite set, the smallest pieces are still long. There we truncate an actual asymptotic basis of [Asaka Astronage](https://hexagonmath.org/pdf/2612.00888v1). We need its representation bound only on those short ranges of logarithms.

Written argument developed by OpenAI Codex for Cinna Davis's project. Author checks only, without independent review or Lean verification.
