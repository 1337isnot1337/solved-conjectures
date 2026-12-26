# The diagonal Ramsey limit and two graph covering problems

[Issue 2460](https://github.com/1337isnot1337/solved-conjectures/issues/2460) · [ProofAtlas rank 343](https://www.proofatlas.ai/open-problems/#problem-existence-of-the-diagonal-ramsey-growth-constant) · [Proof and estimates](proof.md) · [Sources and checks](audit.md)

**Partial result, 14 December 2026.** Erdős asks in [equation (4), printed p. 10](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2) whether $`R(k,k)^{1/k}`$ converges. This is the existence part of [Erdős 77](https://www.erdosproblems.com/77). The value is a separate question. Convergence remains open in this work.

For a graph $G$ write $`\alpha,\omega,\chi`$ for its independence, clique and chromatic numbers. Let $Z(n)$ be the largest cochromatic number of an $n$-vertex graph, where each part of a cochromatic partition may be a clique or an independent set. Let $f(n)$ be the largest $`\chi/\omega`$ on the same graphs, as in [Erdős 627](https://www.erdosproblems.com/627). Use base-two logarithms for the covering results below.

## Samples from a fixed graphon

**26 December 2026.** For every fixed graphon, the larger of the clique and independence numbers divided by the natural logarithm of the sample size converges almost surely. The limit can be infinite. The constant half graphon uniquely minimizes it up to null sets. This holds even though the clique number alone can oscillate on the same scale. The unrestricted Ramsey question remains open.

The [sampling theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling.md) gives the formula and its sharp bound in terms of the largest edge probability of either color. The [one-color analysis](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/clique-thresholds.md) determines both logarithmic limits. The [finite comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/spread.md) controls the median sample size for finding a clique. These three notes use natural logarithms. See the [comparison with prior work and review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sampling-sources.md).

**Clique medians and spread.** OpenAI Codex and Cinna Davis, 26 December 2026

The sharp lower bound for the median sample size is $`m_t\ge(2-\sqrt2)\beta_t`$. Finite equality occurs exactly at $`t=m_t=2`$ when an edge means that at least one label lies in a set of measure $`1-1/\sqrt2`$, up to null sets. The proof gives a linear stability estimate and a uniform gap for three or more draws. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sharp-spread.md>.

For one fixed zero-one graphon, $`m_t/\beta_t=\log t-\log(\log 2)+o(1)`$ along all integer orders, with natural logarithms and a Gumbel limit. The companion note also gives finite sample bounds for varying kernels and orders, and continuity of $`1/\beta_t`$ in cut distance for fixed $`t`$. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/spread-examples.md>. Erdős 77 remains open.

## Growing samples under cut convergence

**26 December 2026. OpenAI Codex and Cinna Davis.** For every fixed graphon, ordinary cut distance $`o((\log m)^2/m^2)`$ preserves the limit in probability of the homogeneous number divided by $`\log m`$. This holds for independent samples from changing graphons and for uniform induced subgraphs of deterministic hosts. For each positive multiple of that scale, there is a fixed two-part target at which the corresponding budget permits failure. If no common countable partition keeps both colors uniformly positive within parts, cut convergence alone gives divergence in probability.

At cut error at most $`m^{-2+o(1)}`$, each admissible color retains its lower bound at a fixed strict coefficient gap after deletion of any sufficiently small positive fraction of the vertices, except with exponentially small probability. For every fixed $`0<a<2/\log 2`$ the probability of a homogeneous number below $`a\log m`$ has $`m`$th root tending to zero.

The [upper bound and probability estimates](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-sharp.md) and the [lower bound and two-sided theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-lower.md) have separate written AI reviews, including the sampling laws and boundary examples. They give no cut rate for arbitrary Ramsey extremizers. Erdős 77 remains open.

**Earlier bounds.** A uniform induced $`m`$-subgraph of an $`N`$-vertex coloring, $`m\to\infty`$ and $`m\le N`$, has the fixed-graphon limit for its homogeneous number divided by $`\log m`$ in probability if the ordinary cut distance to the fixed target is at most $`m^{-4+o(1)}`$. The same holds for independent samples from changing graphons. When the two colors have no common countable partition keeping both probabilities uniformly positive within parts, cut convergence alone gives divergence in probability.

For the upper tail alone, $`m^{-5/2+o(1)}`$ suffices for any fixed target and $`o((\log m)^2/m^2)`$ for a fixed finite-step target. Planted cliques show the latter order is sharp even for constant targets. These estimates give no cut rate for arbitrary Ramsey extremizers.

The transfer theorem and lower bound are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer.md>. The upper bounds and boundary examples are at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-upper.md>. For sources and comparisons see <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-sources.md>.

**Checks.** Separate written AI reviews covered the clique median inequality and its equality cases, the fixed example and the cut comparisons. For the transfer theorem the reviews checked the rectangle construction, collisions in finite hosts, the fractional moment estimate and the weighted upper bounds. The deterministic host argument samples distinct vertices. The likelihood ratio for clique spread is bounded on the original sampling space before the edge probabilities are integrated out. No Lean verification or external peer review is claimed.

## Results

Write $r(k)$ for the largest order of a graph with $`\max(\alpha,\omega)\le k`$, and $q(k)$ for the largest order with $`\alpha\omega\le k^2`$. Thus $`r(k)=R(k+1,k+1)-1`$. Define

```math
A(n)=\frac{Z(n)\log n}{n},\qquad
B(n)=(\log n)\sqrt{\frac{f(n)}{n}}.
```

1. The lower and upper limits of $A(n)$ are exactly those of $`\log r(k)/k`$. For $B(n)$ they are exactly those of $`\log q(k)/k`$. In particular the cochromatic limit is equivalent to the diagonal limit, with no comparison hypothesis. The product formula gives an exact lower limit for the normalized chromatic ratio, complementing [Araujo, Filipe and Miyazaki, Theorems 2.1–2.2](https://arxiv.org/pdf/2512.16062#page=3).
2. The [area identity](proof.md#the-area-identity) measures the gap between the Ramsey problems by integrating the gap between the covering problems. The error is uniform in the upper endpoint. For example,

```math
\sum_{k\ge 1}\frac{\log(q(k)/r(k))}{k^2}<\infty
\quad\Longleftrightarrow\quad
\sum_{n\ge 2}\frac{|B(n)-A(n)|}{n\log n}<\infty .
```

3. The following three conditions are equivalent.

   * $`\log(q(k)/r(k))=o(k)`$.
   * For each $`\delta>0`$ the orders where $`|A(n)-B(n)|>\delta`$ have logarithmic density zero.
   * There are increasing orders $`n_i\to\infty`$ with $`\log n_{i+1}/\log n_i\to1`$ and graphs $G_i$ of those orders with

```math
\frac{\chi(G_i)}{\omega(G_i)}=(1-o(1)) f(n_i),
\qquad
\frac{\chi(G_i)\omega(G_i)}{n_i}=1+o(1).
```

The second relation says that in an optimal colouring the average class size is asymptotic to the clique number. Under any of these conditions the two existence questions are equivalent, and the limit in problem 627 is the square of the base-two logarithm of the diagonal growth constant. The conditions allow subexponential losses and require no comparison of individual finite Ramsey numbers.

**Remaining obstacle.** We have neither proved the existence of the balanced near-optimizers above nor established convergence for either covering statistic. Even a proof of the comparison alone would still leave a convergence problem. A failure of comparison would force whole intervals of graph orders, of the form $`[N,N^{1+c}]`$ for fixed $c>0$, on which every sufficiently near-optimal chromatic ratio has class size separated from clique size. The proof gives this obstruction without a regularity assumption on the inverse Ramsey functions.

## Stability and a one-sided test

The [stability theorem](stability.md) applies unconditionally to any graph sequence attaining the upper limit of $B$. Removing $o(n)$ vertices leaves a graph in which every induced subgraph of order $`n^{1-o(1)}`$ has independence number asymptotic to the original average class size and clique number asymptotic to the original clique number. The complements of all these induced graphs also attain the upper limit.

Let $L$ be the lower diagonal exponent and $m,M$ the lower and upper limits of $B$. For $`-1\lt p\lt1`$ put

```math
M_p=\limsup_{n\to\infty}(\log n)\max_{|G|=n}
\frac{(\chi(G)/n)^{(1+p)/2}}{\omega(G)^{(1-p)/2}}.
```

Then $`M_0=M`$, $`\ln M_p`$ is even and convex, and $`L\ge m(m/M_p)^{1/p}`$ for positive $p$. Thus if the normalized ratio in problem 627 converges but the diagonal exponent fails to converge, the right derivative of $`\ln M_p`$ at zero is at least $`\ln(M/L)>0`$. The [last section](stability.md#two-opposite-choices-at-the-same-order) gives intervals in which near-optimal graphs occur on both sides of balance but none close to balance. Differentiability at zero and convergence in problem 627 are both unproved here.

The [diagonal characterization](stability.md#a-characterization-at-the-diagonal-upper-exponent) also runs in reverse. A sequence attains the upper cochromatic exponent $D$ exactly when removal of $o(n)$ vertices suffices to leave both homogeneous numbers at most $`(1+o(1))(\log n)/D`$. The diagonal and product upper exponents coincide exactly when some sequence attaining the upper product exponent through $b_0$ is balanced. In contrast to the criterion for the full comparison, these orders need not have consecutive logarithms of ratio tending to one.
