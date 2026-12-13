# Simultaneous concentration and the limit

**Theorem.** Given $`c>0`$, there exists $`A\subseteq\{1,2,\ldots\}`$ such that the number $`r_A(n)`$ of ordered pairs in $`A^2`$ with sum $`n`$ satisfies

```math
 r_A(n)\sim c\ln n,\qquad r_A(n)\le c\ln n
```

for the limit and eventual bound through **all** integers. The same argument permits the opposite eventual inequality with the same limit.

Use [the construction](setup.md) and [schedule](schedule.md). Choose the rotations satisfying both [the carry estimates](rows.md) and [the distinct point estimate](ranks.md). Then fix the matrices and auxiliary shifts satisfying the interval and distant estimates. This can all be done on a tail by the summable failure bounds. We now choose the Bernoulli variables. For the moment, allow an arbitrary deterministic factor $`\lambda_i\in[1/2,2]`$ multiplying all probabilities at stage $`i`$. The factors will be chosen before sampling. All probabilities are less than one on a tail.

## 1. A matching estimate

Use the graphs from [nearby stages](near.md) with the exceptional upper graph separated, and the union from [intermediate gaps](middle.md). Parallel edges have been merged and loops removed. For each graph write $`I_e`$ for the indicator that both vertices of an edge are selected, $`p_e=\mathbb E I_e`$, $`w_e`$ for its positive integer weight, $`b`$ for an upper bound on weights, $`Z=\sum_e w_e I_e`$ and $`\mu=\mathbb E Z`$. In every case $`\mu=O(j)`$, $`b\le 2^{O(d)}`$, the degree ignoring multiplicities is at most $`2^{h/4}`$ and each vertex probability is at most $`2^{-0.49h}`$ eventually. We use the [matching argument for two-sided bounds](https://github.com/1337isnot1337/solved-conjectures/blob/b761a7693667046d20cca164b7c4ae3227a3a133/research/ruzsa-slow-bases/proof.md), keeping the leading constant in the estimates.

Put $`J=\lceil d\rceil`$. There are at most $`2^{O(j)}`$ nonisolated vertices by counting low residues and indices. A vertex has $`J`$ or more selected neighbors with probability at most $`(2^{h/4}2^{-0.49h})^J`$. The expected number of selected three-vertex paths is at most

```math
 2\mu\,2^{h/4}2^{-0.49h}\le 2^{-0.2h}
```

by extending a selected edge. For a collection of $`J`$ vertex-disjoint paths the probabilities multiply, so the chance of such a selected collection is at most $`2^{-0.2hJ}`$. Both bounds are summable even after paying for all vertices, graphs and $`O(X)`$ targets, since $`hJ/j\to\infty`$. Outside these failures remove a maximal family of vertex-disjoint selected paths on three vertices and all edges meeting their vertices. At most $`3J^2b`$ selected weight is lost. The remaining selected edges form a matching.

For $`\theta>0`$ sum $`\prod_{e\in M}(\exp(\theta w_e)-1)`$ over all selected matchings, including the empty one. By independence on each matching the expectation is at most $`\exp(\sum_e p_e(\exp(\theta w_e)-1))`$, allowing all edge subsets in the deterministic product. A selected matching of weight at least $`u`$ contributes at least $`\exp(\theta u)`$ through its submatchings. By convexity the probability of such a matching is thus at most

```math
 \exp\left(\mu\,\frac{\exp(\theta b)-1}{b}-\theta u\right).
 \tag{1}
```

## 2. Upper bounds

Set $`\delta=d^{-0.02}`$. All losses $`3J^2 b`$ are $`o(\delta j)`$. For the nonexceptional nearby upper graph take $`b=C_0 d^{0.08}`$ and $`\mu\le C_1 j`$ with $`C_1\ge1`$, uniformly over the multipliers. Take $`u=\mu+\delta j`$ and $`\theta b=\delta/(2C_1)`$. Using $`e^v-1\le v+v^2`$ for $`0\le v\le1`$, (1) is at most

```math
 \exp\big(-\Omega(\delta^2 j/b)\big)=\exp\big(-\Omega(j/d^{0.12})\big).
```

The [number of graphs](lists.md) is at most $`\exp(o(j/d^{0.18}))`$. The multipliers are fixed for all targets. This leaves summable failure probabilities.

For the exceptional upper graph, let $`b=2^{C_2 d}`$ with $`C_2`$ sufficiently large. We have $`\mu\le j\exp(-2^{C_3 d})`$ for any fixed $`C_3`$ eventually, including the bounded multipliers. Take $`C_3>C_2+1`$, $`\theta b=2^{C_3 d}/2`$ and $`u=j/d`$. The exponent in (1) divided by $`j`$ tends to negative infinity. For the intermediate union use the same $`b`$ enlarged if needed. Here $`\mu\le 2^{-c_4 T}`$ for some $`c_4>0`$. Take $`\theta b=c_4 T/4`$ and $`u=j/d`$. Again the exponent divided by $`j`$ tends to negative infinity since $`T=(\log j)^4`$ and $`b=(\log j)^{o(1)}`$. Both estimates pay even for the full list of integers $`n\in[X,4X]`$.

## 3. Lower bound

For the nonexceptional nearby lower graph write $`\psi(s)=\mathbb E\exp(-s Z)`$. For edge $`e`$ write $`Z=w_e I_e+N_e+Q_e`$, with $`N_e`$ the weight on other selected edges meeting it. Then

```math
 \mathbb E(N_e\mid I_e=1)\le 2b\,2^{h/4}2^{-0.49h}=o(b).
```

Conditional on $`I_e=1`$ the remaining vertex variables are independent. The decreasing functions $`\exp(-sN_e)`$ and $`\exp(-sQ_e)`$ have nonnegative covariance for $`s\ge0`$, by induction conditioning on independent binary variables. Also $`Q_e`$ is independent of $`I_e`$ and $`\mathbb E\exp(-sQ_e)\ge\psi(s)`$. Applying $`e^{-v}\ge1-v`$ to the edge and its neighbors gives, for $`0\le s\le1/(2b)`$,

```math
 -\psi'(s)=\sum_e w_e\mathbb E(I_e e^{-sZ})
 \ge (1-2s b)\mu\psi(s).
```

Thus $`\psi(s)\le \exp(-s\mu+s^2 b\mu)`$. With $`s b=\delta/(2C_1)`$ for the same uniform mean bound and $`b=C_0d^{0.08}`$, Markov's inequality gives

```math
 \Pr(Z\le\mu-\delta j)\le\exp\big(-\delta^2 j/(4C_1 b)\big).
```

This also pays for the nearby graph list with a summable remainder. No uniform lower bound on the mean is needed at the interval endpoints.

## 4. Restoring the full integral

For $`2^m\le n\lt2^{m+1}`$ the largest stage of a representation is either $`m-1`$ or $`m`$. First use the unmodified probabilities. The sums of the two corresponding nonexceptional upper means, and likewise of the lower means, are

```math
 M_{m-1}(n)+M_m(n)+o(m)=c\ln n+o(m)
 \tag{2}
```

uniformly in this range. Indeed, in (6) of [the nearby estimates](near.md) we have $`\sqrt{g_k g_j}\sim c\ln n/\pi`$ uniformly. The integrals with their two orders exactly partition the integral over $`0\lt x\lt n`$ except for the two tails where the smaller summand is in a stage more than $`T`$ below the larger one or below the starting stage. Their total integral is $`o(1)`$ by the bound $`O(2^{-t/2})`$ per gap, extending the dyadic partition downwards indefinitely. The full integral is

```math
 \int_0^n\frac{dx}{\sqrt{x(n-x)}}=\pi
```

by the substitution $`x=n\sin^2 u`$.

By the first Borel–Cantelli lemma, for any fixed choice of the multipliers, almost surely all estimates of Parts 1–3 hold eventually. Loops, the matching losses, the exceptional and intermediate upper bounds, the distant bound in [the interval estimates](ranks.md), and the deviations from the two graph means together cost at most $`C_5 m d(m)^{-0.02}`$ eventually in either direction, for a deterministic $`C_5`$ independent of the multipliers. Thus for $`\lambda_i\to1`$ both bounds give the desired limit. Only nearby means enter (2), so their change under these multipliers is uniformly $`o(m)`$.

## 5. Choosing the side of approach

Let $`\epsilon_m`$ be the supremum over the $`m`$-th interval of the absolute relative errors of both **unmodified** sums of means in (2), plus $`C_5 m d(m)^{-0.02}/(c m\ln2)`$. Thus $`\epsilon_m\to0`$. Choose $`\beta_i=\min(1/2,4\sup_{m\ge i}\epsilon_m)`$, and before sampling set $`\lambda_i=1-\beta_i`$. These choices depend only on fixed earlier data. For large $`m`$ all nearby edges contributing to the upper means have both stages at most $`m`$, so their means are multiplied by at most $`(1-\beta_m)^2`$. Hence eventually

```math
 \frac{r_A(n)}{c\ln n}\le
 (1-\beta_m)^2(1+\epsilon_m)+\epsilon_m\le1.
```

Using $`1+\beta_i`$ instead and the lower estimates gives the opposite eventual inequality. In each case choose one realization with only finitely many failures. This completes the proof.
