# An almost sure discrepancy rate for all incommensurable self-similar systems

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3491)

[Amir Algom, Problem 4.1](https://arxiv.org/pdf/2504.18192v1#page=13) asks for a rate of equidistribution in [Theorem 1.3](https://arxiv.org/pdf/2504.18192v1#page=4). The estimate below works under exactly its hypotheses. The assumptions on the measures, including positivity of the weights, are on [p. 2 of the survey](https://arxiv.org/pdf/2504.18192v1#page=2).

Let $`\mu`$ be a non-atomic self-similar probability on the real line, so
```math
 \mu=\sum_{i=1}^r w_i(F_i)_*\mu,\qquad F_i(x)=s_i x+t_i,\qquad
 0\lt |s_i|\lt1,\quad w_i>0,\quad\sum_i w_i=1 .
```
Choose any $`0\lt\sigma\le1`$ satisfying $`\mu(I)\le C|I|^\sigma`$ on intervals. The [elementary interval estimate](https://github.com/1337isnot1337/solved-conjectures/blob/cfdddb077ccc3a1998de07198dfe8701cfd302ac/research/effective-self-similar-normality/AVERAGES.md) shows that such a choice is always possible. We say that an integer $`m\ge2`$ satisfies the hypothesis if at least one $`\log |s_i|/\log m`$ is irrational.

For points $`y_n`$ of the $`d`$-dimensional torus, write
```math
 D_N(y)=\sup_J\left|\frac1N\sum_{n=1}^N 1_J(y_n)-|J|\right|,
```
where $`J`$ ranges over axis-parallel half-open boxes in the unit cube. Use fractional parts in each coordinate.

## The result

**Theorem.** If $`m`$ satisfies the hypothesis, then for $`\mu`$-almost every $`x`$,
```math
 D_N\big((m^n x)_{n\ge1}\big)
 \ll_x (\log\log N)^{-\sigma/8}.
 \tag{1}
```
Constants may depend on the fixed data. This includes arbitrary overlaps and simultaneous Liouville approximations among the logarithms.

More generally let $`m_1,\ldots,m_d`$ be distinct integers above one satisfying the hypothesis individually. For each $`j`$ fix a function $`f_j`$ of class $`C^{1,\alpha}`$ on a neighborhood of the support for some $`\alpha>0`$, with derivative nonzero $`\mu`$-almost everywhere. Put
```math
 y_n=(m_1^n f_1(x),\ldots,m_d^n f_d(x))\pmod1 .
```
For $`\mu`$-almost every $`x`$,
```math
 D_N(y)\ll_x Q(N)^{-\sigma/8},
 \qquad Q(N)=\min_{1\le j\le d} Q_{m_j}(N),
 \tag{2}
```
with $`Q_m`$ given by [formula (2) of the exponential sum proof](https://github.com/1337isnot1337/solved-conjectures/blob/cfdddb077ccc3a1998de07198dfe8701cfd302ac/research/effective-self-similar-normality/AVERAGES.md). In particular (1) holds for this joint discrepancy too. The bases need not be multiplicatively independent of one another. The functions and bases are fixed before taking the null set.

**Power saving.** For a given base write $`m=B^v`$ with $`v\ge1`$ integral and $`B\ge2`$ an integer that is not a perfect power. Write $`a_i=-\log_B|s_i|`$. A sufficient condition for a power saving is that for some finite $`D>0`$ and all sufficiently large positive integers $`q`$,
```math
 \max_i\|q a_i\|\ge \exp(-q^D),
 \tag{3}
```
where $`\|\cdot\|`$ denotes distance to the nearest integer. If (3) holds for every base in (2), then for some $`\delta>0`$,
```math
 D_N(y)\ll_x N^{-\delta}.
```
A polynomial lower bound on the left of (3) suffices, but (3) also permits much smaller distances.

## Proof

Order the bases increasingly. Apply the [exponential sum proposition](https://github.com/1337isnot1337/solved-conjectures/blob/cfdddb077ccc3a1998de07198dfe8701cfd302ac/research/effective-self-similar-normality/AVERAGES.md) to every initial segment of the list. For the shorter segments the last function still has a nonzero derivative almost everywhere and the earlier functions are Lipschitz on the compact support. We may take the minimum of the Hölder exponents and one. Intersect the finitely many full-measure sets. Write $`Q=Q(N)`$ and $`H=\lfloor Q^{1/8}\rfloor`$. Given a nonzero integer vector $`h`$ of sup norm at most $`H`$, truncate at its last nonzero entry. The proposition gives
```math
 \left|\frac1N\sum_{n=1}^N \exp(2\pi i\,h\cdot y_n)\right|\le C(x) Q^{-\sigma/6},
```
uniformly in these vectors. The multidimensional Erdős–Turán–Koksma inequality therefore gives
```math
 D_N(y)\ll_d H^{-1}
 + C(x) Q^{-\sigma/6}
 \sum_{\max_j|h_j|\le H}\prod_{j=1}^d\frac1{\max(1,|h_j|)}
 \ll_{d,x} Q^{-1/8}+Q^{-\sigma/6}(1+\log Q)^d .
```
For arbitrary boxes one can use inclusion and exclusion from boxes anchored at the origin. Since $`0\lt\sigma\le1`$, this proves (2). The unconditional bound follows from $`Q_m(N)\gg\log\log N`$. Using the identity function in dimension one gives (1).

For (3) choose $`0\lt\gamma\lt\min(\sigma/1000,1/(4D))`$. For every integer $`1\le q\le N^\gamma`$ we have, for sufficiently large $`N`$,
```math
 \max_i\|q a_i\|\ge q B^{-N^{1/4}} .
```
Indeed (3) suffices for all large $`q`$, and the finitely many other left hand sides are positive by irrationality. Hence $`q_*(N)>N^\gamma`$ in the notation of the proposition. Taking a common $`\gamma`$ over the finitely many bases gives a power saving with $`\delta=\gamma\sigma/8`$.

## Continuous observables

Take $`d=1`$ and the identity change of coordinates. For a continuous function $`f`$ on the circle let $`\omega_f`$ be its modulus of continuity. The same full-measure set works for every such function. For every positive integer $`k`$ we have
```math
 \left|\frac1N\sum_{n=0}^{N-1} f(m^n x)-\int f\,d\lambda\right|
 \le 2\omega_f(1/k)+ k\|f\|_\infty D_N
       +2\|f\|_\infty/N ,
 \tag{4}
```
where $`\lambda`$ is Lebesgue probability and $`D_N`$ is the discrepancy in (1). Replace $`f`$ by its left endpoint values on $`k`$ equal subintervals, then account for changing the first and last sample. Taking $`k=\max(1,\lfloor Q_m(N)^{\sigma/16}\rfloor)`$ gives an explicit rate in the formulation of the problem. For functions of bounded variation the one-dimensional Koksma inequality gives the discrepancy rate itself, times the variation, up to the change of sample endpoints.

Dependence on regularity is unavoidable. In fact for any fixed orbit and any positive sequence $`r_N\to0`$ there is a continuous function for which the error is not $`O(r_N)`$. The difference between a finitely supported empirical probability and Lebesgue probability has norm two as a linear functional on continuous functions with the supremum norm, by mutual singularity. Dividing by $`r_N`$ gives unbounded operator norms, so the assertion follows from the uniform boundedness principle.

## Why the logarithms enter

The [conditional averages proof](https://github.com/1337isnot1337/solved-conjectures/blob/cfdddb077ccc3a1998de07198dfe8701cfd302ac/research/effective-self-similar-normality/AVERAGES.md) permits delays as long as a small power of the observation time. It uses the ordinary walk in the logarithms away from close rational approximations. In the presence of small nonzero errors the [second walk estimate](https://github.com/1337isnot1337/solved-conjectures/blob/56b3abd3f2e09556cf66e13e2dc49c98d17c3e4e/research/effective-self-similar-normality/WALK.md) chooses a delay so that those errors, amplified by the observation frequency, have order one. The [radical comparison](https://github.com/1337isnot1337/solved-conjectures/blob/56b3abd3f2e09556cf66e13e2dc49c98d17c3e4e/research/effective-self-similar-normality/LATTICE.md) treats approximations too accurate even for that delay. The exponential cost there is the reason for the double logarithm in (1). We make no assertion of optimality.
