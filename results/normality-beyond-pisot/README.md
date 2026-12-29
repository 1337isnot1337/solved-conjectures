# Pointwise normality in arbitrary real bases

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3422)

Choose a number from the middle-third Cantor set by making independent fair choices between the ternary digits 0 and 2. What distribution does its greedy base-$`3/2`$ orbit follow? The answer is the Rényi–Parry probability, for almost every choice of digits. Here $`3/2`$ is neither an integer nor an algebraic integer, and its logarithm is incommensurable with $`\log 3`$ by prime factorization.

We give two proofs of normality under different general hypotheses, both covering this example. They share three lemmas. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/normality-beyond-pisot/REVIEW.md) describes the independent internal readings. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/normality-beyond-pisot/SOURCES.md) explains which results were known and the limits of the search. These written proofs have no external referee report.

**Lean status:** full. The three main theorems and the three common steps are [formalized in Lean](FORMALIZATION.md) without assumptions. The Lean proof for self-similar measures uses a different disintegration and does not rely on the cited one.

## Meaning of normality

For real $`b>1`$ define $`T_b(x)=bx-\lfloor bx\rfloor`$ and let $`P_b`$ be its unique absolutely continuous invariant probability on $`[0,1)`$. Its density is proportional to
```math
 \sum_{l=0}^\infty b^{-l}\mathbf1_{[0,T_b^l(1))}.
```
Write $`T_b^0(1)=1`$. When $`b`$ is an integer this gives Lebesgue measure.

Our conclusion in each case below is that for each fixed $`C^1`$ diffeomorphism $`f`$ of the line,
```math
 \frac1N\sum_{k=1}^N\delta_{T_b^k f(x)}
 \ \longrightarrow\ P_b
 \quad\text{weakly for }\mu\text{-almost every }x .
```
This means that the frequency in each interval tends to its $`P_b`$-mass. For a noninteger base it matters that the integer part is removed at **each** step. For instance, with $`b=3/2`$ and $`x=4/5`$ the second iterate is $`3/10`$, whereas the fractional part of $`b^2x`$ is $`4/5`$. The null set may depend on $`b`$ and $`f`$.

## Results

1. **Positive entropy.** Suppose $`a,b>1`$ and $`\log a/\log b`$ is irrational. Take any ergodic $`T_a`$-invariant probability $`\mu`$ on $`[0,1)`$ with positive entropy. The [proof for an independent base](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/normality-beyond-pisot/HOST.md) removes the Pisot restriction in [Hochman and Shmerkin, Theorem 1.10](https://arxiv.org/pdf/1302.5792#page=8), and allows $`C^1`$ coordinate changes. It includes [Fishbein, Problem 1.2](https://arxiv.org/pdf/2303.10609#page=2). By ergodic decomposition it suffices that almost every ergodic component has positive entropy. If such a source is also $`T_b`$-invariant, it must be the common Parry probability.
2. **Scenery.** Let $`\mu`$ be a locally finite Borel measure on the line. Suppose that the continuous time averages of the centered, normalized magnifications at almost every point converge to a common nontrivial ergodic distribution. If magnification by the factor $`b`$ acts ergodically on that distribution, the conclusion holds. The [scenery theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/normality-beyond-pisot/PROOF.md) gives the precise definitions and the equivalent spectral condition. This removes the Pisot restriction in [Hochman and Shmerkin, Theorem 1.2](https://arxiv.org/pdf/1302.5792#page=4).
3. **Self-similar measures.** Suppose $`\mu`$ is a non-atomic self-similar probability for a finite system of contracting similarities $`x\mapsto s_i x+t_i`$ with positive weights. It suffices that $`\log|s_i|/\log b`$ be irrational for at least one map. There may be overlaps and both signs of the ratios are allowed. This answers [Algom, Problem 4.2](https://arxiv.org/pdf/2504.18192#page=14). The [application in Section 5](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/normality-beyond-pisot/PROOF.md#5-self-similar-measures) uses [Algom, Baker and Shmerkin’s disintegration and spectral method](https://arxiv.org/pdf/2111.10082#page=12).

The results give no rate, require no decay of Fourier coefficients, and do not address [Algom’s separate Rajchman question](https://arxiv.org/pdf/2504.18192#page=15) when all ratios are commensurable. The positive-entropy hypothesis in the first theorem cannot simply be omitted, as shown by the point mass at zero with $`f`$ the identity.

## Three common steps

* [Greedy cylinders and the distribution of maximal entropy](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/normality-beyond-pisot/GREEDY.md) gives two facts even when the expansion of 1 has arbitrarily long zero strings. The remainder of a uniform point and the length of its cylinder image have a joint limit. An invariant probability of full entropy dimension equals $`P_b`$.
* [Conditional digit tails across discontinuities](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/normality-beyond-pisot/BRANCHES.md) controls the frequency of seeing many cuts at the observation scale. For most observations the first coordinate can be written using one of a bounded number of affine branches, up to a vanishing error. In the limit, conditioning on the intercept still leaves an absolutely continuous law for the other coordinate relative to its digit-tail law.
* [Entropy under resampling with a random slope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/normality-beyond-pisot/PROJECTION.md) replaces the second coordinate conditionally on the intercept. The first coordinate keeps its distribution. A comparison of projected cells forces full entropy dimension if the slope parameter reveals only a sublinear number of bits about the observed cells.

The first theorem gets that information bound from an irrational rotation. The second uses a randomly placed observation grid, then conditions on the evolving law of the digit tail. Neither proof assumes a uniform lower bound on the lengths of normalized greedy cylinders.

OpenAI Codex developed the arguments and wrote the proofs. The classical inputs, including the disintegration underlying the third assertion, remain due to their respective authors.
