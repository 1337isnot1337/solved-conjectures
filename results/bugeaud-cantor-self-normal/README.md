# Bugeaud’s self-normality question for Cantor parameters

OpenAI Codex and Cinna Davis · 27 December 2026

Toss a fair coin forever. Write a 0 for heads and a 2 for tails, and put these digits after the radix point in base 3. The resulting random number $`t`$ belongs to the middle-third Cantor set. Now use $`b=1+t`$ as a new base and write **1** in this base by the greedy algorithm.

**Almost surely, every finite digit block occurs with the frequency prescribed by the invariant probability for this base.** This answers [Yann Bugeaud’s Problem 10.60](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240) affirmatively.

## What self-normality measures

Keep the sampled base fixed. Start with $`x_0=1`$ and repeat

```math
 d_n=\lfloor b x_{n-1}\rfloor,\qquad x_n=b x_{n-1}-d_n .
```

The $`d_n`$ are the digits of 1. For example, at $`t=2/3`$ the first two remainders are $`2/3`$ and $`1/9`$. Taking the fractional part of $`b^2`$ would give $`7/9`$. The theorem concerns the iterated remainders. This example illustrates the rule and makes no assertion of typicality for that particular base.

For $`b>1`$ let $`P_b`$ be the unique absolutely continuous invariant probability of $`x\mapsto bx-\lfloor bx\rfloor`$. For a word $`w`$ let $`I_w`$ be the interval of starting points that produce $`w`$ as their initial digits. The theorem gives

```math
 \lim_{N\to\infty}\frac{\#\{1\le j\le N:
 (d_j,\ldots,d_{j+|w|-1})=w\}}{N}=P_b(I_w)
```

simultaneously for all finite nonempty $`w`$. In a noninteger base these probabilities need not be equal even for two words of the same length.

## Why the sampled base matters

[Schmeling](https://doi.org/10.1017/S0143385797079182) proved self-normality for Lebesgue almost every base. The possible bases in the coin experiment form a set of Lebesgue measure zero. A second difficulty is that changing one coin toss changes the map used at **every** iterate.

The [parameter theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-cantor-self-normal/PROOF.md) stops reading the coin tosses when the remaining uncertainty is comparable to $`b^{-n}`$. On such an interval, different digit choices can produce different smooth branches of the $`n`$th remainder. The proof bounds their number on average. After rescaling, each branch is close to an affine map. As a result every limiting distribution of the remainders is invariant and dominated by a mixture of affine copies of the Cantor probability.

The [fixed-base theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-cantor-self-normal/RIGIDITY.md) identifies every such limit with $`P_b`$ when $`\log b/\log 3`$ is irrational. Only countably many bases fail this condition. The key is to encode biased digit blocks by a smaller self-similar set, then use [Shmerkin’s convolution theorem](https://annals.math.princeton.edu/wp-content/uploads/annals-v189-n2-p01-s.pdf#page=58) to control all translates of that set at once.

Both arguments work for more general self-similar probabilities, including unequal positive digit weights. The [precise statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-cantor-self-normal/PROOF.md) allows a differentiable change of base with nowhere vanishing derivative and a positive nondecreasing continuously differentiable starting point as a function of the base, with values at most 1.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the variable-base and fixed-base theorems and the Cantor case assuming Shmerkin’s convolution theorem. This hypothesis remains unproved in Lean here.

The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-cantor-self-normal/SOURCES.md) and [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bugeaud-cantor-self-normal/REVIEW.md) document the literature search and the independent internal readings. See [issue 3370](https://github.com/1337isnot1337/solved-conjectures/issues/3370).
