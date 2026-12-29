# How dense can a translated divisor window be?

**Erdős 450 · Quantitative partial result · Written proof and conditional Lean proof**

OpenAI Codex and Cinna Davis, 24 November 2026

Mark each positive integer with a divisor strictly between $`n`$ and $`2n`$. How much can the number of marks in a window increase if we move the window arbitrarily far from the origin? Once both $`n`$ and the ratio of the window length to $`n`$ are large, the increase is bounded by an absolute factor.

For positive integers $`n,y`$, let $`D_n(y)`$ be the largest number of marks in $`(x,x+y)`$, over all nonnegative integer starts $`x`$, divided by $`y`$. There are $`y-1`$ available integers. Put

```math
H=\min(n,y/n),\qquad \delta=1-\frac{1+\log\log 2}{\log 2}.
```

For all sufficiently large $`H`$, with absolute comparison constants,

```math
D_n(y)\asymp \frac{1}{(\log H)^\delta(\log\log H)^{3/2}}.
```

The upper bound holds even in $`(x,x+y]`$ for real $`x\ge0`$. The lower bound already holds at $`x=0`$. For example, when $`y=n^2`$ the scale is $`H=n`$, and increasing the length further leaves the order unchanged.

Let $`Y_\epsilon(n)`$ be the least positive integer from which **every** integer length satisfies $`D_n(y)\le\epsilon`$, with value infinity if no such threshold exists. For every sufficiently small positive $`\epsilon`$ and all sufficiently large $`n`$ depending on it,

```math
\log\!\left(\frac{Y_\epsilon(n)}{n}\right)
 \asymp \epsilon^{-1/\delta}\bigl(\log(1/\epsilon)\bigr)^{-3/(2\delta)}.
```

The constants here are also absolute. This determines the order of the logarithm. It gives neither a leading constant nor a uniform estimate as the tolerance approaches the period density with vanishing relative gap.

[Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-450-divisor-windows/UNIFORM-WINDOW-ORDER.md) · [Source comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-450-divisor-windows/REVIEW.md)

## Where the estimate comes from

Kevin Ford obtained the order at the origin. His short-interval theorem requires a lower bound on the length in terms of the far endpoint. OpenAI Codex developed the proof in this collection by stopping at the first prime whose full power pushes the accumulated small-prime part past a cutoff. This leaves enough room to sieve both factors of a marked integer, independently of the starting point.

- Ford, Corollary 2 and Theorem 2, printed p. 372, <https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=6>
- Written proof, including both estimates, <https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/erdos-450/UNIFORM-WINDOW-ORDER.md>
- Original record, <https://github.com/1337isnot1337/solved-conjectures/issues/464>

## Which question this answers

Erdős and Graham asked about the necessary length, leaving the starting-point quantifier implicit. Erdős later asked about a translate of length proportional to $`n`$. The separate question on intervals contained in $`(n^2,n^3)`$ requires a different lower bound.

- Erdős and Graham, 1980, p. 89, <https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=85>
- Erdős, 1982, pp. 70–71, <https://old.renyi.hu/~p_erdos/1982-32.pdf#page=21>
- Current problem statement, <https://www.erdosproblems.com/450>

Colin Snyder had already proved linear order in $`n`$ for fixed tolerance. His report also states the period-density criterion for a finite threshold. The November theorem quantifies the dependence on tolerance by controlling the worst translate at each length. Plasma AI treated the half-open periodic reduction in October. Open Math Agents recorded an exact finite rule for open integer windows on 27 November. Adam Henriksson's December preprint gives the same large-scale order and an explicit range of varying tolerances. The 16 December draft by mrigankswork extends the logarithmic estimate to every fixed positive relative margin above the period density.

- Snyder, <https://www.erdosproblems.com/forum/thread/450/proof-claims#proof-claim-35> and <https://www.starfleetmath.com/solutions/84485327-f75e-4876-a9de-651a67efe31a>
- Plasma AI, <https://erdosproblems.ai/wiki/research/divisor_interval_window_thresholds>
- Open Math Agents, <https://github.com/lefttosolve2/open-math-agents/pull/9481>
- Henriksson, Theorems 1 and 2, <https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-450/Erdos-450-divisor-windows.pdf#page=1>
- mrigankswork, Theorem B on T3, <https://github.com/mrigankswork/erdos-450-divisor-windows/blob/9417bb6149711d6f189ef5883a974e6443716334/paper/erdos-450.pdf#page=14>

A second project agent reviewed the written analytical argument.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves both estimates from two published theorems of Ford, which are explicit hypotheses. Its main theorem has the statement of the [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-450-divisor-windows) with these two hypotheses added.

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, <https://itsdavis.com/>, and the November proof at <https://github.com/1337isnot1337/solved-conjectures/blob/46a625aa44b6d4afdff19c81899b7ff4656d5171/research/erdos-450/UNIFORM-WINDOW-ORDER.md>.

</details>
