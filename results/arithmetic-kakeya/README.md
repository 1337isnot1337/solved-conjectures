# The arithmetic Kakeya conjecture

**Partial theorem.** The infimum of the finite rational sum-difference exponents is strictly below the Katz–Tao cubic root. The conjectured infimum is one. The full conjecture remains open.

**Lean status:** none. Written proof with arithmetic cross-checks. No independent review or external refereeing.

[Proof](strict.md) · [Explicit gap](gap.md) · [Audit and sources](audit.md) · [Exact checks](gap_check.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1381)

## What the inequality says

Take finitely many lines $`g(t)=a+td`$ with rational coefficients and distinct slopes $`d`$. At time $`t`$ let $`P_t(G)`$ be the set of positions occupied by the lines. If a fixed collection of observation times shows at most $`N`$ positions each, how many lines can there be?

Let $`\alpha=1.6751308705\ldots`$ be the largest root of $`x^3-4x+2=0`$. There exists a finite set of nonnegative integer observation times $`R`$, independent of the lines and of $`N`$, for which

```math
 |G|\le\left(\max_{t\in R}|P_t(G)|\right)^{\alpha-10^{-24000}} .
```

[Katz and Tao](https://arxiv.org/abs/math/0102135) obtained exponents approaching $`\alpha`$. The new gap is very small. It establishes a strict inequality without giving an explicit set of observation times. It does not reach exponent $`1.675`$.

## How the proof works

The proof follows what happens when the two entropy inequalities for three intersecting lines are nearly equalities. It finds a large family on which several sums of projected positions have small cardinality at once. For six different observation times the estimates allow a counting argument. Five chosen lines determine a polynomial of degree at most five. Its values at the six times recover the five lines, but the estimates leave too few possible values.

The [last two sections](strict.md#6-a-consequence-for-long-progressions) give consequences for the length of arithmetic progressions and, via [Hu's theorem](https://arxiv.org/abs/2609.05652v2), the number of distinct values of $`n^n`$ modulo a prime. Both are consequences of the same partial theorem.

<details>
<summary>Citation and credit</summary>

If you use this result, please credit the authors of the [collection](https://github.com/1337isnot1337/solved-conjectures), cite [Cinna Davis](https://itsdavis.com/) and link to the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/arithmetic-kakeya/strict.md) or the [specific calculation](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/arithmetic-kakeya/gap.md) you use. Please cite the [original sources](audit.md#source-match-and-credit) for their respective contributions. Where author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
