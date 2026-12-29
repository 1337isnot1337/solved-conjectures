# Queffélec’s question on normal continued fractions and low digit complexity

OpenAI Codex and Cinna Davis · 27 December 2026

Consider a decimal expansion using only 0 and 1. Suppose the first $`M`$ digits contain at most $`\log\log M`$ ones for every sufficiently large $`M`$. Can every finite string of partial quotients still occur in the continued fraction with exactly its usual limiting frequency?

**Yes.** One can also keep the number of distinct decimal blocks of length $`n`$ between $`n+1`$ and $`(2+o(1))n`$. The lower bound holds for every irrational decimal expansion. The upper bound here counts blocks occurring **anywhere** in the expansion, including those starting arbitrarily far out.

[Martine Queffélec, Section 4](https://arxiv.org/pdf/math/0608249#page=9) and [Yann Bugeaud, Problem 10.50](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=239) asked for continued fraction normality together with low block complexity in a prescribed integer base. Linear growth gives the smallest possible order.

## How sparse can the digits be?

Write $`p_b(n,x)`$ for the number of distinct length-$`n`$ blocks in the base-$`b`$ expansion of $`x`$. The [construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/queffelec-continued-fraction-normal/PROOF.md) works for every integer $`b\ge2`$. Choose any nondecreasing unbounded function $`A:\mathbb N\to\mathbb N`$ and any $`\theta\in[2,5/2]`$. There are continuum many continued fraction normal Liouville numbers $`x\in(0,1)`$ whose base-$`b`$ digits are 0 and 1, with at most $`A(M)`$ ones through position $`M`$ for all sufficiently large $`M`$, such that

```math
 \left\{\text{subsequential limits of }p_b(n,x)/n\right\}=[1,\theta].
```

The gaps between successive ones tend to infinity. If $`A`$ and $`\theta`$ are computable, we can compute an example. The case $`\theta=2`$ gives the decimal bound above.

## Why four ones at a time?

Adding one isolated digit far beyond a rational truncation tends to repeat earlier continued fraction digits in reverse. Instead we put four ones in each new group. The three gaps inside the group determine how many blocks can occur. Moving the whole group farther out gives many choices of new continued fraction words. We select words whose frequencies are already close to the desired values in every sufficiently long prefix. This controls the frequencies between stages as well as at their ends.

## Which constants are necessary?

The upper limit 2 is sharp for expansions over 0 and 1 whose gaps tend to infinity and drop by arbitrarily large factors infinitely often. For a different obstruction, suppose a base-$`b`$ expansion contains arbitrarily high powers of one fixed nonempty word. The [lower-bound theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/queffelec-continued-fraction-normal/LOWER.md) shows that continued fraction normality then forces

```math
 \limsup_{n\to\infty}\left(p_b(n,x)-\tfrac32 n\right)=+\infty.
```

This applies in particular to expansions in which the nonzero digits have density zero. The best upper constant in general remains open.

The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/queffelec-continued-fraction-normal/SOURCES.md) distinguishes earlier results about normality in other bases and about restrictions on the digit alphabet. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/queffelec-continued-fraction-normal/REVIEW.md) gives the exact versions and scope of the four internal readings. 

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the construction, the full interval of complexity limits and the lower bound without assuming a published theorem. The statement that one such number is computable for computable $`\theta`$ and $`A`$ has no Lean proof.

 See [issue 3339](https://github.com/1337isnot1337/solved-conjectures/issues/3339).
