# Prescribed differences of J-sets

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

A **J-set** of positive integers contains the following configuration for any finite list of sequences. Choose a nonempty finite set of indices, sum each sequence over those indices and add the same positive integer to each sum. All the resulting numbers must lie in the set. For a **combinatorially rich set** (CR set), the indices must be bounded in terms of the list size and the set alone.

[Hindman, Hosseini, Strauss and Tootkaboni](http://www.nhindman.us/research/CRsets.pdf#page=11) ask whether the two conditions differ in a commutative semigroup. **Yes.** On the positive integers under addition there is even a C-set that fails the uniform condition for two sequences.

## Which differences can occur?

Write $`\partial A=\{b-a:a,b\in A,\ b>a\}`$. Let $`D`$ be thick, meaning that it contains arbitrarily long intervals of consecutive integers. A finite subsum uses distinct indices, with at least one index chosen.

| Desired realization of $`D`$ | Necessary and sufficient condition |
| --- | --- |
| $`\partial A=D`$ for a J-set $`A`$ | Every infinite sequence of positive integers has a finite subsum in $`D`$. |
| $`\partial A=D`$ for a CR set $`A`$ | There is an $`r`$ such that every sequence of $`r`$ positive integers has a finite subsum in $`D`$. |

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/j-sets-prescribed-differences/PROOF.md) embeds all permitted patterns in distant intervals. If the complement of $`D`$ contains no translate of the finite subsums of any infinite sequence, a nested construction gives a C-set. For instance, put $`M_1=16`$, $`M_{j+1}=M_j^2`$ and take
```math
 D=\mathbb N\setminus\bigcup_{j\ge1}\{M_j,2M_j,\ldots,jM_j\}.
```
The excluded multiples allow every finite length, while their spacing rules out any one infinite sequence. This distinction gives the separation and answers [Debnath and Patra, Question 3.4(b)](https://arxiv.org/pdf/2405.07019v3#page=4). The realizing set can also have convergent reciprocal sum.

## Requiring an idempotent

A C-set belongs to an idempotent ultrafilter whose members are all J-sets. Replacing J-sets by CR sets gives **essential CR sets**. The [finite pattern criterion](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/j-sets-prescribed-differences/PATTERNS.md) treats both classes. It also produces a CR set containing no translate of a C-set, even though its differences meet every set of the form $`\{x,y,x+y\}`$ with $`x,y>0`$.

The [sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/j-sets-prescribed-differences/AUDIT.md) give the exact question numbers and the scope of the independent readings.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3672) with Claude Opus 5.6.

**Lean status:** full. The theorems of both proofs are [formalized in Lean](FORMALIZATION.md).
