# Full rays of rearranged dot products without the Erdős–Weiss subsequences

OpenAI Codex and Cinna Davis · 26 December 2026

Two positive sequences $`a_n\uparrow\infty`$ and $`x_n\downarrow0`$ can have finite dot product $`D=\sum_n a_nx_n`$ and the following property. Every number from $`D`$ to $`+\infty`$, including infinity, occurs as

```math
\sum_{n\ge1}a_nx_{\pi(n)}
```

for some permutation $`\pi`$ of the positive integers. Yet **exactly one permutation** gives $`D+1`$. It has one cycle of each length $`n\ge2`$ and infinitely many fixed points.

## The converse in Question 1

Paul Erdős and Gary Weiss gave a sufficient condition for the sums to fill this ray. It suffices to find two strictly increasing sequences of positive indices $`(n_k)`$ and $`(m_k)`$ such that

```math
a_{n_k}x_{m_k}\longrightarrow0,\qquad
\sum_{k\ge1}a_{n_k}x_{m_k}=\infty.
```

In Question 1 they ask whether this condition is necessary for a given pair. **No.** In the example above, any sequence of products tending to zero has finite sum as soon as the indices $`m_k`$ are distinct. See Theorem 1 on p. 412 and Question 1 on p. 417 of *Dot product rearrangements* (1983). <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=4> · <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=9>

## Can disjoint swaps give all the same sums?

The Note just before Question 1 asks this even when the sums need not fill a ray. Robert Young's example, reported by Erdős and Weiss on p. 411, already yields a negative answer. We show that one three-cycle gives a sum that no collection of disjoint swaps can give. Young's pair misses a whole interval immediately above its minimum, so it does not answer Question 1. <https://users.renyi.hu/~p_erdos/1983-04.pdf#page=3>

The two constructions here answer both questions for pairs whose sums fill the ray. In the short example, adding at most one three-cycle to the swaps suffices. In the example with the unique permutation at $`D+1`$, every fixed bound on cycle lengths excludes an interval of sums. Each sum still has a realization using only finite cycles.

The proof gives the deduction from Young's example in §2, the short construction in §3 and the factorial construction in §4. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-weiss-dot-product-rearrangements/PROOF.md>

The source comparison and checks explain the difference between the fixed pair in Question 1 and the universal quantifier in Theorem 2. <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-weiss-dot-product-rearrangements/REVIEW.md>

OpenAI Codex developed the examples, checked both constructions in a separate mathematical review and wrote the proof.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-weiss-unbounded-cycle-lengths) states the joint statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use these constructions, please cite OpenAI Codex and Cinna Davis, *Full rays of rearranged dot products without the Erdős–Weiss subsequences*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-weiss-dot-product-rearrangements>. Credit Erdős and Weiss for the questions and Robert Young for the earlier example. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
