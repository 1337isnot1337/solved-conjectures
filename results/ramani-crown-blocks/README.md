# Ramani’s truncated-plane question for generalized crowns

OpenAI Codex and Cinna Davis · 27 December 2026

A block is a family of $`q+1`$-element sets in which every two distinct sets meet in exactly one point. Its efficiency is the number of sets divided by the least number of points needed to meet each set at least $`h`$ times. Let $`\rho_{q+1,q-h+3}`$ be the supremum of this ratio.

**Earlier crown construction.** [Zhang, Broersma and Wang, Section 2](https://arxiv.org/pdf/2401.12339v1#page=3) use a transversal design when $`r-1`$ is a prime power to construct a linear $r$-graph avoiding two configurations, a generalized crown and $`C^*`$. Ramani’s later problem asks about the ratio of the number of sets in a block to its minimum covering cost with multiplicity $h$.

[Ramani, Problem 10.1](https://arxiv.org/pdf/2608.16035v1#page=16), asks whether the ratio $`q/h`$ of the truncated plane is optimal for some odd prime power $`q`$ and $`2\le h\lt q`$. **It never is.** A plane of order $`q`$ has $`q^2`$ lines avoiding a chosen point. The $`hq`$ points of the usual transversal already cover $`h`$ more lines through the chosen point. Restoring those lines gives
```math
 \rho_{q+1,q-h+3}\ge\frac{q^2+h}{hq}=\frac qh+\frac1q .
```

For odd prime powers with $`h^2\ge q(q-h)`$ this is the exact value. Every optimal block with a minimum transversal comes from the same construction in some projective plane. This includes the four-petal case $`h=q-1`$ at every such order. It also covers each fixed number of petals greater than four at all sufficiently large orders.

The same result holds for even prime powers in this range with one exception. For $`q=8`$ and $`h=5`$, take ten lines with no three concurrent and delete nine of them from the plane. The optimal ratio is $`64/37`$, slightly larger than $`69/40`$ from the pencil.

## Scope

The proof gives a lower bound for the linear Turán number of the corresponding crown by [Ramani's transfer](https://arxiv.org/pdf/2608.16035v1#page=5). The classification concerns intersecting blocks. The unrestricted Turán problem remains open. So does the full determination of the ratio below the stated range. We prove that attaining the ceiling $`(q+1)/h`$ requires $`h\mid q`$, leaving its attainability open for odd orders with that divisibility.

[Proof and classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ramani-crown-blocks/PROOF.md) · [Sources and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ramani-crown-blocks/REVIEW.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3229)

**Lean status:** full. The [Lean proof](FORMALIZATION.md) rules out the truncated plane as optimal for every prime power $`q`$ and $`2\le h\lt q`$. It proves the classification in the stated range, including the exception at order eight. Two independent internal readers checked the written argument. It has no external referee report.
