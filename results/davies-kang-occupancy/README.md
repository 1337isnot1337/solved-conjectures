# The Davies–Kang occupancy conjecture

**Proposed written solution.** Let $I$ be a random independent set of a finite simple graph $G$, chosen with probability proportional to $`\lambda^{|I|}`$ for a common activity $\lambda>0$. Then

```math
\mathbb E|I| \ge \sum_{v\in V(G)}
\frac{\lambda}{1+(d(v)+1)\lambda}.
```

Equality holds precisely for disjoint unions of complete graphs. This is [Davies and Kang, *The hard-core model in graph theory*, Section 8, Conjecture A](https://arxiv.org/pdf/2501.03379v3#page=31).

[Proof](PROOF.md) · [Bipartite comparison](SQUARES.md) · [Scalar estimate](SCALAR.md) · [Sources and audit](AUDIT.md) · [Exact checks](check.py) · [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1873)

## Why the bound matters

As the activity tends to infinity, the mean tends to the maximum independent set size. This gives the Caro–Wei bound. Since the mean equals the derivative of the logarithm of the partition function with respect to log activity, integration from activity zero also gives

```math
\log Z_G(\lambda)\ge\sum_v
\frac{\log(1+(d(v)+1)\lambda)}{d(v)+1}.
```

This is the partition-function lower bound of Sah, Sawhney, Stoner and Zhao. The occupancy statement controls the derivative at every positive activity.

## The argument

We let vertices have individual activities $x_i\ge0$. Each vertex contributes

```math
\frac{x_i}{1+\sum_{j\in N[i]}x_j}
```

to the proposed lower bound, where $N[i]$ is the closed neighborhood. This formulation is equivalent to the common-activity statement for all graphs. For $x_i=m_i\lambda$ with nonnegative integers $m_i$, replace each vertex by a clique of $m_i$ copies and join two cliques completely for each original edge. Projecting an independent set preserves its size and gives exactly the weighted law. The sum of the bounds over the copies at $i$ gives the displayed term. Approximation by integer multiples of a positive mesh tending to zero gives arbitrary weights. An individual denominator $`1+(d(i)+1)x_i`$ would give a different assertion.

The key quantity is the probability that no member of a closed neighborhood is selected. First, at a hypothetical minimum of the ratio of the mean to the proposed bound, these vacancy probabilities alternate between strict local maxima and strict local minima. Thus the graph must be bipartite. Second, on such a bipartite graph, a conditional entropy inequality gives a comparison of the sums of squared probabilities against the squared benchmarks. Finally a variance estimate contradicts minimality under common scaling.

This is an author-checked argument without independent mathematical review.

**Lean status:** full. [`DaviesKangOccupancy.lean`](../../lean/Conjectures/DaviesKangOccupancy.lean) proves the inequality, its equality characterization and the weighted form for every finite simple graph, using only the standard axioms. See the [formalization scope](FORMALIZATION.md).
