# Yan and Peng's conjecture for linear hypergraphs

[Overview](README.md) · [Source and audit](GENERAL-AUDIT.md) · [Spare vertices](SPARE.md) · [Exact threshold](EXACT.md)

## Theorem

For each fixed $`r\ge3`$ there exists $`t_0(r)`$ such that for every $`t\ge t_0(r)`$ and **every** linear $`r`$-uniform hypergraph $`F`$ with $`t`$ vertices,

```math
\pi_\lambda(F)=r!\lambda(K_{t-1}^{(r)})
=\frac{(t-1)_r}{(t-1)^r}.
```

This is [Yan and Peng, Conjecture 1.5(1)](https://arxiv.org/pdf/1810.13077v1#page=4), restated as [Conjecture 1.5](https://arxiv.org/pdf/2209.13250v1#page=4). The separate assertion about disjoint unions of arbitrary perfect hypergraphs is outside the theorem.

Here a linear system has each pair in at most one edge. All hypergraphs are finite and simple. A copy is injective on all vertices, including isolated vertices. Write $`(n)_r=n(n-1)\cdots(n-r+1)`$. The Lagrangian $`\lambda(J)`$ is the maximum of $`\sum_{e\in J}\prod_{i\in e} x_i`$ over probability vectors on the vertices of $`J`$. The normalized density $`\pi_\lambda(F)`$ is the supremum of $`r!\lambda(J)`$ over $`F`$-free $`J`$. Thus the expression being maximized is the probability that $`r`$ independent draws form an edge.

## Proof

The clique on $`t-1`$ vertices avoids $`F`$ and its uniform probability vector attains the stated value. This distribution is optimal on the clique by pairwise averaging of the elementary symmetric polynomial.

For the upper bound we use the [exact-threshold reduction](EXACT.md#reduction-in-all-uniformities). Its proof is included here for every fixed $`r`$. It requires a spare-vertex embedding with three properties: the host order exceeds the pattern order by a fixed positive fraction and is at most a constant multiple of it, at most $`Ct^{r-2}`$ missing sets contain any vertex, and every pair has at least $`\kappa t^{r-2}`$ ordered completions. The constants can be arbitrary fixed positive constants. We now have precisely this input in the [spare-vertex theorem](SPARE.md).

Here is the proof chain, including how the two parts interact.

1. **The list problem.** Suppose each position has many possible colors and each color has a fixed proportion of slack. The [transversal theorem](PAIR.md) allows forbidden choices on linear blocks with bounded total conditional probability through an assignment and sufficiently small conditional probability on pairs. For higher uniformities, directly applying a matching theorem would require additional bounds after prescribing more than two choices. The [reduction step](STEP.md) gains these bounds one at a time. It [samples lists in stages](PRIMARY.md), [controls their joint probabilities](CHANGES.md), and uses [weighted certificates](LOADS.md) to [remove](CLEANUP.md) and [replace](REPLACEMENTS.md) choices. The [partial resampling lemma](WITNESSES.md) is used also in the next part.
2. **The host with spare vertices.** Some pairs may have few valid completions. We give them [a seed of initially embedded positions](START.md) and construct [lists](SLOTS.md) on which such pairs can occur in an edge only when the seed already ensures success. The [count estimates](SPARE-COUNTS.md) and [reserve](AUGMENT.md) give the bounds of the transversal theorem for all other choices. This proves the spare-vertex embedding without a sparsity assumption beyond linearity.
3. **The exact threshold.** Suppose there were a sequence of counterexamples with $`t\to\infty`$. The [quadratic range](QUADRATIC.md) lets us assume at least $`ct^2`$ pattern edges for a fixed $`c>0`$. Use a maximizing probability vector on each counterexample host. By [the cell argument](CELLS.md), either a sampled host satisfies the spare-vertex hypotheses, which is impossible by step 2, or almost all mass lies in about $`t`$ separated cells. The [weighted count](ROUNDING.md) and [integer selection](SELECTION.md) turn even arbitrarily small strict excess over the clique value into at least $`t`$ colors. Some selected edges may need to be used as stars. The [spanning lemma](NEAR.md), with [local estimates](PLACEMENT.md), [core placements](CORE.md) and [star placements](STARS.md), embeds the pattern on exactly $`t`$ colors in this case as well. This contradiction proves the upper bound. $`\square`$

The proof supplies no practical threshold for $`t_0`$. It allows the pattern to vary with $`t`$ and includes the largest possible edge density for linear systems.

## Ordinary Turán density

For every sufficiently large Steiner system $`S(2,r,t)`$, with $`r`$ fixed and one block on each pair, the ordinary Turán density is also

```math
\pi(F)=\frac{(t-1)_r}{(t-1)^r}.
```

Indeed, for an $`n`$-vertex $`F`$-free host the ordinary edge density times $`(n)_r/n^r`$ is at most $`\pi_\lambda(F)`$ by uniform weights. Take $`n\to\infty`$ with the pattern fixed. Conversely, in a complete balanced $`(t-1)`$-partite $`r`$-graph a copy would force all $`t`$ vertices into distinct parts because every pair is covered. This construction attains the lower bound in the limit. For triple systems the value is $`(t-2)(t-3)/(t-1)^2`$. The ordinary lower bound here uses pair coverage.
