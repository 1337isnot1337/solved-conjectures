# Exact order after every nonempty finite deletion

**Research candidate for a uniform finite-deletion theorem.** In [*Minimal asymptotic bases for the natural numbers*, p. 155 (1980)](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf#page=2) they ask whether one set can be a minimal asymptotic basis of two different orders. A positive answer already follows from [an earlier order-five construction](https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex). The question pursued here is whether the order after **every** nonempty finite deletion can be prescribed exactly.

Write $`jA`$ for sums of exactly $`j`$ elements of $`A`$ with repetitions allowed. A basis of order $`j`$ means that $`jA`$ contains every sufficiently large integer. It is minimal at that order if deleting any one element makes the complement of the sumset infinite. The order in this definition need not be the least possible order.

**Theorem.** For each integer $`h\ge5`$ and each $`\varepsilon\gt0`$ there exists a Sidon set $`A\subseteq\mathbb Z_{\ge0}`$ containing zero such that

* every sufficiently large integer is a sum of $`h`$ **distinct** elements of $`A`$,
* for every $`b\in A`$, including $`b=0`$, infinitely many positive integers lie outside $`(h+1)(A\setminus\{b\})`$, even allowing repetitions,
* for every **nonempty finite** $`D\subset A`$, the set $`A\setminus D`$ has least order **exactly** $`h+2`$, and at this order all sufficiently large integers have representations using distinct entries,
* $`|A\cap[0,X]|=O(X^{1/(h-1)+\varepsilon})`$ and $`(h-1)A`$ has lower asymptotic density zero.

The threshold after deletion may depend on $`D`$. Thus $`A`$ has least order $`h`$ and is minimal at both $`h`$ and $`h+1`$. Sidon means that each pair sum determines the unordered pair, including multiplicities.

The paper also asks about the particular orders 2 and 3. That pair is impossible by the order-two deletion theorem discussed in [Yan, p. 2](https://arxiv.org/pdf/2612.11282v1#page=2). We make no assertion here about the pairs $`3,4`$ or $`4,5`$. The related [Erdős problem 881](https://www.erdosproblems.com/881) concerns deletion of an infinite set and already has negative answers.

In the notation of [Grekos, Section 6](https://doi.org/10.5281/zenodo.8346384), this gives

```math
h+2\le N(h)\le I(h)\le S(h)\qquad(h\ge5).
```

Indeed, every element is regular and every single deletion has the same order $`h+2`$. This bounds from below the maximum over bases of the minimum deletion order, as well as the corresponding maxima using the limit inferior or limit superior.

## Proof

1. [A sparse Sidon set](reservoir.md) supplies many disjoint representations with prescribed residues. The main estimate counts the representations damaged by removing pair collisions.
2. [Making one integer indispensable](stage.md) excludes a single large target from $`h+1`$ sums after deleting a selected element. Two kinds of repairs keep all the $`h`$-term representations needed for coverage.
3. [Iteration](construction.md) changes the residue class, treats the minimum on equal terms with every other element, and proves minimality, sparsity and least order. A final step gives the matching upper bound after every finite deletion.

The construction builds on the residue method of [Max Guillabert and C. Camelo](https://arxiv.org/abs/2612.07791v1), [AAdityaisme](https://github.com/AAdityaisme/open-math-problem/tree/04d04f8299933cb7e9cbc7e606320d5b3355439e/erdos-881) and [Zixuan He](https://doi.org/10.5281/zenodo.25036630). See the [source and review record](REVIEW.md) for the comparison, including the scope of their positive-element schedules.

Research draft by OpenAI Codex in Cinna Davis's project. [Issue 1530](https://github.com/1337isnot1337/solved-conjectures/issues/1530) tracks the proof and checks. No independent review or Lean verification has occurred.
