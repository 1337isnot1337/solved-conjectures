# Aharoni–Korman’s fish bone conjecture for bounded width

Claude and Cinna Davis · 27 December 2026

A *spine* of a partially ordered set is a chain $`C`$ for which the set can be partitioned into antichains that all meet $`C`$. In a finite poset a longest chain is a spine. The *width* of a poset is finite if some integer bounds the sizes of all antichains.

The fish bone conjecture of Aharoni and Korman says that every poset of finite width has a spine. It is [Conjecture 2.2 in a paper of R. Aharoni](https://arxiv.org/pdf/2206.02576#page=2) and [Question 3.1 in a paper of L. Hollom](https://arxiv.org/pdf/2411.16844v5#page=8).

**Answer.** Yes. Every poset of finite width has a spine, whatever its cardinality.

**What was known.** Aharoni and Korman proved the case of width 2. The case of countable posets is due to Shan Chenxi, [*Spines in countable posets of finite width*](https://doi.org/10.5281/zenodo.25251684), posted on 15 December 2026. New here is the case of uncountable posets of width at least 3. The proof below also covers countable posets, by a different construction.

**What it does not say.** The width has to be bounded. For posets that only have no infinite antichain the statement is false, by [Hollom's example](https://arxiv.org/abs/2411.16844).

[Proof](PROOF.md) · [Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3265)

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) covers Theorems 1 and 2. The guide lists the Lean formulations of results 1–27. For every poset of finite width, of any cardinality, Lean proves the existence of a spine and of a stable set for each infinite cardinal in the universe of the poset. The proof uses the axiom of choice. The historical remarks in Section 14 are outside the formalization.

## How the proof works

Let $`\kappa`$ be an infinite cardinal. Call a subset $`T`$ of a poset *κ-stable* if its elements are exactly the elements of the poset that are incomparable to fewer than $`\kappa`$ elements of $`T`$.

**Part I** shows that every poset of finite width has a κ-stable subset, for every $`\kappa`$. It is by induction on the width. A smallest failure has a part in which $`\kappa`$-long chains go down in infinitely many steps. In each step only finitely many choices matter, so Kőnig's lemma picks consistent ones, and the pieces fit together to a stable set.

**Part II** builds the spine by induction on the cardinality $`\kappa`$ of the poset. Take a κ-stable subset $`T`$. If $`T`$ has a spine, each remaining element is incomparable to $`\kappa`$ whole antichains of the partition, and all of them can be added one by one. So it is enough to treat $`T`$, in which every element is incomparable to fewer than $`\kappa`$ others.

- If $`\kappa`$ has uncountable cofinality, a smaller piece can be cut out of $`T`$ that is comparable to almost everything outside. The induction gives the piece a spine. This is repeated until nothing remains.
- If $`\kappa`$ is an uncountable limit of countably many smaller cardinals, $`T`$ is exhausted by a sequence of smaller pieces. Their spines are chosen by Kőnig's lemma so that each has enough room near the next cut, and then they are glued.
