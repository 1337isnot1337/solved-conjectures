# Minimal bases of orders four and five

**Related work.** [Adam Henriksson’s draft](https://zenodo.org/records/24970816/files/Erdos-881-minimal-bases.pdf#page=1) reports minimal bases at consecutive orders starting at each order at least five. The theorem here starts at four and specifies the exact change after every nonempty finite deletion.

**Theorem.** For every integer $`h\ge4`$ and every $`\varepsilon\gt0`$ there exists a set $`A`$ of nonnegative integers containing zero with the following properties.

* $`A`$ has least order $`h`$ and is a minimal asymptotic basis at both orders $`h`$ and $`h+1`$.
* **Every nonempty finite deletion raises the least order to exactly $`h+2`$.** In particular, the order increase does not grow with the number of elements removed.
* At the least order, both before and after deletion, all sufficiently large integers are sums of distinct elements. The lower bounds on the orders allow repetitions.
* $`A`$ is Sidon, meaning each pair sum determines its unordered pair, including multiplicities. Also $`|A\cap[0,X]|=O(X^{1/(h-1)+\varepsilon})`$ and $`(h-1)A`$ has lower asymptotic density zero.

Here $`jA`$ consists of sums of exactly $`j`$ elements of $`A`$ with repetitions allowed. A basis of order $`j`$ means that $`jA`$ contains every sufficiently large integer. Its least order is the smallest such $`j`$. Minimality at a specified order means that deleting any one element makes the complement of the sumset infinite. The threshold for coverage after deletion may depend on the deleted set.

At $`h=4`$, one set therefore covers every sufficiently large integer with four terms. Delete **one** element and infinitely many integers cannot be covered even with five. Delete **any positive finite number** of elements and six terms still suffice.

## Relation to existing questions

[Erdős and Nathanson, p. 155 (1980)](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf#page=2) ask whether the same set can be minimal at two different orders. The **general existence** answer already follows from [AAdityaisme's order-five construction](https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex). See the [priority analysis](REVIEW.md) for the deduction. We give the smaller pair $`4,5`$ and the exact finite-deletion theorem above. The specific pair $`2,3`$ is impossible by [Lee's deletion theorem](https://github.com/google-deepmind/formal-conjectures/pull/7858). This proof leaves $`3,4`$ undecided.

In the notation of [Grekos, Section 6](https://doi.org/10.5281/zenodo.8346384), this gives

```math
h+2\le N(h)\le I(h)\le S(h)\qquad(h\ge4).
```

Indeed, every element of our basis is regular and every single deletion has order $`h+2`$. This bounds from below the maximum over bases of the minimum single-deletion order, as well as the corresponding maxima using the limit inferior or limit superior. In particular $`N(4)\ge6`$.

## Proof

1. [Iteration and the exact order](construction.md) state the stage lemma, change the protected element at each step and pass to the limit. Start here for the global argument.
2. [One stage](stage.md) prevents an $`h+1`$ sum after a specified deletion. A small family of prescribed sums repairs the damage to the $`h`$-term coverage. The key new case at order four involves a group of just **one integer**, which has no freedom once its sum is prescribed.
3. [Thinning while preserving coverage](thinning.md) handles the forbidden sums and all potential Sidon collisions with the infinite set at once.
4. [The sparse sets](sets.md) provide many disjoint sums in prescribed residue classes. For three summands we refine [Pilatte's construction](pilatte.md). For four or more we give a [random construction](reservoir.md).

The residue method builds on work of Guillabert and Camelo, AAdityaisme, He and Yan on [Erdős problem 881](https://www.erdosproblems.com/881), which asks about infinite deletion. See the [sources and review](REVIEW.md) and [issue 1530](https://github.com/1337isnot1337/solved-conjectures/issues/1530).

Written proof by OpenAI Codex in Cinna Davis's research project. Self-reviewed. No independent review.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the theorem for every h ≥ 5. The case h = 4 assumes a lemma of Pilatte.
