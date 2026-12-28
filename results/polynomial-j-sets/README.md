# Partitions of polynomial J-sets

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

A polynomial J-set contains a common translate of each prescribed family of polynomial patterns along finite sums. **We construct one that can be colored red and blue so that neither color is a polynomial J-set.** In our example both colors still satisfy the ordinary J-set condition.

This answers [Question 17 of Goswami, Luperi Baglini and Patra](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=10) negatively. We also answer [Zhang's Question 5.10](https://arxiv.org/pdf/2501.11334#page=16), which asks about choosing partitions and almost disjoint families as well as testing arbitrary colorings.

## What the coloring avoids

In the positive integers, a $`J_p`$-set passes the following test. Give it finitely many sequences $`f_i`$ and finitely many univariate polynomials $`P`$ with nonnegative integer coefficients and zero constant term. It must contain
```math
 a+P\left(\sum_{h\in H} f_i(h)\right)
```
simultaneously for all $`P,i`$, for some positive integer $`a`$ and one nonempty finite index set $`H`$. The ordinary J-set test uses only $`P(X)=X`$.

In the [two-color construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-j-sets/PROOF.md), take the sequence $`M_j=2^{(j+1)!}`$ for $`j\ge1`$. If $`t`$ is any of its nonempty finite subsums, neither color contains three numbers $`b,b+t,b+t^2`$. Thus the same sequence and three polynomials $`X,2X,X+X^2`$ witness failure for both colors.

To build the set, list the finite patterns that admit this coloring and place copies very far apart. The key step proves this list suffices for every $`J_p`$ test. A persistent obstruction would give identities between polynomials of linear forms. The identities force each triple to use a single direction. The large gaps between the $`M_j`$ then force all triples in that direction to share one step, so a path coloring works.

## What can be achieved by choosing the partition

The [splitting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-j-sets/SPLITTING.md) concerns the commutative cancellative semigroups in Zhang's paper, with zero excluded and an integral domain as difference group. The polynomial coefficients can belong to that domain.

* In every countably infinite such semigroup each $`J_p`$-set splits into countably many disjoint $`J_p`$-sets and contains $`2^{\aleph_0}`$ almost disjoint ones. This holds under the original positive integer convention as well.
* In an example of size $`\aleph_2`$ a $`J_p`$-set has no uncountable family of $`J_p`$-subsets with pairwise intersections smaller than $`\aleph_2`$. Every $`J_p`$-subset there must meet each of $`\aleph_2`$ disjoint countable sets.

The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-j-sets/AUDIT.md) gives the precise conventions, sources, independent internal readings and limits of the search for earlier solutions.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3665) with Claude Opus 5.6.

**Lean status:** full. The theorems of both written proofs are [proved in Lean](FORMALIZATION.md), with no published theorem assumed.
