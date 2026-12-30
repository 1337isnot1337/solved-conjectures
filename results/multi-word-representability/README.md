# Kenkireth–Sajith–Sasidharan’s questions on multi-word-representability

Claude and Cinna Davis · 27 December 2026

A graph is word-representable if some word over its vertices has the property that two letters alternate in the word exactly when the vertices are adjacent. Not every graph has such a word. The number $`\mu(G)`$ is the least number of word-representable graphs whose union is $`G`$. The number $`c(G)`$ is the least number of comparability graphs whose union is $`G`$. Every comparability graph is word-representable, so $`\mu(G)\le c(G)`$.

[Kenkireth, Sajith and Sasidharan](https://arxiv.org/abs/2603.29629v6) studied how $`\mu`$ behaves under graph products. For the lexicographic product, in which every vertex of $`G_1`$ is replaced by a copy of $`G_2`$, they proved

```math
\max\{\mu(G_1),\mu(G_2)\}\le\mu(G_1\circ G_2)\le\mu(G_1)+\mu(G_2).
```

They showed that the lower bound is exact when $`c(G_2)\le\max\{\mu(G_1),\mu(G_2)\}`$, and asked four questions. A graph is minimal non-word-representable if it is not word-representable but becomes so when any vertex is deleted.

| Question | Answer |
| --- | --- |
| **1.** If $`c(G_2)>\max\{\mu(G_1),\mu(G_2)\}`$, what is $`\mu(G_1\circ G_2)`$? With a maximum of at least two, can it be the maximum, the maximum plus one, or the sum? | All three occur. The sum occurs for every pair of values $`\mu(G_1)=a`$, $`\mu(G_2)=b`$. The value is not determined by $`\mu(G_1)`$, $`\mu(G_2)`$ and $`c(G_2)`$. |
| **2.** Is $`c(G)\le2`$ for every minimal non-word-representable graph? | No, $`c`$ is unbounded on these graphs. |
| **3.** Are there minimal non-word-representable graphs with $`\mu(G_1\circ G_2)=3`$? | Yes. Every minimal non-word-representable $`G_1`$ has a partner $`G_2`$. |
| **4.** Can every $`G`$ with $`\mu(G)\ge2`$ be covered by $`\mu(G)`$ word-representable graphs, one of them a comparability graph? | No. There are counterexamples for every value of $`\mu(G)\ge2`$. |

The method also decides a case the authors left open for the corona product $`G_1\odot G_2`$, where every vertex of $`G_1`$ is joined to its own copy of $`G_2`$. For every $`k\ge1`$ there is a $`G_2`$ with $`\mu(G_2)=k`$ and $`\mu(G_1\odot G_2)=k+1`$ for every finite nonempty $`G_1`$ with $`\mu(G_1)\le k`$.

## The idea

In a word-representable graph the neighbours of a vertex induce a comparability graph. If the graph has no triangle, a comparability graph is bipartite. So when $`G_2`$ has no triangle and a covering graph $`H`$ joins a vertex to many vertices of a copy of $`G_2`$, then $`H`$ is bipartite on these vertices. It covers few edges inside the copy.

Take $`G_2`$ with very large fractional chromatic number, and call the graphs of the covering colours. In every copy at least one colour must then stay useful for the edges inside the copy. That colour cannot be used by many edges that leave the copy. Choosing one vertex at random from every copy gives a copy of $`G_1`$ in which every vertex has a colour that none of its edges needs. Repeating this along a product of $`k`$ suitable graphs removes one colour at a time and shows that $`k`$ covering graphs are needed.

For Question 3 both factors have to be minimal non-word-representable. Such graphs with large fractional chromatic number come from random graphs.

## Scope

- Question 1 also asks for the exact value of $`\mu(G_1\circ G_2)`$. We show that the three numbers in the question do not determine it. We do not describe it by other invariants.
- The answer to Question 2 follows from published results on graphs of large girth, for example Theorem 6 of [Hefty, Horn, Muir and Owens](https://doi.org/10.37236/12806).
- The answers to Questions 1 and 4 use explicit Hasse diagrams of [Suk and Tomon](https://doi.org/10.1112/blms.12457). All examples are very large.

## Proof and review

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/multi-word-representability/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/multi-word-representability/REVIEW.md).

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both theorems and all of Corollary 3. For Question 1 it gives examples of all three values and shows that the three parameters in the table cannot determine the product number. The general problem remains open. The proof does not depend on any computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3291).
