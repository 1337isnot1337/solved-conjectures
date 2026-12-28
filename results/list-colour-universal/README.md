# Universal graphs for list-colourable graphs

Claude and Cinna Davis · 27 December 2026

A graph is *$`d`$-list-colourable* if it can be properly coloured whenever every vertex $`v`$ comes with its own list of $`d`$ allowed colours and has to take its colour from this list. A graph is *universal* for a class if it belongs to the class and contains every other member as a subgraph. All graphs here are finite or countably infinite.

The class of $`k`$-colourable graphs has a universal graph, and so does the class of graphs whose finite subgraphs all have a vertex of degree at most $`k`$. Huynh, Mohar, Šámal, Thomassen and Wood [asked](https://arxiv.org/pdf/2109.00327v2#page=77) about list colouring, which lies between the two:

> Given $`d\in\mathbb N`$, is there a universal graph for the class of $`d`$-list-colourable graphs?

**Answer.** There is one for $`d\le2`$, and there is none for any $`d\ge3`$.

For $`d\ge3`$ there is no countable $`d`$-list-colourable graph that contains even all $`d`$-list-colourable graphs of maximum degree at most $`d+2`$.

## Idea

- *Random graphs in rounds.* Each round takes $`m`$ earlier vertices, groups them at random into sets of $`d`$, and attaches a new clique $`K_d`$ to each group, one clique vertex per old vertex. The clique vertices are reused unevenly in later rounds. This makes it possible to colour the rounds backwards from any lists of size $`d`$, which works exactly from $`d=3`$ on.
- *Few attached cliques.* Suppose too many cliques were attached to a set of $`m`$ vertices in a $`d`$-list-colourable graph. Then random lists would give a contradiction. Each clique would block a fixed proportion of all colourings of the $`m`$ vertices, and together they would block all of them. So all these cliques lie in a set of $`O(m)`$ vertices.
- *Counting.* By Alon's theorem, $`d`$-list-colourable graphs are sparse. So at most $`C^m`$ of the roughly $`m^{(1-1/d)m}`$ possible groupings can be realised over a given copy of the earlier rounds. For large $`m`$ each round at least halves the expected number of copies. In the end a fixed countable graph contains the random graph with probability 0.
- *Two colours.* For $`d=2`$ the classification of Erdős, Rubin and Taylor lets one write down a universal graph.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/list-colour-universal/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/list-colour-universal/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3771) with Claude Opus 5.6.

**Lean status:** full. Lean proves the [classification, the bounded-degree obstruction and the existence of a host for larger lists](FORMALIZATION.md). For the same degeneracy bound $`D`$, the Lean construction uses $`(D+1)^2+D+1`$ colours. The written remark gets $`D+1`$ from a separate theorem. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3352).
