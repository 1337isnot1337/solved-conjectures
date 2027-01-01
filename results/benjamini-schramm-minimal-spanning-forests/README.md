# A counterexample to a conjecture of Benjamini and Schramm on minimal spanning forests

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3538)

Give the edges of an infinite graph $`G`$ independent uniform random labels in $`[0,1]`$. The labels define two things.

- The *free minimal spanning forest* is what remains after deleting every edge that has the largest label on some finite cycle.
- For each $`p`$, the edges with label at most $`p`$ form a random subgraph $`G[p]`$. Let $`p_u`$ be the smallest number such that for every $`p\gt p_u`$ this subgraph has exactly one infinite connected component, called an infinite cluster.

In 1998 Benjamini and Schramm conjectured a link between the two. It is [Conjecture 11.18 in the book of Lyons and Peres](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf) and Conjecture 6.9 in [Lyons, Peres and Schramm (2006)](https://arxiv.org/abs/math/0412263):

> Let $`G`$ be a quasi-transitive nonamenable graph with $`p_u\lt1`$. The free minimal spanning forest is almost surely a single tree if and only if $`G[p_u]`$ almost surely has a unique infinite cluster.

*Quasi-transitive* means that the symmetries of the graph leave only finitely many kinds of vertices. *Nonamenable* means that every finite set of vertices has at least a fixed proportion of boundary edges. A *Cayley graph* is the graph of a group with a finite set of generators, and there all vertices look alike.

**The conjecture is false.** There is a Cayley graph with $`1/2\le p_u\lt3/5`$ that has a unique infinite cluster at $`p_u`$, while its free minimal spanning forest is almost surely disconnected.

| Direction | Status |
| --- | --- |
| If the forest is a tree, the cluster at $`p_u`$ is unique | True, [Lyons, Peres and Schramm](https://arxiv.org/abs/math/0412263) |
| If the cluster at $`p_u`$ is unique, the forest is a tree, for $`p_u=1`$ | False, [Hutchcroft and Pan](https://arxiv.org/abs/2409.12283), Remark 1.20 |
| The same for $`p_u\lt1`$, which is the conjecture as stated in the book | False, proved here |

## The graph

Take the free group $`F_2`$, the integers $`\mathbb Z`$ and a large finite group $`B`$. Glue $`F_2\times\mathbb Z\times B`$ to the modular group $`\mathrm{PSL}_2(\mathbb Z)`$ by identifying the generator of $`\mathbb Z`$ with the translation $`w\mapsto w+1`$. The generators are all elements that change the coordinate in $`F_2\times\mathbb Z`$ by at most one basic step, with any change in $`B`$, together with the map $`w\mapsto-1/w`$.

## Idea of the proof

**Why the forest is not a tree.** The group contains $`F_2\times\mathbb Z`$. No graph on which such a group acts simply transitively has an invariant random spanning tree. This follows from known theorems of Adams, Gaboriau, and Pemantle and Peres.

**Why the cluster at $`p_u`$ is unique.** Contract each copy of $`F_2\times\mathbb Z\times B`$ to a point. What remains consists of copies of the Farey tessellation, a triangulation of the hyperbolic plane whose dual graph is the 3-regular tree. Two infinite clusters are separated by an infinite line of closed edges, which is a path in this tree. In a percolation on a tree such paths disappear continuously as the parameter reaches its critical value, so none are left at $`p_u`$.

The copies of $`F_2\times\mathbb Z\times B`$ are not points, and a small part of their vertices lies outside their infinite clusters. Paths through these vertices can jump over a line of closed edges. Let $`a`$ be the probability that an infinite barrier starts at a given edge. The proof shows that three barriers meet at a given triangle with probability at least $`0.03a^3`$, while harmful jumps have probability at most $`0.001a^3`$ if $`B`$ is large. So the barriers still branch after every harmful place is removed, and a branching system of barriers survives a small increase of $`p`$. Hence there is no barrier at $`p_u`$.

## Consequence for a question of Lyons and Peres

Question 11.31 in the book asks, for Cayley graphs with $`p_u\lt1`$, whether there is any implication between (i) several infinite clusters at $`p_u`$ and (ii) the absence of an invariant random spanning tree. This graph has (ii) and not (i), so (ii) does not imply (i). The other direction is treated separately in [issue 3568](https://github.com/1337isnot1337/solved-conjectures/issues/3568).

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem and every lemma that its [written proof](PROOF.md) uses. No published theorem is assumed.

If you use the Lean formalization, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4012](https://github.com/1337isnot1337/solved-conjectures/pull/4012)).

Two independent readers of the written proof found no gap. The [review record](REVIEW.md) says who read it and what was checked. A [small program](check.py) checks the combinatorial facts about the Farey tessellation and the numerical inequalities on examples. The proof does not depend on it. It uses only the Python standard library. From this directory, run

```sh
python3 -I -B check.py
```

## What is not decided

- The smallest size of $`B`$ that works. The written proof says "large enough". The Lean proof covers every $`B`$ with at least 200 elements.
- For which natural classes of graphs the conjecture does hold.
