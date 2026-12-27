# Minimal spanning forests of tree-like graphs can have infinitely many trees

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3490)

Give the edges of an infinite graph independent random labels. Delete every edge that has the largest label on some finite cycle. What remains is the *free minimal spanning forest*. On a finite graph the same rule gives the minimal spanning tree. On an infinite graph the forest can have several components, called trees.

[Question 11.37 of Lyons and Peres](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf) asks about graphs that are roughly isometric to a tree, which means that they look like a tree from far away. Is the forest on such a graph almost surely a single tree?

## Two versions of the question

| Version | Answer | By |
| --- | --- | --- |
| As worded, with no bound on the degrees | No | [Yitzchak Shmalo](https://zenodo.org/records/24884840), 6 December 2026 |
| Bounded degree, tree of branching number one | Yes | Shmalo, same paper |
| Bounded degree, in general | No | Theorem A here |
| Cayley graphs of virtually free groups, in general | No | Theorem B here |

Shmalo's paper calls the bounded-degree version the substantive form of the question. It leaves the last two rows open.

**Theorem A.** There is a graph of maximum degree 34, roughly isometric to a tree in which every vertex has 64 children, whose free minimal spanning forest almost surely has infinitely many trees.

**Theorem B.** Take the free product of 100 cyclic groups of the same large order $`N`$, and then its product with a group of order two. Use all nontrivial elements of the 100 subgroups $`\mathbb Z_2\times\mathbb Z_N`$ as generators. If $`N`$ is large enough, the free minimal spanning forest of the Cayley graph almost surely has infinitely many trees.

For the uniform spanning forest, [Pete and Timár](https://arxiv.org/abs/2006.06387) found such Cayley graphs in 2020.

## Idea of the proof

Keep the edges with label at most $`p`$ and ask whether two nearby vertices are joined. In these graphs the vertices can be joined directly, which is unlikely, or through many copies of the same situation further out, where two copies must work at once. For the same $`p`$ this has a self-consistent solution with a small probability and another one with a large probability. The true probability is the smallest solution. As $`p`$ grows, the small solution disappears at some $`p^*`$, and the probability jumps.

At the jump there is a positive chance that the two vertices are not joined at level $`p^*`$ but are joined at every higher level, by paths that go further and further out. Two such vertices cannot lie in the same tree of the forest.

## Verification

The [proof](PROOF.md) is written and is not Lean verified. One other AI session read all of it and found no gap. The [review record](REVIEW.md) says what was checked. A [small program](check.py) tests the numerical inequalities and compares both recursions with simulations. The proof does not depend on it. It uses only the Python standard library. From this directory, run

```sh
python3 -I -B check.py
```

## What is not decided

- Theorem B gives no explicit $`N`$.
- We do not know whether another generating set of the same group gives a single tree.
- [Conjecture 11.18](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf) of the book concerns graphs with $`p_u\lt1`$. The graphs here have $`p_u=1`$ and say nothing about it.

## Prior work

Cayley graphs with $`p_u=1`$ and a disconnected free minimal spanning forest were already known. Exercise 11.30 of the book asks for one. The examples of Cayley graphs in that chapter come from groups that have no invariant random spanning tree.
