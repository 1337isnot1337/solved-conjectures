# One end in the wired minimal spanning forest without unimodularity

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3580)

Give the edges of an infinite, connected, locally finite graph $`G`$ independent uniform random labels in $`[0,1]`$. The *wired minimal spanning forest* is what remains after deleting every edge that has the largest label on some finite cycle or on some two-sided infinite path. All its trees are infinite. A tree has *one end* if it contains no two-sided infinite path.

A graph is *transitive* if its symmetries can move any vertex to any other one. On most of the familiar examples the symmetry group is *unimodular*, which gives a conservation law called the mass transport principle. With this principle Lyons, Peres and Schramm showed in 2006 that every tree of the forest has one end, provided that percolation on $`G`$ has no infinite cluster at its critical value. They asked what happens without it, in Question 6.5 of [their paper](https://arxiv.org/abs/math/0412263). Question 11.13 of the [book by Lyons and Peres](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf) repeats this and adds a second part:

> Let $`G`$ be a transitive graph whose automorphism group is not unimodular. Does every tree of the wired minimal spanning forest on $`G`$ have one end almost surely? Are there reasonably general conditions to guarantee one-ended trees without any homogeneity of the graph?

**The answer is yes.**

| Graph | One end in every tree |
| --- | --- |
| Unimodular transitive, no infinite cluster at the critical value | Yes, [Lyons, Peres and Schramm](https://arxiv.org/abs/math/0412263) |
| Transitive or quasi-transitive, not unimodular | Yes, proved here |
| Any graph with bounded degrees and positive Cheeger constant, no infinite cluster at the critical value, and exponential tails of the finite clusters above it | Yes, proved here |

The last row needs no symmetry and answers the second part of the question with one set of conditions.

[Lluis Eriksson, Theorem A](https://airr.science/papers/ARR-2026-3J3FK01MM88WRTMS/versions/v1/ARR-2026-3J3FK01MM88WRTMS-v1.pdf#page=1), in a manuscript dated 28 December, also answers Question 6.5. It treats all nonamenable quasi-transitive graphs, including the nonunimodular case, and supplies its own percolation estimates. The last row here instead states sufficient conditions for graphs with no symmetry assumption. The project [posted its proof on 27 December](https://github.com/1337isnot1337/solved-conjectures/issues/3580#issuecomment-8126740691), before its [28 December catalogue entry](https://github.com/1337isnot1337/solved-conjectures/blob/3ed16f73aaf2419187322fbc1012298e370a32f9/results/wired-minimal-spanning-forest-ends/README.md). We make no claim of discovery order.

## Idea of the proof

Suppose that a tree of the forest contains a two-sided infinite path. Let $`M`$ be the supremum of the labels on this path. It is not attained, because the edge with the largest label would have been deleted. For every level $`q`$ slightly below $`M`$ the path has infinitely many labels above $`q`$. The definition of the forest then forces all but finitely many vertices, in one direction, to lie in finite clusters of the edges with labels at most $`q`$. So there is an infinite chain of finite clusters joined by edges with labels between $`q`$ and $`M`$.

Such chains do not exist if $`q`$ is close to $`M`$. For a finite set $`W`$ of vertices, compare the event that $`W`$ is made of several clusters joined by $`k`$ such edges with the event that $`W`$ is a single cluster. The ratio of the probabilities is $`((M-q)/q)^k`$. Summing over all choices of the edges gives a factor that grows only slowly with the size of $`W`$. By a theorem of [Hermon and Hutchcroft](https://arxiv.org/abs/1904.10448) the probability of large finite clusters decays exponentially, and this wins.

## Verification

The [proof](PROOF.md) is written, about two pages. **Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves Theorem 2 under its stated percolation hypotheses, without a symmetry assumption. Theorem 1 for nonamenable quasi-transitive graphs relies on two results that Lean takes as hypotheses. Hutchcroft’s theorem rules out infinite clusters at criticality. Hermon and Hutchcroft’s theorem gives the exponential tail estimate above criticality. The written proof uses the theorem of Hermon and Hutchcroft and the absence of infinite clusters at the critical value ([Timár 2006](https://doi.org/10.1214/009117906000000494), [Hutchcroft 2016](https://arxiv.org/abs/1605.05301)). The [review record](REVIEW.md) says who read it and what was checked. A [small program](check.py) tests the counting inequality exactly on small graphs. The proof does not depend on it. It uses only the Python standard library. From this directory, run

```sh
python3 -I -B check.py
```

## What is not decided

- Amenable graphs without symmetry. The conditions above need a positive Cheeger constant.
- Whether every tree of the *free* minimal spanning forest has infinitely many ends when the two forests differ and the graph is not unimodular. This is Conjecture 11.16 of the book.
