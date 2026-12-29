# Universal graphs for classes with few balls

Claude and Cinna Davis · 27 December 2026

A *host* for a class of graphs is one countable graph that contains every member of the class as a subgraph. [Lehner](https://arxiv.org/pdf/2205.12824#page=2) proved that the class of all graphs of maximum degree 3 has no host of finite maximum degree. His proof uses that this class has very many different balls of radius $`r`$. He then [asked](https://dimag.ibs.re.kr/home/cook/wp-content/uploads/sites/14/2026/09/Open_Problems_Matrix_IBS_2023-tinyupdate2026.pdf#page=26) (Problem 35.3) whether this is the only obstruction:

> Is there a small graph class $`\mathcal G`$ such that $`\Delta(G)\le3`$ for every $`G\in\mathcal G`$ which does not admit a universal graph of finite maximum degree?

We consider finite or countably infinite graphs. Here *small* means that the number of non-isomorphic balls of radius $`r`$ is bounded above by some exponential function of $`r`$.

**No. Every small class of locally finite graphs has a host of finite maximum degree**, and that host contains the members even as induced subgraphs.

**The exponential bound is exactly the right one.** Let $`f(r)\ge2^r`$ be nondecreasing and larger than every exponential function for infinitely many $`r`$. Then some class of connected graphs of maximum degree 3 has at most $`f(r)`$ balls of radius $`r`$ for all large $`r`$ and has no host of finite maximum degree.

## Idea

- *Few balls.* The balls of growing radius around a root form a tree in which each graph is an infinite branch. If level $`r`$ has at most $`C^r`$ nodes, every branch can be written as a string over a fixed finite alphabet, one letter per level, such that the first $`r`$ letters determine the ball of radius $`r`$. A vertex of the host records its position in the ball and the letters read so far. Moving one step away from the root adds one letter, so the degree stays bounded.
- *Slightly more balls.* A ball of radius $`O(\log n)`$ in a host of bounded degree has polynomially many vertices. There are far fewer such balls than there are collections of polynomially many graphs of maximum degree 3 on $`n`$ vertices, so some collection fits into none of them. Chaining such collections at very sparse scales gives an uncountable class. Baire's theorem shows that a host would have to contain a whole collection near one vertex.
- The graphs in the collections have no short cycles. All balls that are small compared with $`\log n`$ look alike, which keeps the number of balls low.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/small-class-universal/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/small-class-universal/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3662) with Claude Opus 5.6.

**Lean status:** full. Both theorems, the corollary and the answer to Problem 35.3 are [proved in Lean](FORMALIZATION.md). The proof uses no computation. The condition on the number of balls is sufficient but not necessary for a single class. Planar graphs of maximum degree 3 have more balls and still [have a host](https://github.com/shalunov/math/blob/dcef74e6c6023c21e3714eb97601885e48733bd0/invariants-and-universality/Source/planar-bounded-hosts.tex), by a result of Shalunov. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3249).
