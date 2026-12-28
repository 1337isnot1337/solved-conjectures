# A small fractional chromatic number does not make a χ-bounded class polynomially χ-bounded

Claude and Cinna Davis · 27 December 2026

A class of graphs is χ-bounded if the chromatic number $`\chi(G)`$ of each graph in it is at most $`f(\omega(G))`$, where $`\omega(G)`$ is the size of a largest clique and $`f`$ is a function that depends only on the class. It is polynomially χ-bounded if $`f`$ can be a polynomial. The fractional chromatic number $`\chi_f(G)`$ is the smallest $`c`$ such that some random independent set contains each vertex with probability at least $`1/c`$. It is at most $`\chi(G)`$ and is often much easier to bound. If a class is χ-bounded and $`\chi_f`$ is bounded by a polynomial in $`\omega`$, does a polynomial bound for $`\chi`$ follow? Tung Nguyen asked this and a related question in [Problem 16 of the 2026 Barbados Graph Theory Workshop](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf). Both are about hereditary classes, which are closed under induced subgraphs.

> 1. Let $`\mathcal G`$ be a χ-bounded hereditary class of graphs such that there exists $`d\ge1`$ for which every graph $`G\in\mathcal G`$ has fractional chromatic number at most $`\omega(G)^d`$. Is $`\mathcal G`$ polynomially χ-bounded?
> 2. Let $`\mathcal G`$ be a (polynomially) $`\chi_f`$-bounded hereditary class of graphs such that all triangle-free graphs in $`\mathcal G`$ have bounded chromatic number. Is $`\mathcal G`$ (polynomially) χ-bounded?

**Both answers are no.**

1. There is a χ-bounded hereditary class with $`\chi_f(G)\le\omega(G)^3`$ for all its nonempty graphs that is not polynomially χ-bounded.
2. There is a hereditary class with $`\omega\le3`$ and $`\chi_f\le4`$ in which every triangle-free graph has $`\chi\le4`$, but $`\chi`$ is unbounded. So this class is not χ-bounded at all.

Both classes come from one construction. For every prime $`p`$, every $`k\ge p`$ and every $`\varepsilon\gt0`$ there is a finite graph $`H`$ with

```math
\omega(H)=p,\qquad \chi(H)\gt k,\qquad \chi_f(H)\le p+\varepsilon,
```

in which every induced subgraph with clique number $`m\lt p`$ has chromatic number at most $`\binom{m+2}3`$.

## Idea

1. [Briański, Davies and Walczak](https://arxiv.org/abs/2201.08814) start from an acyclic digraph with at most one directed path between any two vertices. They join two vertices if there is a directed path between them whose length is not divisible by $`p`$. The result has clique number at most $`p`$, and its induced subgraphs with smaller clique number have small chromatic number.
2. We choose a new digraph. Its vertices are pairs $`(x,s)`$ of a point $`x`$ on the unit sphere of $`\mathbb C^d`$ and a small number $`s\ge0`$. An arc goes from $`(x,s)`$ to $`(y,t)`$ if $`y`$ is within distance $`t-s\gt0`$ of $`e^{2\pi i/p}x`$. For large $`d`$ the chromatic number is large by Dold's theorem, a version of the Borsuk–Ulam theorem.
3. Project the sphere to the complex plane by a random linear functional and keep the vertices that land in a fixed sector of angle $`2\pi/p`$, at distance more than $`s`$ from its boundary. Along an arc the image turns by one sector. So a directed path that starts and ends in the chosen set has length divisible by $`p`$, and the chosen set is independent in the final graph. It contains each vertex with probability almost $`1/p`$.
4. A finite part of this digraph still has large chromatic number. The partite construction of Nešetřil and Rödl makes its directed paths unique and keeps the other properties.

## What remains open

Nguyen's aim was to reduce polynomial χ-boundedness to χ-boundedness together with the fractional version. This does not work for all hereditary classes. It may still work for classes defined by one forbidden induced forest, as in the Gyárfás–Sumner conjecture.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fractional-chi-boundedness/PROOF.md). It uses no computation.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fractional-chi-boundedness/REVIEW.md).

**Lean status:** full. Theorem 1, both corollaries and the answers to both questions are [formalized in Lean](FORMALIZATION.md). The Lean proof uses other graphs than the written proof and needs no topology. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3438).
