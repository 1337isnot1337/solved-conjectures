# A sharp gap for the one-intersection graph

For a hypergraph $H$, let $H^{[1]}$ be the graph on its edges in which adjacency means intersection in exactly one vertex. A weak proper coloring of $H$ assigns colors to the vertices so that no edge is monochromatic. Write $\chi(H)$ for the least number of colors in such a coloring.

[Gyárfás, Riasanovsky and Sherman-Bennett, Question 9](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=4) asks if $\chi(H)\le\chi(H^{[1]})$ for every $r$-uniform hypergraph with $r\ge3$ for which $H^{[1]}$ has an edge. Their Theorem 10 gives the inequality for triples.

**Theorem.** For every odd $k\ge3$ and every even $r=2s\ge4$, there is a finite $r$-uniform hypergraph with

```math
\chi(H^{[1]})=k,\qquad \chi(H)=k+1.
```

This disproves the proposed inequality and gives the counterexample requested in [Blázsik and Lemons, Problem 3.3](https://arxiv.org/pdf/2406.12118v1#page=5), where the minimum edge size is three.

## The first example

Take ten disjoint blocks, each with positions $0,1,2,3$. Split the six pairs of positions into the three perfect matchings below.

| Label | First pair | Second pair |
| --- | --- | --- |
| A | 01 | 23 |
| B | 02 | 13 |
| C | 03 | 12 |

Take as a hyperedge any two pairs from different blocks with the same label. There are $40$ vertices and $\binom{10}{2}\cdot3\cdot4=540$ hyperedges.

Two A-edges intersect in whole A-pairs, and likewise for B and C. Thus the labels properly color the one-intersection graph. Yet in any three-coloring of the vertices, each block has a monochromatic pair. Recording its label and its color gives only nine possible records for ten blocks. Two blocks with the same record give a monochromatic hyperedge.

## All parameters

Give each of

```math
N=(s-1)k^2+1
```

disjoint blocks $k+1$ vertices. In each block label the pairs of the complete graph by $k$ perfect matchings. Explicitly, use vertices $`\{\infty\}\cup\mathbb Z/k\mathbb Z`$ and for label $a$ use

```math
\{\infty,a\},\qquad
\{a-d,a+d\}\quad(1\le d\le (k-1)/2).
```

These pairs cover each vertex once for each label. A pair of finite vertices determines its unique label by its midpoint modulo $k$, since $2$ is invertible. No primality assumption is needed.

An edge of $H$ consists of $s$ pairs with one common label, one pair in each of $s$ different blocks. Each edge has size $2s$ and its label is determined by its pair in any occupied block.

**The one-intersection graph.** For each label, the union of its matchings over the blocks is a matching. Two edges of that label therefore meet in an even number of vertices. Conversely, fix a vertex in the first block and take the pair through it of each label. Extend each pair to an edge using $s-1$ further blocks, all distinct across the $k$ labels. This is possible because $N-1\ge k(s-1)$. These $k$ edges meet pairwise exactly at the fixed vertex. The label coloring and this clique prove $\chi(H^{[1]})=k$.

**The hypergraph.** In any vertex coloring with $k$ colors, choose a monochromatic pair from each block. There are $k^2$ possible combinations of matching label and vertex color. At least $s$ chosen pairs have the same combination. Their union is a monochromatic edge. Giving the vertices within every block $k+1$ distinct colors proves the reverse bound.

In fact $N$ is the first number of blocks that forces the gap in this construction. On $N-1$ blocks, use every combination of label and color exactly $s-1$ times. In a block assigned $(a,c)$, give both ends of a single pair of label $a$ color $c$ and give the other $k-1$ vertices the other colors bijectively. No combination occurs in $s$ blocks.

## Chromatic Ramsey consequence

Let $S_2^r$ consist of two $r$-edges meeting in one vertex. Under [Definition 1 of the original paper](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=3), its chromatic Ramsey number for $k$ colors is the least attainable chromatic number $m$ such that every $m$-chromatic $r$-uniform host has a monochromatic copy in every $k$-coloring of its edges. For the parameters in the theorem,

```math
\chi(S_2^r,k)=k+2.
```

The matching labels on our host of chromatic number $k+1$ avoid the specified pair. To see the lower bound for the exact-chromatic-number convention, delete vertices one at a time, retaining edges entirely on the remaining vertices. Each deletion lowers the chromatic number by at most one, since restoring one vertex needs at most one new color. Thus for each $2\le m\le k+1$ we reach an $m$-chromatic example inheriting the avoidance property. If all $k$ edge colors must occur, add a disjoint isolated $r$-edge for each missing color. This changes neither the chromatic number nor the avoidance property.

For completeness, suppose a host has an edge coloring with $k$ colors avoiding a monochromatic copy. Greedily color its vertices. When coloring a vertex, a color is forbidden if an incident edge has all its remaining vertices already in that color. Edges witnessing two different forbidden colors meet only at the current vertex, so must have different edge colors. At most $k$ colors are forbidden. This gives a proper vertex coloring with $k+1$ colors and proves the upper bound, also a case of Proposition 6 of the paper.

The construction uses odd $k$ and even $r$. It leaves [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5) about even one-intersection chromatic number untouched. It gives no conclusion for odd uniformities greater than three.
