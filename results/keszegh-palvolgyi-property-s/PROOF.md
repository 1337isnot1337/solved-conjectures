# A counterexample to Property S implying Property B

A directed hyperedge is a set split into a head and a tail. In [Keszegh and Pálvölgyi’s Conjecture 5](https://arxiv.org/pdf/2205.11271#page=4), Property S has two conditions.

1. Each edge has strictly more tail vertices than head vertices.
2. If two edges meet in one vertex, that vertex is in the head of at least one of them.

Property B means there is a vertex two-coloring with no monochromatic edge. We use finite hypergraphs. All the heads and tails below are nonempty.

**Theorem.** There is a directed hypergraph on $481$ vertices with Property S and without Property B. Its edge sizes are between $3$ and $163$. Moreover, for every $`r\ge 26\,569`$ there is an $r$-uniform directed hypergraph with Property S and without Property B.

The idea is to encode five bits by majorities in disjoint blocks. Each row of a small table forces an edge when certain bits agree. The main difficulty is assigning the tails. We arrange that when two opposite rows meet at only one point, they use complementary ranges of ranks at that point.

## Ten rows

The five blocks are called $A,B,C,D,E$. Use the following parameters.

| Block | $A$ | $B$ | $C$ | $D$ | $E$ |
| --- | --- | --- | --- | --- | --- |
| $m$ | 74 | 48 | 57 | 23 | 39 |
| Block size $2m-1$ | 147 | 95 | 113 | 45 | 77 |

There are four additional points, a point $p$ and the vertices of a cyclically directed triangle $Q$. These give $477+4=481$ vertices in all.

For each directed pair $u\to v$ in $Q$ include the edge with vertices $p,u,v$, tails $p,u$ and head $v$. If a two-coloring avoids these three edges, the majority color of $Q$ is opposite the color of $p$. Call the color of $p$ zero and the majority color of $Q$ one.

The rest of the edges are given by the table. A dash omits the block. A number, **including zero**, means choose any $m$ points of the block and use the indicated number of them as tails. A row of sign zero also takes $p$ as a head. A row of sign one also takes any directed pair of $Q$, using the initial point as a tail and the terminal point as a head. Include every choice.

| Row | Sign | $A$ | $B$ | $C$ | $D$ | $E$ | Size | Tails |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 0 | 48 | 14 | – | – | – | 123 | 62 |
| 2 | 1 | 26 | – | 40 | – | – | 133 | 67 |
| 3 | 1 | 26 | – | – | 23 | – | 99 | 50 |
| 4 | 1 | – | 34 | – | 2 | – | 73 | 37 |
| 5 | 0 | 0 | – | 57 | 21 | – | 155 | 78 |
| 6 | 0 | – | 48 | 17 | 0 | – | 129 | 65 |
| 7 | 1 | 74 | 0 | – | – | 7 | 163 | 82 |
| 8 | 0 | – | – | 17 | – | 32 | 97 | 49 |
| 9 | 1 | – | 34 | 0 | – | 39 | 146 | 74 |
| 10 | 0 | 48 | – | – | 21 | 0 | 137 | 69 |

The last two columns give a strict tail majority in every row. It remains to specify *which* points are tails.

## Consistent ranks at a singleton

In a block $X$ of size $2m-1$, form a bipartite graph with a left and a right copy of all $m$-subsets of $X$. Join a left set to a right set if their intersection has size one. For a given set $S$ and point $x\in S$ its unique neighbor meeting it just at $x$ is

```math
(X\setminus S)\cup\{x\}.
```

This holds on either side, so the graph is $m$-regular. Partition its edges into $m$ perfect matchings. Indeed, in any positive-degree regular bipartite graph, counting edges from a set into its neighborhood gives Hall’s condition. The parts have equal size, so removing a perfect matching leaves another regular bipartite graph and we can repeat.

Number the matchings $1,\ldots,m$. At each set $S$ give $x\in S$ the number of the matching that joins $S$ to its unique neighbor for $x$. These numbers are a permutation of $1,\ldots,m$. If a left and right set meet only at $x$, their ranks for $x$ agree because they use the very same bipartite edge.

Use the left copy for sign zero and the right copy for sign one. If the table asks for $a$ tails in a block, use the $a$ **lowest** ranks for sign zero and the $a$ **highest** ranks for sign one. Everything else in the chosen set is a head. Use one fixed factorization per block for every row. The side matters even if the same underlying subset is used by both signs.

## Checking intersections

Any two $m$-subsets of the same block meet. Thus two rows using two common blocks cannot meet at a singleton. The table below lists every pair of opposite signs sharing exactly one block, with the common block in parentheses. In each case the two tail counts there sum to that block's $m$.

| Sign-zero row | Sign-one rows and common blocks |
| --- | --- |
| 1 | 2 (A), 3 (A), 4 (B), 9 (B) |
| 5 | 4 (D), 7 (A), 9 (C) |
| 6 | 2 (C), 3 (D), 7 (B) |
| 8 | 2 (C), 7 (E) |
| 10 | 2 (A), 4 (D), 9 (E) |

Opposite signs share no additional points outside the blocks. At a singleton the common rank cannot lie in both tail ranges. This handles all intersections across signs.

Two sign-zero edges both contain $p$ as a head. Two sign-one edges both contain pairs of $Q$. Two such pairs are identical or meet in a vertex that is terminal in one pair and initial in the other. Thus any singleton meets the requirement, including between choices of one row.

Two of the initial triples share $p$ and at least one triangle vertex. A triple meets a sign-zero edge at $p$, a head of that edge. A singleton with a sign-one edge is handled by the same directed triangle rule. This proves Property S.

## Why two colors fail

Suppose there is a proper two-coloring. As above $p$ has color zero and some pair in $Q$ has color one at both ends. Write $a,b,c,d,e$ for the respective majority bits of $A,B,C,D,E$. In a block there are at least $m$ points of its majority color. If all blocks used by any row have that row's sign, choosing points of the majority color gives a monochromatic edge. Thus every row must be avoided.

- If $a=1$, rows 2 and 3 force $c=d=0$. Row 8 then forces $e=1$, and row 7 forces $b=0$. Now row 6 has all its bits zero.
- If $a=0$, row 1 forces $b=1$, then row 4 forces $d=0$. Row 5 forces $c=1$, and row 9 forces $e=0$. Now row 10 has all its bits zero.

Both cases are impossible. This proves the finite counterexample.

## Uniform counterexamples

More generally, suppose a finite counterexample has maximum edge size $D$. Fix $r\ge D^2$. For every occurring size $d$ write

```math
r=s_d d+b_d,\qquad 0\le b_d\lt d.
```

Take $1+2\sum_d s_d$ disjoint copies of the vertex set with its original directed edges available as building blocks. For each $d$ include as a new edge the union of $s_d$ original edges of size $d$ from distinct copies, plus any $b_d$ points from one further copy if $b_d>0$. Keep the original head and tail designations on the whole edges. All extra points are heads.

The tail surplus is at least $s_d-b_d>0$ since $s_d\ge d$. A singleton involving an extra point meets the head requirement automatically. Every other singleton comes from two whole edges in a shared copy and inherits Property S. If a set had multiple descriptions, retaining just one would suffice, since these checks apply to every pair of descriptions.

Every two-coloring gives a monochromatic original edge in each copy. Choose one per copy and record its size and color. For some size $d$ at least $s_d+1$ copies have the same record, or else the number of copies would be at most $2\sum_d s_d$. Their chosen edges supply the whole edges and, when needed, the $b_d$ extra points of the same color. Hence the new hypergraph has no proper two-coloring.

Apply this to $D=163$. The sufficient threshold $`163^2=26\,569`$ is not claimed to be optimal.
