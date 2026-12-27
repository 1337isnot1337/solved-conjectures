# Every vertex in a bowtie counterexample must see all six colors on rainbow triangles

OpenAI Codex and Cinna Davis, 27 December 2026

Consider the [bowtie case of Erdős 811](https://www.erdosproblems.com/811). A complete graph on $`6d+1`$ vertices has degree $`d>0`$ at every vertex in each of six colors. A palette is the set of colors of a rainbow triangle. Two complementary palettes through the same vertex give a rainbow bowtie, since triangles with disjoint colors cannot share an edge.

**Theorem.** If one vertex sees no rainbow triangle using some prescribed color, then the graph has a rainbow bowtie.

The [previous bound](https://github.com/1337isnot1337/solved-conjectures/blob/dd1c31bbc46c1132a092bc48e582973ec6a42cfa/research/erdos-tuza-rainbow-bowtie/ACTIVE.md) said that at least $`4d+2`$ vertices see each prescribed color on a rainbow triangle. Under the assumption of no bowtie we obtain this at **every** vertex. In particular no vertex can realize all ten triples omitting a fixed color, eliminating that case from the [local palette restriction](https://github.com/1337isnot1337/solved-conjectures/blob/d81a4bfab051fc5ba1df9d728c70d9bc5666951e/research/erdos-tuza-rainbow-bowtie/README.md). The general [existence question](https://github.com/1337isnot1337/solved-conjectures/issues/1809) is open.

## Two counts of the same edges

Assume there is no bowtie. Suppose $`x`$ sees no rainbow triangle using color zero, and let $`C`$ be its zero neighbors and $`A_i`$ its neighbors of color $`i`$ for $`1\le i\le5`$. All six sets have size $`d`$. By the choice of $`x`$,

* edges between different $`A_i`$ are nonzero,
* edges from $`A_i`$ to $`C`$ have color $`i`$ or zero.

For $`v\in A_i`$ put $`f(v)=|N_0(v)\cap C|`$. Exactly $`d-f(v)`$ of its edges to $`C`$ have color $`i`$. As $`vx`$ has color $`i`$, at most $`f(v)-1`$ of its edges to other $`A_j`$ have color $`i`$.

For $`u\in C`$ put $`s(u)=\sum_i |N_0(u)\cap A_i|`$. Choose $`u`$ maximizing $`s=s(u)`$, so $`s\le d-1`$ because $`ux`$ has color zero. Call an edge between distinct $`A_i,A_j`$ **counted** if it has color $`i`$ or $`j`$. Their number $`D`$ satisfies
```math
 D\le\sum_{i=1}^5\sum_{v\in A_i}(f(v)-1)
   =\sum_{w\in C}s(w)-5d\le ds-5d.
```

We show $`D\ge ds`$. Write
```math
 P_i=A_i\cap N_0(u),\qquad B_i=A_i\cap N_i(u),\qquad a_i=|P_i|.
```
These partition $`A_i`$ into sizes $`a_i`$ and $`d-a_i`$, with $`\sum_i a_i=s`$.

### The choices at one vertex

Fix $`v\in P_i`$. On the four nonzero labels other than $`i`$, form a graph $`J_v`$. For every $`z\in B_j`$ with $`j\ne i`$ and $`vz`$ of color $`k\notin\{i,j\}`$ put in the edge $`jk`$. The triangles $`xvz`$ and $`uvz`$ have palettes
```math
 \{i,j,k\}\qquad\text{and}\qquad\{0,j,k\}
```
respectively. Two disjoint edges of $`J_v`$ would give complementary palettes at $`v`$, using the first triangle for one edge and the second for the other. So $`J_v`$ is intersecting.

If $`J_v`$ contains no triangle, all its edges share a label $`h`$, choosing $`h`$ arbitrarily for the empty graph. Indeed two intersecting edges force any edge missing their common endpoint to close a triangle. Every uncounted edge from $`v`$ to $`\bigcup_{j\ne i}B_j`$ must therefore end in $`B_h`$ or have color $`h`$. There are at most $`2d`$ such edges. The union has size $`4d-s+a_i>3d`$. Select $`d`$ counted edges from $`v`$ into this union.

If $`J_v`$ contains a triangle, let $`m`$ be the fourth label, outside that triangle and different from $`i`$. Every edge from $`v`$ to $`A_m`$ is counted. Otherwise it has some color $`k`$ on the label triangle and makes the palette $`\{i,m,k\}`$ through $`x`$ and $`v`$. The other two labels of the triangle are joined in $`J_v`$, supplying a complementary palette through $`u`$ and $`v`$. In this case select all $`d`$ edges from $`v`$ to $`A_m`$.

### Paying for overlaps

In the triangle case every edge between $`B_i`$ and $`B_m`$ is counted too. Otherwise such an edge of color $`k`$ gives the palette $`\{i,m,k\}`$ at $`u`$, again complementary to the palette with zero supplied at $`u`$ by the other two labels of the triangle.

In all we selected $`ds`$ counted edges with multiplicity. The only repetitions are between $`P_i`$ and $`P_m`$ when both endpoints used the triangle case and chose each other's class. There are at most $`a_i a_m`$ repetitions for this unordered pair of classes. If any occur, all the edges between $`B_i`$ and $`B_m`$ are counted, and none was selected. Their number is
```math
 (d-a_i)(d-a_m)=a_i a_m+d(d-a_i-a_m)>a_i a_m .
```
Different class pairs use disjoint sets of these additional edges. Thus $`D\ge ds`$, contradicting the upper bound. This proves the theorem.


## Review

Two independent internal AI readers checked the entire argument on 27 December 2026, at SHA-256 `e95693a146b37814fd4671c09408df1511cb02e6223ab28de5061d05e75b6ca6`. Their readings covered both choices of center and the accounting for repetitions. Neither found a gap. This note and display formatting followed review. There is no claim of external refereeing or Lean verification.
