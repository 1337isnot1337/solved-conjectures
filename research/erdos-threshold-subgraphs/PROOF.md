# The sharp threshold subgraph bound above Mantel’s theorem

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The constant and the two edge cutoffs

Let $`G`$ be a finite simple graph with $`n`$ vertices and $`m`$ edges. Write $`\tau(G)`$ for the largest **number of edges** in a threshold subgraph. We may discard edges of $`G`$. A graph is threshold if its vertices have nonnegative integer labels and there is a nonnegative integer $`R`$ such that a vertex set contains an edge exactly when its labels sum to more than $`R`$.

P. Erdős, A. Gyárfás, E. T. Ordman and Y. Zalcstein ask for the constants in their bounds for dense graphs. Their threshold bound has the form $`\tau(G)>(1+c)n/2`$ under $`m\ge n^2/4+1`$. See *The size of chordal, interval and threshold subgraphs*, Combinatorica **9** (1989), 245–253, <https://doi.org/10.1007/BF02125893>, pp. 245–246, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=2>.

Let $`F_+(n)`$ be the minimum of $`\tau(G)`$ under that hypothesis and $`F_{>}(n)`$ its minimum under $`m>n^2/4`$. The least admissible edge counts are $`\lceil n^2/4+1\rceil`$ and $`\lfloor n^2/4\rfloor+1`$, respectively. They differ by one for odd $`n`$ and agree for even $`n`$. Deleting edges cannot increase $`\tau`$, so either minimum can be taken at its least admissible count.

**Theorem.** For $`n\ge4`$,

```math
\left\lceil\frac{2n+2}{3}\right\rceil
\le F_{>}(n)\le F_+(n)\le \left\lceil\frac{2n}{3}\right\rceil+2.
```

Also $`F_{>}(3)=3`$. Thus the sharp constant is $`c=1/3`$ for either cutoff.

In fact, write $`d_u=|N(u)|`$ for the degree in $`G`$, $`b_{uv}=|N(u)\cap N(v)|`$ and $`Q=\sum_u d_u^2`$. Take $`\varepsilon=0`$ if $`3\mid n`$ and $`\varepsilon=1`$ otherwise. Whenever $`m>n^2/4`$ we have

```math
\tau(G)\ \ge\ M:=\max_{(u,v)}(d_u+b_{uv})
\ \ge\ \frac Qm-\frac{n-\varepsilon}{3}
\ \ge\ \frac{4m}{n}-\frac{n-\varepsilon}{3}, \tag{1}
```

where both orientations of each edge are allowed. In particular the degree and the number of triangles must come from the same edge.

**The printed boundary.** Theorem 4.3 on p. 249 prints $`m\ge n^2/4`$ and $`\tau(G)\ge(1+c)n/2`$ with $`c>0`$, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=5>. At equality this fails. A maximum-degree star gives at least $`2m/n\ge n/2`$ edges, and for even $`n`$ the balanced complete bipartite graph gives exactly $`n/2`$ by §2, as observed on p. 245. The best uniform $`c`$ in the printed weak inequality is zero.

## 2. A star and the triangles on one edge

Fix an oriented edge $`(u,v)`$. Keep every edge at $`u`$ and the edges from $`v`$ to their $`b=b_{uv}`$ common neighbours. The two lists are disjoint. There are $`p=d_u-1-b`$ leaves other than $`v`$ adjacent only to $`u`$. Set

```math
R=p+b(p+1)+1.
```

Give $`u,v`$ labels $`R,R-p`$, the $`p`$ leaves label 1, the common neighbours label $`p+1`$ and all other vertices label 0. Every kept edge weighs more than $`R`$. An independent set containing $`u`$ weighs at most $`R`$, one containing $`v`$ at most $`R-p+p`$, and one avoiding both at most $`R-1`$. This proves $`\tau(G)\ge M`$.

If $`G`$ is $`K_4`$-free and has an edge, then $`\tau(G)=M`$. In a nonempty threshold subgraph a vertex $`u`$ of largest label sees every other nonisolated vertex, by applying the definition to pairs. If no edge remains on deleting $`u`$, there are at most $`d_u\le M`$ edges. Otherwise take a vertex $`v`$ of largest remaining label. It sees every other vertex still incident with an edge, and $`uv`$ was an edge. Any edge surviving both deletions would form a $`K_4`$ with $`u,v`$. Hence every edge away from $`u`$ joins $`v`$ to a common neighbour of $`u,v`$. This is the root-edge argument of Lemma 2.5, p. 247, with the star case included, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=3>.

## 3. Counting each edge once

Put

```math
L=\max\left\{n,M+\frac{n-\varepsilon}{3}\right\},
\qquad s_{uv}=d_u+d_v-L.
```

Since $`|N(u)\cup N(v)|\le n`$, we have $`s_{uv}\le b_{uv}`$. We claim that in every triangle the three numbers $`s_{uv}/b_{uv}`$ sum to at most zero. All denominators there are positive.

Suppose $`uvw`$ has an edge $`uv`$ with $`s=s_{uv}>0`$, and write $`b=b_{uv}`$. Counting the union of the three neighbourhoods gives

```math
d_u+d_v+d_w\le n+b+b_{uw}+b_{vw}
\le n+b+2M-d_u-d_v.
```

The first inequality drops a nonnegative triple intersection. The second uses $`M`$ at $`u`$ and $`v`$ separately. Put $`h=M-d_u-b\ge0`$. Substituting $`d_u+d_v=L+s`$ gives

```math
-s_{uw}=L-d_u-d_w\ge h+2s+3L-3M-n\ge h+2s-\varepsilon.
```

The fractional part of $`L`$ is 0 or $`1/3`$, so $`s\ge2/3`$ and $`2s-\varepsilon\ge s/2`$. Since $`b_{uw}\le M-d_u=b+h`$ and $`0\lt s\le b`$,

```math
-\frac{s_{uw}}{b_{uw}}\ge\frac{h+s/2}{b+h}\ge\frac{s}{2b}.
```

Interchanging $`u,v`$ gives the other half. This proves the claim, including triangles with no positive term.

Each edge with $`b_{uv}>0`$ occurs in exactly $`b_{uv}`$ triangles. Every remaining edge has $`s_{uv}\le0`$. Summing the claim therefore gives

```math
Q-mL=\sum_{uv\in E(G)}s_{uv}\le0.
```

By Cauchy–Schwarz, $`Q/m\ge4m/n>n`$. Thus $`L>n`$, which proves (1). In particular $`3M>2n+\varepsilon`$. For $`3\nmid n`$ this gives $`3M\ge2n+2`$ by integrality, and for $`3\mid n`$ we even have $`3M\ge2n+3`$.

## 4. Examples at every order

Use a blow-up of the triangular prism. The classical example has row sizes $`k+1`$ and $`k-1`$ in each column. B. Bollobás and V. Nikiforov, *Books in graphs*, Example 5, credit C. S. Edwards and N. Khadžiivanov and V. Nikiforov, <https://arxiv.org/pdf/math/0405080#page=5>, <https://arxiv.org/pdf/math/0405080#page=12> and <https://arxiv.org/pdf/math/0405080#page=13>. We vary the six part sizes to hit the exact edge counts.

In two rows of three independent sets take sizes $`a_i`$ above and $`b_i`$ below, $`1\le i\le3`$. Join distinct sets in each row completely and join the two sets in each column completely. There are no other edges. A clique meeting both rows lies in one column, so the graph is $`K_4`$-free. Write

```math
A=\sum a_i,\quad B=\sum b_i,\quad e_i=a_i-b_i,\quad D=A-B.
```

Then $`A+B=n`$ and

```math
2m=A^2+B^2-\sum_i e_i^2,\qquad
4m-n^2=D^2-2\sum_i e_i^2.
```

Choose the differences $`e=(e_1,e_2,e_3)`$ as follows.

* For even $`n\ge4`$ use $`(2,1,1)`$, giving $`4m-n^2=4`$.
* For odd $`n\ge3`$ and $`F_{>}`$ use $`(1,1,1)`$, giving $`4m-n^2=3`$.
* For odd $`n\ge5`$ and $`F_+`$ use $`(1,2,2)`$, giving $`4m-n^2=7`$.

These are the least admissible counts. In column $`i`$ the degrees above and below are $`A-e_i`$ and $`B+e_i`$. The latter is no larger since $`2e_i\le D`$. A vertical edge has no common neighbour. For an edge in a row the common neighbours are exactly the unused part of that row. Thus the top row dominates the bottom, and provided all top parts are nonempty, §2 gives

```math
\tau(G)=M=A+\max_k(a_k-r_k),\qquad r_k=\min_{i\ne k} e_i.
```

Indeed, for unused part $`k`$ either of the other two parts can supply the first endpoint. To choose the sizes put

```math
A=(n+D)/2,\qquad t=\left\lceil\frac{A-\sum r_k}{3}\right\rceil,
\qquad e_k\le a_k\le t+r_k,\qquad b_k=a_k-e_k.
```

In the three cases $`r`$ is respectively $`(1,1,1),(1,1,1),(2,1,1)`$, and $`t`$ is at least $`1,0,1`$, respectively. Thus the intervals are nonempty. The lower endpoints sum to $`D\le A`$ and the upper endpoints to at least $`A`$, so we can fill the parts one vertex at a time to total $`A`$.

The resulting bounds $`M\le A+t`$ are, in the same order,

```math
\left\lceil\frac{2n+5}{3}\right\rceil,\qquad
\left\lceil\frac{2n+3}{3}\right\rceil,\qquad
\left\lceil\frac{2n+6}{3}\right\rceil.
```

This finishes the all-order bounds. The lower estimate exceeds $`2n/3`$ strictly, and these examples exclude every fixed larger leading coefficient.

## 5. Equality in the finite inequality

Use the Erdős–Faudree–Rousseau graphs from Example 4 of Bollobás and Nikiforov, <https://arxiv.org/pdf/math/0405080#page=5>. In a $`3\times k`$ array put $`t`$ vertices in each cell, with $`k\ge5`$ and $`t\ge1`$ integers. Join two vertices exactly when both their row and their column differ. The graph is tripartite and regular, with

```math
n=3kt,\qquad d=2(k-1)t>n/2,\qquad b_{uv}=(k-2)t
```

on every edge, since the common neighbours lie in the third row outside both used columns. By §2,

```math
\tau(G)=M=(3k-4)t=2d-n/3=Q/m-n/3=4m/n-n/3.
```

Thus all inequalities in (1) can be equalities. The correction for $`3\nmid n`$ can also be attained. The complement of the 7-cycle is 4-regular and $`K_4`$-free. Its edges at cyclic distance two or three have respectively two or one common neighbours. Hence $`\tau=M=6=8-(7-1)/3`$.
