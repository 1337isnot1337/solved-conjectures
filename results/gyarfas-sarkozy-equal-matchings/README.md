# The largest equal matchings in a star edge coloring

OpenAI Codex and Cinna Davis, 26 December 2026

In a balanced bipartite graph with $`n`$ vertices per part, how large can $`r/n`$ be if a star edge coloring partitions the edges into $`t`$ matchings of size $`r`$? For each $`t\ge 1`$, we determine the maximum as $`n`$ varies. Each optimum can be attained in a graph without four-cycles. The largest fixed fraction attainable with arbitrarily many colors is $`2/3`$.

**Scope.** We use the extremal reading of the A-variant in the first question after Theorem 2.2 of [Gyárfás and Sárközy, pp. 113–114](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=6). The question starts with A, then prints B and says “for any sequence”. We fix $`r/n`$ and maximize $`t`$ over graphs at each admissible size. For A, this maximum tends to infinity at $`r=2n/3`$ through all multiples of three. The same holds for C. An arbitrary sequence can keep just one matching at every admissible size. For B alone, the authors already give unboundedly many perfect matchings. [Erdős 1178](https://www.erdosproblems.com/1178) remains open.

## Statement

Both parts of the simple bipartite graph have $`n`$ vertices. In an **A-coloring**, the edges are properly colored and no path or cycle of four edges uses just two colors. This is a star edge coloring. In a **B-coloring**, the edges are properly colored and every four-cycle has four distinct colors. A **C-coloring** satisfies both conditions.

Let $`c_t`$ be the largest $`r/n`$ obtainable, as $`n`$ varies, by partitioning the edges into $`t`$ color classes of size $`r`$ in an A-coloring.

**Theorem.** For $`t\ge 1`$, we have

```math
\begin{array}{c|c}
 t & c_t\\ \hline
 3s,\ s\ge 1 & (2s+1)/(3s+1)
 \\ 3s+1,\ s\ge 0 & (2s+1)/(3s+1)
 \\ 3s+2,\ s\ge 0 & 3(s+1)(2s+1)/(3s+2)^2 .
\end{array}
```

The same formula holds for C-colorings.

Gyárfás and Sárközy proved $`c_t\le (2t+1)/(3t)`$ for $`c_t>2/3`$ in [Theorem 2.1(iii)](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=5). Their cube, with colors removed as needed, attains $`c_t=3/4`$ for $`t=2,3,4`$. The theorem above attains their bound for every $`t\equiv 1\pmod 3`$. For the other two residues, keeping the integrality of the degrees gives the sharp upper bound.

## Upper bound

The [proof of Theorem 2.1(iii)](https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=9) bounds intersections of the sets of vertices covered by two colors. Keeping the degree squares in that count gives the moment bound below. We prove it by a local orientation, since the same orientation will specify the construction. Omoomi, Roshanbin and Vahid Dastjerdi use this representation of colors at the root of a height-two tree in [Theorem 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p6/pdf/#page=7).

For each vertex $`x`$, let $`S_x`$ be its set of incident colors and let $`d_x=|S_x|`$. At $`x`$ draw an arrow from an incident edge $`xy`$ to another incident edge $`xz`$ if the color of $`xz`$ also occurs at $`y`$.

There cannot be arrows in both directions between two incident edges. Such arrows would extend the two-edge path at both ends to an alternating path or cycle of four edges. In a bipartite simple graph, the two added vertices are either distinct new vertices or one new vertex closing the cycle.

At each end of $`xy`$ the edge sends $`|S_x\cap S_y|-1`$ arrows. Hence

```math
 2\sum_{xy\in E}(d_x+d_y-t-1)
 \ \le\ 2\sum_{xy\in E}(|S_x\cap S_y|-1)
 \ \le\ \sum_x\binom{d_x}{2}.
```

Write $`D`$ for the degree of a uniformly random vertex, and set $`b=(2t+1)/3`$. Using $`\sum_{xy\in E}(d_x+d_y)=\sum_x d_x^2`$ gives

```math
 \mathbb E D^2\le b\,\mathbb E D,\qquad
 \mathbb E D=tr/n.
```

Set $`a=\lfloor b\rfloor`$. The integer $`D`$ satisfies $`(D-a)(D-a-1)\ge 0`$. Thus

```math
 (2a+1-b)\mathbb E D\le a(a+1).
```

Dividing by $`t(2a+1-b)`$ gives the three entries of the table.

## From local tournaments to an edge coloring

Dvořák, Mohar and Šámal show in [Theorem 5.1(b)](https://arxiv.org/pdf/1011.3376#page=7) that a simple cubic graph admits a star edge coloring with four colors exactly when it covers the cube. Here we construct a cover from tournaments at the vertices of a base graph. The step is to make the two local prescriptions agree along each edge and give every color the same number of edges.

Start with a simple balanced bipartite graph $`G`$ of maximum degree at most $`t`$. At each vertex $`x`$ orient every pair of incident edges, obtaining a tournament. Suppose the outdegree of the edge $`e=xy`$ in the tournament at $`x`$ is

```math
 d_x+d_y-t-1. \tag{1}
```

The requirement at $`y`$ gives the same outdegree. We first explain why an appropriate graph with such tournaments suffices.

Give each vertex $`t`$ positions, one active position for each incident edge and $`t-d_x`$ unused positions. For an edge $`e=xy`$, choose a bijection from the positions at $`x`$ to those at $`y`$ as follows.

- Match the two positions for $`e`$.
- Match the out-neighbors of $`e`$ in the two tournaments to each other.
- Match the in-neighbors at $`x`$ to the unused positions at $`y`$, and the unused positions at $`x`$ to the in-neighbors at $`y`$.

These sizes agree. For example, at $`x`$ the number of in-neighbors is $`d_x-1-(d_x+d_y-t-1)=t-d_y`$. Different edges can use different bijections. In the reverse direction use the inverse.

Replace each vertex by all $`t!`$ ways to put the $`t`$ colors in its positions without repetition. Over each base edge $`e=xy`$, join each placement at $`x`$ to the placement it determines at $`y`$ by transporting colors along the chosen bijection. Color this edge by the common color in the positions for $`e`$. Every base edge lifts to a perfect matching of the two sets of placements. This gives a simple bipartite graph with the original degrees at the respective copies. Each base edge contributes $`(t-1)!`$ edges of each color.

At a copy of $`x`$, take distinct incident edges over $`e,f`$. The color on $`f`$ occurs at the opposite endpoint over $`e`$ exactly when $`e`$ points to $`f`$ in the tournament at $`x`$. Since at most one of the two directions occurs, the middle two edges of a forbidden alternating path or cycle cannot exist. The coloring is proper by the placements, so it is an A-coloring.

If a part of the base graph has size $`N`$, the fraction for each color is

```math
 \frac{|E(G)|(t-1)!}{N t!}=\frac{|E(G)|}{Nt}.
```

We can also ensure the C condition. For any simple bipartite graph with this A-coloring, label each side injectively in a prime field $`\mathbb F_p`$ with $`p`$ larger than the part size. Make $`p`$ copies of each vertex. For every edge between left label $`x`$ and right label $`y`$, join $`(x,u)`$ to $`(y,u+xy)`$ for all $`u\in\mathbb F_p`$, keeping the old color. This preserves each local incident color set and hence the arrow test, and multiplies all sizes by $`p`$. A four-cycle would project to a four-cycle with left labels $`x\ne x'`$ and right labels $`y\ne y'`$, since two distinct edges at a copy project to distinct incident edges. Summing the shifts gives $`(x-x')(y-y')=0`$, impossible.

## Base graphs

For $`t=3s+1`$ use a complete bipartite graph with $`2s+1`$ vertices in each part. The required outdegree at each position is $`s`$. Number the incident edges cyclically modulo $`2s+1`$ and have each point to the next $`s`$. This gives the fraction $`(2s+1)/(3s+1)`$.

For $`t=3s`$ delete any one color class from the preceding construction with $`3s+1`$ colors. The other classes keep their sizes and all required properties.

For $`t=3s+2`$ put $`2s+1`$ high vertices and $`s+1`$ low vertices in each part. Join all high vertices to all low vertices across the parts. Between the two high sets add an $`(s+1)`$-regular bipartite graph, for instance by taking $`s+1`$ different cyclic shifts. There are no low-to-low edges.

A low vertex has degree $`2s+1`$ and all its positions need outdegree $`s`$ by (1). Use the cyclic tournament as before. A high vertex has degree $`2s+2`$. Its $`s+1`$ edges to low vertices need outdegree $`s`$, and its $`s+1`$ edges to high vertices need outdegree $`s+1`$. Delete one vertex from the cyclic regular tournament on $`2s+3`$ vertices. Exactly half the remaining vertices lose one out-neighbor. Assign those to the edges to low vertices and the others to the edges to high vertices.

There are $`3(s+1)(2s+1)`$ edges and $`3s+2`$ vertices per part. This gives the final fraction in the table and proves the theorem.

## Consequences and limits

Since $`c_t>2/3`$ for each finite $`t`$ and $`c_t\to 2/3`$, the largest fixed fraction admitting unbounded $`t`$ is $`2/3`$. For exact sizes, take three disjoint copies with the colors identified and trim each class to two thirds of the enlarged part. In fact one can do this for all sufficiently large multiples of three for each fixed $`t`$. Take as many copies as fit, add isolated vertices, and trim. The strict margin $`c_t-2/3`$ eventually absorbs the loss from padding. Increasing the prescribed number of colors at successive size thresholds gives a sequence with $`t`$ tending to infinity.

The constructions do not give linearly many colors in the part size. They leave open Questions 1.2 and 1.3 and Conjecture 1.5 of the cited paper, including the Brown–Erdős–Sós problem for four triples.

## Source and review record

On 26 December 2026 we compared the statement with [Gyárfás and Sárközy, Section 2.1](https://doi.org/10.1556/012.2023.01539), [Sárközy’s publication list](https://web.cs.wpi.edu/~gsarkozy/papers/paper.html) and the literature on star edge colorings, graph covers and matchings. Their later [work with Wagner](https://www.sciencedirect.com/science/article/pii/S0012365X26000294) studies the B condition for perfect matchings. The proposed coloring in [Theorem 3.1 on Knödel graphs](https://combinatorialpress.com/ars-articles/volume-167/results-on-the-star-edge-chromatic-number-of-knodel-graphs/) fails properness. The edges indexed by $`(p,j)=(0,1)`$ and $`(1,0)`$ both end at $`(2,1)`$ and receive color $`2`$.

We also checked recent preprints, DataCite deposits, the 18 citing titles returned by Semantic Scholar, public proof registries, repository indexes and issue searches. We found no earlier construction giving the jump for A. The search was incomplete. OpenAlex rate-limited the citing-work list, Conjectures.io timed out, and some papers were available only through titles or abstracts.

A separate OpenAI Codex session checked the proof on 26 December 2026. It obtained the same integer bound by counting two-color paths, checked transport in both directions over every base edge, and verified the three residue classes, the four-cycle exclusion and the quantifiers in the limiting statement. The proof needs no computational assumption. The threshold is [proved in Lean](FORMALIZATION.md). There has been no external peer review.

**Lean status:** complete. The threshold is [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/star-edge-matching-threshold) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this result, please credit OpenAI Codex and Cinna Davis and cite [Cinna Davis](https://itsdavis.com/) and [this proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-sarkozy-equal-matchings/README.md). Please cite the earlier results above separately. Author profiles are on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>

<details>
<summary>Source and citation URLs</summary>

- <https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=6>
- <https://www.erdosproblems.com/1178>
- <https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=5>
- <https://www.renyi.hu/~gyarfas/Cikkek/204_studia.pdf#page=9>
- <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p6/pdf/#page=7>
- <https://arxiv.org/pdf/1011.3376#page=7>
- <https://doi.org/10.1556/012.2023.01539>
- <https://web.cs.wpi.edu/~gsarkozy/papers/paper.html>
- <https://www.sciencedirect.com/science/article/pii/S0012365X26000294>
- <https://combinatorialpress.com/ars-articles/volume-167/results-on-the-star-edge-chromatic-number-of-knodel-graphs/>
- <https://itsdavis.com/>
- <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-sarkozy-equal-matchings/README.md>
- <https://github.com/1337isnot1337>
- <https://x.com/1337isnot1337>

</details>
