# Proper rainbow saturation after adjoining an isolated edge

OpenAI Codex and Cinna Davis, 27 December 2026

All graphs are finite and simple. Write $`G\Rightarrow H`$ if every proper edge-coloring of $`G`$ contains a rainbow copy of $`H`$. Incident edges must have different colors, and the edges of a rainbow copy must all have different colors. The palette is unrestricted. Copies are subgraphs, with no inducedness requirement. Write $`\sqcup`$ for disjoint union.

In the [definition of Lane and Morrison](https://arxiv.org/pdf/2409.15444v2#page=1), a properly rainbow $`H`$-saturated graph $`G`$ admits a proper coloring with no rainbow $`H`$, but $`G+e\Rightarrow H`$ for every missing edge $`e`$. The minimum number of edges in such a graph of order $`n`$ is $`\mathrm{sat}^*(n,H)`$. [Question 5.7](https://arxiv.org/pdf/2409.15444v2#page=19) asks whether an isolated edge in $`H`$ always makes this quantity bounded as $`n`$ varies.

**The answer is no.** For all sufficiently large $`k`$ and every host $`G`$,
```math
 G\Rightarrow K_k \quad\Longleftrightarrow\quad G\Rightarrow K_k\sqcup K_2 .
```
Thus exactly the same graphs are properly rainbow saturated for the two targets. In particular, for every $`n`$,
```math
 \mathrm{sat}^*(n,K_k\sqcup K_2)=\mathrm{sat}^*(n,K_k).
```
For each such fixed $`k`$ this grows linearly in $`n`$.

## Proof for one isolated edge

We use [Alon's Theorem 2.1](https://www.math.tau.ac.il/~nogaa/PDFS/degar3.pdf#page=2). For some absolute $`c>0`$ and every sufficiently large $`r`$, any graph with maximum degree at most $`cr^3/\log r`$ admits a proper edge-coloring without a rainbow $`K_r`$.

Suppose $`G\Rightarrow K_k`$. In any proper coloring fix a rainbow clique with vertex set $`Q`$ of size $`k`$. If no disjoint edge extends it to a rainbow $`K_k\sqcup K_2`$, every edge of $`G-Q`$ uses one of the $`\binom{k}{2}`$ clique colors. By properness,
```math
 \Delta(G-Q)\le\binom{k}{2}.
```
The same bound holds for $`G[Q]`$. Set $`r=\lceil k/2\rceil`$. For all sufficiently large $`k`$ the degree bound is at most $`cr^3/\log r`$. Recolor each of the two induced graphs by Alon's theorem with disjoint palettes, and give each edge between them its own fresh color. This proper coloring cannot contain a rainbow $`K_k`$, which would need at least $`r`$ vertices on one side. This contradicts the assumption on $`G`$. The converse follows by taking a subgraph.

The equivalence applies both to $`G`$ and to each $`G+e`$, proving the saturation assertion. For $`n\ge k`$ every vertex in a properly rainbow $`K_k`$-saturated graph has degree at least $`k-2`$. Indeed, add any missing edge in a fresh color to a proper coloring avoiding a rainbow $`K_k`$. A newly forced rainbow clique must contain that edge. This gives the lower bound $`(k-2)n/2`$. The upper bound $`O_k(n)`$ follows, for example, from [Lane and Morrison, Theorem 1.1](https://arxiv.org/pdf/2409.15444v2#page=3).

## How many components can be added?

**Extension theorem.** Fix an integer $`h\ge2`$. There is a constant $`b_h>0`$ such that the following holds for all sufficiently large $`k`$. Let $`F`$ be any graph with at most $`b_h k^3/\log k`$ vertices and with each component of order at most $`h`$. If $`G\Rightarrow K_k`$, then in **every** proper coloring of $`G`$, **every** rainbow $`K_k`$ extends to a rainbow $`K_k\sqcup F`$.

Consequently $`K_k`$ and $`K_k\sqcup F`$ have the same forcing hosts, the same properly rainbow saturated graphs and the same proper rainbow saturation numbers. The order $`k^3/\log k`$ is best possible even for matchings. We prove the extension in the rest of the paper. The preceding answer to Question 5.7 does not require it.

### A coloring lemma

We adapt the random coloring and repair argument of [Alon, Section 2](https://www.math.tau.ac.il/~nogaa/PDFS/degar3.pdf#page=3) to connected vertex sets with many edges. All logarithms are natural.

**Lemma.** Fix $`0\lt\eta\lt 1/2`$. There is $`a>0`$ such that for all sufficiently large $`k`$, every graph $`B`$ with maximum degree at most $`a k^3/\log k`$ has a proper coloring with the following property. No connected induced subgraph on at most $`k`$ vertices with at least $`\eta k^2`$ edges is rainbow.

**Proof.** Set $`D=\lceil a k^3/\log k\rceil`$ and $`N=16D`$. Choose $`a`$ sufficiently small in terms of $`\eta`$ as specified below. We may take $`k`$ so large that $`k^2\le D\le k^3`$. Give each edge an independent uniform initial color in $`\{1,\ldots,N\}`$. Mark every edge having an adjacent edge of the same initial color. Give each marked edge a distinct new color. This is proper.

Fix a vertex set $`X`$ as in the lemma and put $`M=e(B[X])`$. Partition its edges arbitrarily into two sets $`A,T`$ with $`b=|T|=\lfloor M/1000\rfloor`$. Expose all initial colors outside $`A\cup T`$. For each unexposed edge $`f`$, let $`S_f`$ be the initial colors absent on its exposed neighbors. At most $`2D`$ colors are excluded.

Next expose $`A`$. For each $`e\in T`$, let $`L_e`$ consist of the colors in $`S_e`$ appearing exactly once on $`A`$, on an edge $`f`$ disjoint from $`e`$ with that color also in $`S_f`$. If $`e`$ gets a color in $`L_e`$ which occurs only once on $`T`$, then $`e,f`$ keep their common color through the repair. Hence $`B[X]`$ is not rainbow.

There are at least $`M-b-2k`$ choices of $`f\in A`$ disjoint from $`e`$. For each, the probability of choosing a color in $`S_e\cap S_f`$ is at least $`3/4`$, and given this choice the probability it is unique in $`A`$ is at least $`1-M/N`$. Contributions from successful edges count distinct colors. Thus, conditionally on the first exposure,
```math
 \mathbb E|L_e|\ge(M-b-2k)\frac34(1-M/N)\ge M/2
```
for large $`k`$. Changing one initial color on $`A`$ changes $`|L_e|`$ by at most two, since only the old and new colors can be affected. The bounded differences inequality gives
```math
 \Pr(|L_e|\lt M/4)\le\exp(-M/32).
```
By a union bound we may discard an event of probability at most $`b\exp(-M/32)`$ and suppose this lower bound on the list sizes holds throughout $`T`$.

Expose the colors on $`T`$. The events of individual edges hitting their lists are now independent, with probabilities at least $`M/(4N)`$. The probability of fewer than $`z=bM/(8N)`$ hits is at most $`\exp(-bM/(32N))`$ by the Chernoff bound.

If there are at least $`z`$ hits and $`B[X]`$ is rainbow after repair, every hit color repeats on $`T`$. A class of $`j\ge2`$ edges contains $`\lfloor j/2\rfloor\ge j/3`$ disjoint pairs of entries. Thus there are at least $`r=\lceil bM/(24N)\rceil`$ pairs of edges in $`T`$ with equal initial colors within each pair, using no edge twice. Here the pairs need not be vertex-disjoint. The probability of such pairs is at most
```math
 \frac{b^{2r}}{2^r r!}N^{-r}
 \le\left(\frac{\mathrm e b^2}{2Nr}\right)^r
 \le(12\mathrm e b/M)^r\le \exp(-r).
```
The first factor counts choices of pairs, and the specified equalities involve disjoint random variables.

Consequently the probability that $`B[X]`$ ends up rainbow is at most
```math
 b\exp(-M/32)+\exp(-bM/(32N))+\exp(-bM/(24N)).
```
This is at most $`\exp(-10k\log k)`$ for all sufficiently large $`k`$ if, for example, $`a=\eta^2/10^8`$. Indeed $`b\ge M/2000`$ and $`N\le32ak^3/\log k`$, so $`bM/(32N)\ge\eta^2 k\log k/(2048000a)`$.

The event for $`X`$ depends only on initial colors of edges with an endpoint in $`X`$. Thus it is independent of the collection of events for sets at distance greater than one. Through any specified vertex there are at most $`kD^{2k-2}`$ connected sets of order at most $`k`$, by walking around a spanning tree from that vertex. The number of possible dependencies per event is at most
```math
 k(D+1)kD^{2k-2}\le \exp(7k\log k).
```
The symmetric Lovász local lemma now gives positive probability of avoiding all the events. This proves the lemma.

### Deleting vertices and colors

Fix an integer $`s\ge2`$. Put $`\eta=1/(64s^2)`$ and take $`a`$ from the lemma. Suppose $`G\Rightarrow K_k`$, where $`k`$ is sufficiently large. Delete a set $`U`$ of at most $`ak^3/\log k`$ vertices, and then the edges of any subgraph $`B`$ of $`G-U`$ of maximum degree at most $`ak^3/\log k`$. We claim that the remaining graph $`J`$ contains an ordinary $`K_s`$.

Otherwise color $`G[U]`$ and $`B`$ by the lemma with disjoint palettes. Give each remaining edge of $`G`$ its own fresh color. There must be a rainbow $`K_k`$ in this proper coloring. Fewer than $`k/2`$ of its vertices are in $`U`$, since a clique on at least $`k/2`$ vertices has more than $`\eta k^2`$ edges for large $`k`$.

Let $`Y`$ be the remaining vertices of this clique and put $`m=|Y|`$. On $`Y`$, the edges of $`B`$ are precisely the nonedges of $`J`$. Since $`J`$ has no $`K_s`$, Turán's theorem gives
```math
 e(B[Y])\ge \frac{m^2}{2(s-1)}-\frac m2
             \ge \frac{k^2}{16s}
```
for large $`k`$. Also $`B[Y]`$ has at most $`s-1`$ components, since one vertex from each gives a clique of $`J`$. Some component therefore has at least $`\eta k^2`$ edges. This is a connected induced subgraph of $`B`$ on at most $`k`$ vertices, all its edges in the rainbow clique. This contradicts the lemma and proves the claim.

### Extending a specified clique

Take $`s=h+(h-1)\binom{h-1}{2}`$. Every proper coloring of $`K_s`$ contains a rainbow $`K_h`$. Indeed, a rainbow clique of order $`j\lt h`$ excludes at most $`j\binom j2`$ outside vertices from extension, since each used color occurs at most once at each clique vertex.

Choose $`b_h=a/(2h)`$ with $`a`$ as in the deletion claim for this $`s`$. Start with the specified rainbow $`K_k`$. Add the components of $`F`$ one by one. At every step the set $`U`$ of used vertices and the set $`P`$ of used colors satisfy
```math
 |U|\le k+|V(F)|,\qquad
 |P|\le\binom k2+\frac{h-1}{2}|V(F)|.
```
Both are at most $`ak^3/\log k`$ for large $`k`$. In $`G-U`$ delete the edges with colors in $`P`$. These have maximum degree at most $`|P|`$ by properness. By the claim we still have a $`K_s`$, hence a rainbow $`K_h`$ in the original coloring using entirely new colors. It contains the next component. Only the chosen subgraph's edges matter, so we can ignore all other edges. This proves the extension theorem.

Finally the least $`n`$ with $`K_n\Rightarrow K_k`$ is $`\Theta(k^3/\log k)`$ by the results of Babai and of Alon, Lefmann and Rödl recalled in [Alon, equation (1)](https://www.math.tau.ac.il/~nogaa/PDFS/degar3.pdf#page=1). This forcing host has too few vertices even for an uncolored $`K_k`$ together with a matching of more than $`(n-k)/2`$ edges. This gives the matching upper bound in order of magnitude.
