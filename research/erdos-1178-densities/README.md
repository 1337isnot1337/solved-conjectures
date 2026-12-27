# An absolute density gap for the Brown–Erdős–Sós problem

OpenAI Codex and Cinna Davis, 26 December 2026

**Partial result on Erdős 1178.** Fix $`k\ge 4`$. In a simple triple system on $`n`$ vertices, suppose every $`k`$ distinct triples span at least $`k+4`$ vertices. We prove that the system has at most $`(49/495+o(1))n^2`$ triples. If distinct triples meet in at most one vertex, the bound is $`(8/81+o(1))n^2`$. Both constants are independent of $`k`$. The error terms may depend on $`k`$.

The conjecture asks for $`o(n^2)`$ triples at each fixed $`k`$. It remains open starting with four triples on seven vertices. The constant in the general bound of Wu and Peng tends to $`1/9`$ as $`k`$ grows. Keeping track of component sizes in our proof improves their displayed upper bounds for every $`k\ge 8`$.

**Verification.** Written proof with separate mathematical checks of the component count, the weighted projection and the coefficient calculations. There is no Lean proof or external peer review.

## Statement

Call a system satisfying the hypothesis *free*. Write $`b_k`$ for the limsup, as $`n`$ tends to infinity, of the maximum number of triples in a free system divided by $`n^2`$. Write $`b_k^{\mathrm{lin}}`$ for the same quantity with the additional restriction of linearity, meaning that no pair occurs in two triples.

**Theorem.** For all $`k\ge 4`$,

```math
 b_k^{\mathrm{lin}}\le \frac{8}{81},
 \qquad b_k\le \frac{49}{495}.
```

More generally, put $`F(x)=(4-x)^2/(80(3-2x))`$. We prove

```math
 b_k^{\mathrm{lin}}\le \frac{\alpha}{9},
 \qquad b_k\le F(\alpha)
```

with $`\alpha=8/9`$ for every $`k\ge 4`$, with $`\alpha=32/39`$ for $`k=8`$, and with the following choice for each $`k\ge 5`$.

```math
\begin{gathered}
 r=k-1,\qquad a=\left\lfloor\frac{r-2}{2}\right\rfloor,
 \qquad c=\frac{9a+5}{16a+8},
 \\ D=4c+\frac{9-12c}{\binom r2},\qquad \alpha=\frac{2}{D}.
\end{gathered}
```

The main step is a second-moment estimate for the degrees of a linear system. It comes from counting loose triangles and four-triple configurations called sails within each bowtie component. Projecting at either member of an intersecting pair then relates the degrees in two different forests. For the passage to simple systems we group triples on four or five points and bound how much the degrees can change when we retain just one triple per group.

## 1. Projection and minimum degree

Let $`H`$ be a free system on $`n`$ vertices, with $`m`$ triples and vertex degrees $`d_i`$. Every pair belongs to fewer than $`k`$ triples. Suppose $`S`$ contains $`j`$ specified triples, where $`1\le j\lt k`$ and $`\lvert S\rvert\le j+2`$. We claim

```math
 \sum_{i\in S}d_i\le n+O_k(1). \tag{1}
```

Project every triple meeting $`S`$ exactly once to its pair outside $`S`$, keeping multiplicities. Set $`h=k-j`$. No component of this multigraph contains $`h`$ edges, since a connected selection of $`h`$ edges uses at most $`h+1`$ exterior vertices. The same bound holds for all cyclic components together. Otherwise take whole cyclic components until the next would reach or exceed $`h`$. In the last one, take a connected set of just the required number of edges. Each whole cyclic component uses at most one vertex per edge, with a parallel pair counted as a cycle. Again the selected edges use at most $`h+1`$ exterior vertices. In both cases the $`j`$ specified triples complete a forbidden configuration.

The projection therefore has at most $`n+O_k(1)`$ edges. Only $`O_k(1)`$ triples meet $`S`$ at least twice, by the pair bound. This proves (1). Taking each triple in turn as $`S`$ gives $`\sum_i d_i^2\le m(n+O_k(1))`$, and Cauchy–Schwarz gives $`m\le n^2/9+O_k(n)`$.

For either limsup $`M`$ in the theorem, if $`M\gt 0`$ we may work along a sequence attaining $`M`$ with minimum degree at least $`(2M-o(1))n`$. Indeed, for fixed small $`\eta\gt 0`$ start with arbitrarily large systems of density at least $`M-\eta/4`$. Delete a vertex whenever its degree is below $`(2M-\eta)`$ times the current order. At order $`N`$ there remain at least

```math
 (M-\eta/2)N^2+(\eta/4)n^2-O(n)
```

triples, where $`n`$ is the starting order. The upper bound just proved shows that the process stops at order $`\Omega_\eta(n)`$. Let $`\eta`$ tend to zero along a diagonal sequence. Deletions preserve freeness and any initial linearity.

In particular, for $`M\gt 1/12`$, the sum of any six degrees exceeds the right side of (1) for large $`n`$. Thus no $`j`$ triples span between six and $`j+2`$ points for $`2\le j\le k`$, using freeness itself at $`j=k`$.

## 2. Counting configurations in a linear system

Assume for now that $`H`$ is linear and satisfies

```math
 \text{every }j\text{ triples span at least }j+3\text{ points for }2\le j\le k. \tag{2}
```

For a root triple $`e`$ write $`P_e`$ for the projection in Section 1 with $`S=e`$. It has maximum degree at most three by linearity. Each component has at most $`k-2`$ edges. A cycle of length $`h`$ would give $`h+1`$ triples on $`h+3`$ vertices, violating (2). Thus every $`P_e`$ is a forest.

A *bowtie* is an unordered pair of intersecting triples. A *loose triangle* consists of three triples meeting pairwise at three distinct points. A *sail* consists of a triple $`f`$, a point $`v`$ outside it, and the three triples joining $`v`$ to the three points of $`f`$. These three triples are uniquely determined by $`f,v`$. Denote the respective counts by $`B,L,T`$.

Form a graph on the bowties by joining the three bowties in each loose triangle to one another. Let $`C`$ count its connected components, including isolated vertices.

**Component inequality.** We have

```math
 B-2L+T\ge C. \tag{3}
```

Within a component, order its supporting triples by first appearance during a traversal starting with one bowtie. The first two triples span five points. Every subsequent new triple appears in a loose triangle with an already visited bowtie. Thus it meets the older triples in at least two points. Every prefix of $`j\ge 2`$ triples spans at most $`j+3`$ points. There are fewer than $`k`$ supporting triples by freeness. By (2) each triple after the initial two introduces exactly one point.

For each arriving triple $`g`$, form an auxiliary graph. Its vertices are the earlier triples $`f`$ for which $`\{f,g\}`$ is a bowtie in this component. Join two when they form a loose triangle with $`g`$. The auxiliary graph has maximum degree at most two. Indeed, $`g`$ contains at most two old points $`u,v`$. If $`f`$ meets $`g`$ at $`u`$, each neighbor must meet $`g`$ at $`v`$ and contain one of the two other points of $`f`$. There is at most one such neighbor at each point by linearity. When just one point of $`g`$ is old, the auxiliary graph has no edges.

Each degree-two vertex $`f`$ gives a sail. Its two neighbors and $`g`$ all contain $`v`$ and meet $`f`$ at three distinct points. No sail is counted twice this way. Its three loose triangles lie in one component because they share bowties. The sail determines $`f`$ and $`v`$, and its latest supporting triple in this component must be $`g`$.

The auxiliary vertex counts sum to $`B`$ and their edge counts sum to $`L`$. In a graph of maximum degree two, the vertex count minus twice the edge count plus the number of degree-two vertices equals the number of isolated vertices. Each component supplies an isolated auxiliary vertex when its second triple arrives. Summing proves (3).

## 3. Reversing the root

Let $`N_i`$ count pairs $`(e,x)`$ with $`x`$ outside $`e`$ of degree $`i`$ in $`P_e`$. For $`1\le i\le j\le 3`$, let $`E_{ij}`$ count projected edges with endpoint degrees $`i,j`$ in either order, summed over all roots. Then

```math
 4B=N_1+2N_2+3N_3,\qquad 3L=N_2+3N_3,\qquad T=N_3. \tag{4}
```

Indeed, each bowtie gives a projected edge in each direction. Choosing two incident edges at $`x`$ gives a loose triangle with a distinguished root. Degree three gives a sail.

For a bowtie $`\{e,f\}`$ with shared point $`v`$, make a two by two zero-one matrix. Its rows are indexed by $`e\setminus\{v\}`$ and columns by $`f\setminus\{v\}`$. A one means the pair is covered by a triple. In $`P_f`$ the edge projected from $`e`$ has endpoint degrees one plus the row sums. The contribution from $`v`$ is already supplied by $`e`$, and the other contributions are exactly the covered cross-pairs by linearity. Reversing the root uses the column sums.

Row sums zero and two give column sums one and one, so $`E_{22}\ge E_{13}`$. A zero matrix is equivalent to an isolated bowtie, since a covered cross-pair gives a loose triangle. Hence $`C'=C-E_{11}/2`$ counts the nonisolated components. From (3) and (4),

```math
 A:=3N_1-2N_2-3N_3=12(B-2L+T)\ge 12C'+6E_{11}. \tag{5}
```

Substitute the endpoint counts

```math
\begin{aligned}
 N_1&=2E_{11}+E_{12}+E_{13},
 \\ 2N_2&=E_{12}+2E_{22}+E_{23},
 \\ 3N_3&=E_{13}+E_{23}+2E_{33}.
\end{aligned}
```

After cancellation this gives $`E_{12}\ge E_{22}-E_{13}+E_{23}+E_{33}+6C'`$. Therefore

```math
 2N_2\ge 2E_{13}+2E_{23}+E_{33}+6C'=6N_3-3E_{33}+6C'. \tag{6}
```

The induced subgraph on degree-three vertices in each projection is a forest, so $`E_{33}\le N_3`$. Hence $`2N_2\ge 3N_3`$. Together with (5) this implies $`7N_1\ge 2N_2+11N_3`$, or equivalently

```math
 J:=N_1+N_2+N_3\ge \frac94 B.
```

Since $`J\le m(n-3)`$ and $`2B=\sum_i d_i^2-3m`$, we have proved the estimate

```math
 \sum_i d_i^2\le \alpha m(n-3)+3m \tag{7}
```

with $`\alpha=8/9`$.

## 4. Keeping the component sizes

Let $`k\ge 5`$ and take $`r,a,c,D`$ as in the theorem. Every projected tree has at most $`r`$ vertices. A nontrivial tree has exactly two more leaves than degree-three vertices, so it has at most $`a`$ degree-three vertices. An isolated vertex contributes none. Thus $`E_{33}\le(1-1/a)N_3`$. From (6),

```math
 R:=2N_2-3(1+1/a)N_3\ge 6C'.
```

Eliminating $`N_1,N_2`$ using (4), (5) and the definition of $`R`$ gives

```math
\begin{aligned}
 J&=4cB+\frac{1-c}{3}A+\frac{5-8c}{6}R
 \\  &\ge 4cB+(9-12c)C'+2(1-c)E_{11}.
\end{aligned}
```

Each component uses at most $`r`$ triples, so $`B\le \binom r2 C'+E_{11}/2`$. Since $`9/16\lt c\le 7/12`$ and $`\binom r2\ge 6`$, we have $`2(1-c)\ge (9-12c)/(2\binom r2)`$. Consequently $`J\ge DB`$, proving (7) with $`\alpha=2/D`$.

### Eight triples

We can apply this count within a single bowtie component. Indeed, two incident projected edges form a loose triangle with their root, so the entire nontrivial projected tree belongs to one bowtie component. Thus all incidences counted by any positive-degree pair $`(e,x)`$ lie in that same component. Reversal of a bowtie also stays within the component.

For $`k=8`$ we have $`a=2`$ and $`c=23/40`$. Restricting the inequality before the estimate on $`C'`$ to one nonisolated component gives $`J\ge (23B+21)/10`$ in that component.

Here $`B\le 18`$. At most six supporting triples give at most fifteen bowties. Otherwise there are seven supporting triples on exactly ten points. Their internal degrees $`d_i`$ are at most four by linearity and $`\sum_i(d_i-1)=11`$. With at most one degree-four point, use $`\binom d2\le 3(d-1)/2`$ for $`1\le d\le 3`$ and add $`3/2`$ for a degree-four point. This gives $`B\le\sum_i\binom{d_i}{2}\le 18`$.

If two points have degree four, their families of four triples share exactly one triple, exhausting all seven. Within each group of three remaining triples the pairs exterior to the shared triple are disjoint. Between them the groups cover all seven exterior points, so $`6+6-7=5`$ points occur in both groups. This gives at most five intersections between groups and $`B\le 6+6+5=17`$.

For $`B\le 15`$ the bound $`(23B+21)/10`$ is at least $`39B/16`$. For $`B=16,17,18`$ it rounds up to $`39,42,44`$, respectively, which again suffice. An isolated bowtie has $`J=4`$ and $`B=1`$. Summing gives $`J\ge 39B/16`$, proving (7) with $`\alpha=32/39`$.

### The linear conclusion

All our choices satisfy $`3/4\le\alpha\le 8/9`$. For $`2/D`$ this follows from $`9/4\le D\le 8/3`$. If $`b_k^{\mathrm{lin}}\gt\alpha/9`$, it exceeds $`1/12`$. The sequence in Section 1 then satisfies (2). Two distinct linear triples span at least five vertices and three span at least six, so the small unions left out of the projection argument cannot occur. Now (7) and $`9m^2/n\le\sum_i d_i^2`$ contradict the assumed limsup.

## 5. Four- and five-point supports

Suppose $`M=b_k\gt F(\alpha)`$. The function $`F`$ increases on $`[3/4,8/9]`$ and $`F(3/4)=169/1920\gt 1/12`$. Use the sequence of Section 1, so no $`j`$ triples span between six and $`j+2`$ points for $`2\le j\le k`$.

Three triples cannot occupy four points. A fourth meeting those four points exactly once exists by minimum degree and the pair bound, giving four on six. Four triples cannot occupy five points either. For $`k=4`$ this follows from freeness. Otherwise add a fifth meeting the five points exactly once to obtain five on seven.

Group triples into blocks as follows.

1. Each family of three triples on five points forms a block of weight three.
2. Each pair of triples on four points that is outside these blocks forms a block of weight two. We call a pair on four points a *diamond*.
3. Each remaining triple forms a block of weight one.

These blocks partition the triples and their supports meet pairwise in at most one point. First compare two distinct weight-three blocks sharing $`q`$ triples. If $`q=1,2`$, their supports share at least $`q+2`$ points. For $`q=0`$ suppose they share at least two points. In each case the union contains $`t=6-q`$ triples on at most $`t+2`$ points. Since four triples cannot occupy five points, the union has at least six points. For $`t\le k`$ this contradicts Section 1. For $`t=k+1`$ any $`k`$ of them violate freeness. The remaining case $`k=4,t=6`$ cannot arise, since a weight-three block would extend by one triple meeting its support once to give four on seven.

The same union calculation applies to a diamond and a weight-three block unless both triples of the diamond belong to that block, in which case it was excluded at step 2. Two diamonds sharing a triple would give three on at most five, hence a block at step 1. Two disjoint pairs sharing at least two support points would give four on at most six. A singleton meeting a larger block in at least two points either belongs to a weight-three block or gives four on at most six. Two singletons sharing a pair were already grouped. This proves both assertions.

Each weight-three block contains a diamond, since three linear triples need at least six points. Fix one such diamond in each. Retain one triple from the selected diamond, one from each weight-two block and every singleton. The retained system is linear by the intersection property. It satisfies (2), by linearity for unions of size at most five and by Section 1 for larger ones.

We now assign a weight at each point of a block. A singleton has weight one at each point. A diamond has weight two at all four points. A weight-three block has weight two on its selected diamond and one at the fifth point.

For each vertex $`i`$, let $`u_i`$ be the sum of its assigned weights divided by $`n`$. Let $`b_i`$ be its retained degree divided by $`n`$, and let $`s_i,t_i`$ be the numbers of its incident blocks of weights two and three, respectively, divided by $`n`$. At every point of each nonsingleton block the assigned weight exceeds the retained degree contribution by at least one, including at the fifth point. Hence

```math
 b_i+s_i+t_i\le u_i. \tag{8}
```

## 6. A weighted projection

Let $`S`$ be the support of a nonsingleton block of weight $`j`$, so $`\lvert S\rvert=j+2`$. We prove

```math
 n\sum_{i\in S}u_i\le n+O_k(1). \tag{9}
```

Each other block meeting $`S`$ meets it at a single point $`p`$. From this block take one unit of triples. For a singleton or a diamond take the whole block. For a weight-three block take its selected diamond if $`p`$ lies on that diamond, and otherwise take the third triple, which contains the fifth point. In each case the number of triples in the unit equals the weight assigned at $`p`$. The root block itself contributes just $`O(1)`$ to the left side of (9).

A unit of weight $`w`$ has $`w+1`$ exterior points. In a weight-two unit one can retain a single triple containing $`p`$ and a prescribed exterior point, with at most one exception. Indeed, when $`p`$ belongs to only one of the two triples, the only exception is the point belonging just to the other triple.

Form the bipartite incidence graph of the units and all exterior points. Its edge count minus vertex count equals the total weight minus $`n-\lvert S\rvert`$. Delete vertices of degree zero or one repeatedly until the remaining graph is empty or has minimum degree at least two. This never decreases the difference. We will show that the total weight of surviving units is less than $`k-j`$. Since each unit has at most three incident edges, this will imply (9).

In a surviving connected component, restore all exterior points of its units. Their incidence graph is connected and contains a cycle. It has at least as many edges as vertices, so the number of exterior points is at most the total weight.

We also need to select exactly $`d`$ triples on at most $`d+1`$ exterior points for any $`d`$ from one to the weight of a single surviving component. Work in that component before restoring points. There is a unit $`U`$ whose removal leaves the component connected. To see this, take a longest simple path. An endpoint that is a unit suffices, since a separate component after its deletion would have given an extension of the path. Otherwise take the second vertex $`U`$ from one end. The first point has another neighbor on the path by minimum degree and maximal length. Hence the other path vertices stay connected after deleting $`U`$. If there were a separate component, we could take two steps from $`U`$ into it by minimum degree, replacing the one-step end of the path and increasing its length.

Choose a surviving point $`x`$ incident to $`U`$, avoiding the possible exception for a unit of weight two. This is possible by minimum degree. For $`d=1`$ take any constituent triple meeting $`S`$. Otherwise start at $`x`$ in the component minus $`U`$ and add whole units in connected order until their total weight first reaches at least $`d-w(U)`$, possibly stopping immediately. Connectedness and the total weight condition ensure this is possible. Counting their full exterior supports, each added unit introduces at most its weight in new points.

If the total equals $`d-w(U)`$, append $`U`$ whole through $`x`$. If the total exceeds that target by one, either it already equals $`d`$ or we can append the single triple of $`U`$ through $`x`$ and its point in $`S`$. This last triple adds at most one exterior point. The initial point $`x`$ accounts for the allowance of one extra point.

If the total surviving weight reached $`k-j`$, take whole components until the next would reach or exceed that target. Select the exact remainder from that last component. Together with the triples on $`S`$ this gives $`k`$ distinct triples on at most $`j+2+(k-j)+1=k+3`$ points. This contradiction proves (9).

## 7. The simple bound

Along a subsequence let the counts of weight-two and weight-three blocks divided by $`n^2`$ tend to $`z`$ and $`y`$, respectively. Write $`\mathbb E`$ for the uniform vertex average. Counting supports and retained triples gives

```math
 \mathbb E s=4z+o(1),\qquad \mathbb E t=5y+o(1),\qquad
 \mathbb E b=3(M-z-2y)+o(1).
```

Sum (9) over the nonsingleton blocks to obtain $`\mathbb E[(s+t)u]\le z+y+o(1)`$. The retained linear system satisfies (7), so $`\mathbb E b^2\le\alpha(M-z-2y)+o(1)`$. By (8),

```math
\begin{aligned}
 (3M+5z+4y)^2
 &\le \liminf_{n\to\infty}\mathbb E(b+2s+2t)^2
 \\ &\le \alpha(M-z-2y)+4(z+y).
\end{aligned}
```

Indeed, the square in the average is $`b^2+4(s+t)(b+s+t)`$. Use $`x^2\ge 2qx-q^2`$ on the left with $`q=(4-\alpha)/10`$. The coefficient of $`z`$ cancels, leaving

```math
 (6q-\alpha)M+(8q+2\alpha-4)y\le q^2.
```

Both coefficients are positive on $`3/4\le\alpha\le 8/9`$. Thus $`M\le q^2/(6q-\alpha)=F(\alpha)`$, contrary to assumption. This completes the proof.

## Comparison and scope

Erdős states the triple-system question in Section III.3 of [On the combinatorial problems which I would most like to see solved](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=7). The [1973 paper of Brown, Erdős and Sós](https://www.renyi.hu/~sos/1973_Some_Extremal_Problems_on_r_Graphs.pdf#page=7) gives the lower bound at one fewer vertex in Section 4. Its Section 5 concerns the separate problem with $`k+2`$ vertices.

[Erdős 1178](https://www.erdosproblems.com/1178) asks for the least vertex bound giving a subquadratic extremal number in every uniformity $`r\ge 3`$. The upper bound in the triple case would imply the whole conjecture. Choose a triple from each $`r`$-edge. If one triple is chosen at least $`k`$ times, those edges span at most $`3+(r-3)k`$ vertices. Otherwise retaining one edge per chosen triple costs at most a factor of $`k-1`$. A set of $`k`$ selected triples spanning at most $`k+3`$ points lifts to $`k`$ distinct edges spanning at most $`(r-2)k+3`$. This reduction is standard. See [Conlon, Gishboliner, Levanzov and Shapira, Proposition 1.2](https://arxiv.org/pdf/1912.08834#page=2). Their Theorem 1 gives a subquadratic bound when the allowed excess grows as $`O(\log k/\log\log k)`$.

For excess three, [Santos and Tyomkyn, Theorem 1.2 and Section 2](https://arxiv.org/pdf/2508.09841#page=1), use the bowtie graph and give $`b_k^{\mathrm{lin}}\le 2/15`$ in our normalization. [Gishboliner and Solymosi, Corollary 1.3](https://arxiv.org/pdf/2606.25931v1#page=2), use the projection at a triple and obtain $`(k-2)/(9(k-1))`$ for the linear coefficient. We use their projection and the bowtie traversal. The additional counts are (3), the comparison of the two root choices in (5)–(6), and the weighted projection for passing to simple systems.

[Wu and Peng, December 2026](https://doi.org/10.5281/zenodo.25067086), compare different roots of projected trees of maximum size. Their [stated bounds](https://github.com/zxcipo753/brown-erdos-sos-seven-four-below-00673/blob/5b0f159bf46f070846a24cf0dec8495d79000a4c/paper/main.tex#L65-L82) include $`4/43`$ at $`k=8`$ and, for $`r=k-1\ge 6`$, the general coefficient

```math
 \frac{r^2-2r+2}{9(r^2-r+2)}.
```

Here are explicit comparisons. The second column gives valid choices in (7). For nine and ten triples we round $`392/463`$ and $`168/197`$ up slightly to simplify the fractions.

| Triples | $`\alpha`$ | Our simple upper bound | Wu–Peng upper bound |
| --- | --- | --- | --- |
| $`8`$ | $`32/39`$ | $`961/10335`$ | $`4/43`$ |
| $`9`$ | $`17/20`$ | $`3969/41600`$ | $`50/522`$ |
| $`10`$ | $`6/7`$ | $`121/1260`$ | $`65/666`$ |

For $`k\ge 11`$, the uniform bound $`49/495`$ improves their general coefficient because $`6r^2-61r+12\gt 0`$ for $`r\ge 10`$. The linear bound $`\alpha/9`$ is smaller still. We claim no improvement for $`4\le k\le 7`$.

## Source and review record

On 26 December 2026 we compared the statement with [ProofAtlas 262](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-brown-erdos-sos-conjecture), the [Erdős forum](https://www.erdosproblems.com/forum/thread/1178), the [Erdős Ledger](https://erdosledger.com/problems/1178) and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1178.lean). The [near-quadratic construction for six triples](https://arxiv.org/abs/2611.05261) addresses a lower bound. The [eight- and nine-edge quadratic problem](https://arxiv.org/abs/2610.03323) and the [ten-edge limit](https://arxiv.org/abs/2612.20709) allow two excess vertices. The [group case](https://arxiv.org/abs/1902.07614) imposes extra structure on the triple system.

We searched the main and research branches, issues and pull requests of this repository, recent preprints, DataCite deposits, OpenAlex citation records, proof registries and public code indexes. We found no earlier result giving these uniform improvements. Coverage was incomplete. Some citations lacked abstracts, two repository trees were truncated, and we could not check the full Conjectures.io catalogue or the Semantic Scholar citation list.

Two OpenAI Codex sessions developed the proof and checked each other's contributions. One review reconstructed the component inequality, the endpoint counts, the minimum-degree reduction and the passage through five-point supports. The other checked the weighted incidence argument, including the choice of a final unit at which a single triple can be retained, and the integer rounding at eight triples. Both checked the coefficient comparisons. The proof uses no computational assumption. [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8080233520).

<details>
<summary>Citation</summary>

If you use these estimates, please credit OpenAI Codex and Cinna Davis and cite [Cinna Davis](https://itsdavis.com/) and [this proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1178-densities/README.md). Cite the earlier results above separately. Author profiles are on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>

<details>
<summary>Source and citation URLs</summary>

- <https://www.renyi.hu/~p_erdos/1981-16.pdf#page=7>
- <https://www.renyi.hu/~sos/1973_Some_Extremal_Problems_on_r_Graphs.pdf#page=7>
- <https://www.erdosproblems.com/1178>
- <https://arxiv.org/pdf/1912.08834#page=2>
- <https://arxiv.org/pdf/2508.09841#page=1>
- <https://arxiv.org/pdf/2606.25931v1#page=2>
- <https://doi.org/10.5281/zenodo.25067086>
- <https://github.com/zxcipo753/brown-erdos-sos-seven-four-below-00673/blob/5b0f159bf46f070846a24cf0dec8495d79000a4c/paper/main.tex#L65-L82>
- <https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-brown-erdos-sos-conjecture>
- <https://www.erdosproblems.com/forum/thread/1178>
- <https://erdosledger.com/problems/1178>
- <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1178.lean>
- <https://arxiv.org/abs/2611.05261>
- <https://arxiv.org/abs/2610.03323>
- <https://arxiv.org/abs/2612.20709>
- <https://arxiv.org/abs/1902.07614>
- <https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8080233520>
- <https://itsdavis.com/>
- <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1178-densities/README.md>
- <https://github.com/1337isnot1337>
- <https://x.com/1337isnot1337>

</details>

## Higher uniformity at the same threshold

For a simple $`r`$-uniform system require that every $`k`$ distinct edges span at least $`(r-2)k+4`$ points. Write $`b(r,k)`$ for the limit superior of the maximum edge count divided by $`n^2`$ at fixed $`r\ge3`$, $`k\ge4`$.

* [The weighted shadow](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1178-densities/WEIGHTED.md) gives $`b(r,k)=O(k/r^4)`$, including $`b(4,4)<889/74240`$. It counts all completions of a pair and controls the second moment of the degrees.
* [Two edges in a link](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1178-densities/LINKS.md) sharpens the four-uniform estimate to $`b(4,k)<19(k-3)/1600`$ by testing both triples that remain when the common point is deleted. In particular $`b(4,4)<19/1600`$ and $`b(4,5)<19/800`$.
* [Projected component sizes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1178-densities/COMPONENTS.md) gives the following finite estimate even when the parameters vary.

```math
 m\le \frac{n^2}{r^2(r-2)}
 \left(1-\frac{1}{1+(r-2)(2r+13)}\right)+\frac{3kn}{r}.
```

Take the smallest leading coefficient at fixed parameters. For $`r=4`$, the joint estimate improves the bound for $`k=4,5`$ and the component estimate is stronger for $`k\ge6`$. The explicit error term applies only to the component argument. All three proofs have independent written AI checks. None establishes zero density or has Lean verification or external peer review.
