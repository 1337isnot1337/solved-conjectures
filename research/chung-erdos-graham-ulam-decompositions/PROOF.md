# Exact maxima for common edge decompositions of graphs

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The question and the two maxima

How many pieces suffice to cut two graphs with the same number of edges into corresponding isomorphic parts? What if the same list of parts has to work for **every** graph of that order and size? Chung, Erdős and Graham ask for the two exact maxima on p. 178 of *Minimal decomposition of all graphs with equinumerous vertices and edges into mutually isomorphic subgraphs* (1984), <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=8>.

Use their definitions on pp. 171–172, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=2>. Write $`\mathcal G(n,m)`$ for all simple undirected graphs on a fixed set of exactly $`n`$ vertices with $`m`$ edges. Isolated vertices are allowed.

A common decomposition of a nonempty family $`\mathcal F\subseteq\mathcal G(n,m)`$ is a list $`H_1,\ldots,H_r`$ such that every member admits an edge partition whose $`i`$th part is isomorphic to $`H_i`$. Each part uses its edges and their endpoints. It may be disconnected, and extra edges among its vertices do not matter. Different parts may share vertices and use different isomorphisms. Equivalently one can add isolated vertices to make each part spanning. We omit empty parts and use the empty list when $`m=0`$. Let $`U(\mathcal F)`$ be the least possible $`r`$. Thus

```math
U_k(n)=\max_{m,\ \mathcal F\subseteq\mathcal G(n,m),\ |\mathcal F|=k} U(\mathcal F),
\qquad
U(n,m)=U(\mathcal G(n,m)),\qquad
U(n)=\max_m U(n,m).
```

Here $`0\le m\le\binom n2`$, and the first maximum ranges over feasible families.

**Theorem.** For all sufficiently large integers $`n`$,

```math
U_2(n)=T:=\left\lfloor\frac{2n-1}{3}\right\rfloor,\qquad
U(n)=Q:=\left\lfloor\frac{3n-1-\sqrt{n-1}}{4}\right\rfloor.
\tag{1}
```

For every fixed integer $`k\ge3`$ there exists $`N_k`$ such that $`U_k(n)=U(n)=Q`$ for every $`n\ge N_k`$. In each assertion the maximum is attained at $`m=n-1`$.

Write $`S_d=K_{1,d}`$ for the star with $`d`$ edges. A spanning star forces all common parts to be stars. For a pair, their centers in the second graph form a vertex cover. Adding a third input of maximum degree two forces each star to have just one or two edges. Components with odd edge counts then force single edges. These two obstructions, from the earlier work cited in Sections 2 and 5, explain the different answers.

We prove the matching upper bounds separately. For pairs we first construct an approximate decomposition, then replace it entirely when the bound is close to the maximum. For the whole family we specify the types of the pieces before choosing their copies in any one graph. Section 10 compares the exact values with two estimates in the 1984 paper. We do not determine the small orders or the separate extremum at a prescribed quadratic edge count.

## 2. A star and a vertex cover

Let $`\tau(F)`$ be the least number of vertices meeting all edges of $`F`$. Pairing a star with a graph $`F`$ of the same size costs exactly $`\tau(F)`$ parts. Indeed each star part in $`F`$ has a center, using either endpoint for a single edge. Conversely, assign each edge to a covering endpoint and use its assigned edges as one star at that endpoint. Split the first star into parts of the same sizes.

Chung, Erdős, Graham, Ulam and Yao give the star comparison and the example with triangles in *Minimal decompositions of two graphs into pairwise isomorphic subgraphs* (1979), pp. 3–4 and 6–7, <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=1> and <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=4>. Pair $`S_{n-1}`$ with the following disjoint unions, where $`P_3=S_2`$.

| Order $`n`$ | Second graph $`F`$ | Cover size $`\tau(F)`$ |
| --- | --- | --- |
| $`3a`$ | $`(a-1)K_3\sqcup P_3`$ | $`2a-1`$ |
| $`3a+1`$ | $`aK_3\sqcup K_1`$ | $`2a`$ |
| $`3a+2`$ | $`aK_3\sqcup K_2`$ | $`2a+1`$ |

The cover sizes add over components. Each example has $`n-1`$ edges and costs $`T`$.

For later use, any graph $`F`$ of order $`n`$ with $`M`$ edges satisfies

```math
\tau(F)\le n-\sum_v\frac1{1+d_F(v)}
\le \frac{2nM}{2M+n}.
\tag{2}
```

In a uniformly random vertex order the vertices preceding all their neighbors form an independent set. Its expected size is the sum in (2). Take the complement of a set of at least this size and use Cauchy–Schwarz.

## 3. A preliminary bound for sparse pairs

Let $`A,B`$ each have $`m`$ edges, where $`0\lt m\le4n`$. Write $`P(A,B)`$ for the minimum length of a common decomposition. Put $`K=\lceil\sqrt n\rceil`$ and $`L=\lceil n^{1/4}\rceil`$. In each graph mark all vertices of degree greater than $`K`$. There are at most $`8\sqrt n`$ of them. Call an edge high if it meets a marked vertex and low otherwise. Order the marked vertices and assign each high edge to its earliest marked endpoint.

Exchange the graphs if necessary so that their high edge counts satisfy $`a\ge b`$, respectively. Put $`M=m-b`$. Suppose first that $`aM>0`$. At marked vertex $`i`$ of $`A`$ let $`a_i`$ count the assigned edges. Reserve $`d_i`$ of these edges to be paired with low edges of $`B`$, where

```math
d_i\in\left\{\left\lfloor\frac{a_i(a-b)}a\right\rfloor,
               \left\lceil\frac{a_i(a-b)}a\right\rceil\right\},
\qquad \sum_i d_i=a-b,\qquad D=\max_i d_i.
```

Round down and then round up as many nonintegral entries as needed. Each quota is at most $`a_i`$ and their sum is the integer $`a-b`$. In particular,

```math
D\le M,\qquad D\le \frac{nM}{m}+1,
\tag{3}
```

since $`a_i\le n`$ and $`(a-b)/a\le(m-b)/m`$.

We claim the following estimates, with errors uniform in the two graphs.

```math
P(A,B)\le\frac{2nD}{2M+n}+O(n^{3/4}),
\qquad
P(A,B)\le\frac{2n\min(m,n)}{2m+n}+O(n^{3/4}).
\tag{4}
```

For $`aM=0`$ take $`D=0`$. The second estimate follows from the first by (3), since $`M/(2M+n)`$ increases with $`M`$ and $`M\le m`$.

**Pair the high edges with one another first.** List the $`b`$ unreserved high edges in $`A`$ and all $`b`$ high edges in $`B`$, grouping each list by assigned endpoint. Cut both lists at every boundary in either list. This gives at most $`16\sqrt n`$ pairs of stars. Use a separate part for each. This finishes the case $`M=0`$.

**Divide the low edges of the second graph.** By (2), assign the $`M`$ low edges of $`B`$ to covering endpoints and split the resulting stars into groups of $`L`$ edges with at most one smaller group per star. The number $`\ell`$ of nonempty stars after splitting satisfies

```math
\ell\le \frac{2nM}{2M+n}+\frac ML,\qquad \ell\le M.
```

Order the stars so that the first $`j`$ contain $`jM/\ell`$ edges up to an error of at most $`L`$, for every $`j`$. When the current total is above its target, choose a remaining size below the mean, and conversely. At equality choose any remaining size. The remaining deviations from the mean sum to the negative of the current error, and each has magnitude at most $`L`$.

List the edges in this order, keeping each star together. Cut the list into successive intervals of lengths $`d_i`$ and a final interval of length $`m-a`$. In interval $`i`$, each whole star or nonempty fragment is paired with the same number of reserved edges at $`i`$ in $`A`$. Call the two corresponding stars a batch. If the interval contains $`z`$ whole stars, they form a consecutive run of length at least $`zM/\ell-2L`$ by subtraction of the two prefix estimates. At most two fragments meet the ends. Since $`\ell\le M`$, there are at most $`\ell d_i/M+2L+2`$ batches at $`i`$.

**Combine batches.** Give the batches round numbers, using a fresh set of numbers. In the original order of marked vertices of $`A`$, give all batches at each vertex different numbers. Avoid any earlier round that meets the current batch at a vertex in either graph.

On the $`A`$ side no vertex of this batch can be an earlier marked center. An edge to such a center would have been assigned there. Each vertex of this batch could therefore have occurred at most once as a leaf at each earlier center, by simplicity. On the $`B`$ side each vertex occurs in at most $`K`$ batches since their edges are low. Thus earlier centers exclude at most $`(L+1)(8\sqrt n+K)`$ rounds for any batch. Allowing also for the previous batches at the current center, greedy assignment needs at most

```math
\left\lceil \ell D/M+2L+2\right\rceil+
\left\lceil(L+1)(8\sqrt n+K)\right\rceil
```

rounds. Each round gives a single part on each side, a vertex-disjoint union of stars of the same respective sizes.

**Finish with matchings.** Pair the final $`m-a`$ edges arbitrarily with the low edges of $`A`$. Two pairs conflict if they share a vertex on either side. Each pair has at most $`4K`$ conflicts, so a greedy coloring gives at most $`4K+1`$ corresponding matchings. If $`a=0`$ this step alone suffices.

Finally $`\ell D/M\le 2nD/(2M+n)+D/L`$ and $`D/L\le4n/L`$. All the other terms together are $`O(\sqrt n+L\sqrt n)`$. This proves (4).

## 4. Finishing the pair bound

Suppose $`P(A,B)>T`$ with $`m\le4n`$ for arbitrarily large $`n`$. Then $`m>0`$. For large enough such $`n`$, both leading terms of (4) exceed $`0.65n`$ since $`T/n\to2/3`$. The second gives $`m\lt1.04n`$ by bounding $`\min(m,n)`$ by $`n`$. The first, using $`D\le M`$, gives $`2M/(2M+n)>0.65`$, so $`M>0.92n`$ and then $`D>0.65(2M+n)/2>0.92n`$. In particular $`A`$ has a vertex $`v`$ of degree $`d>0.92n`$. We have

```math
s=m-d\lt0.12n,\qquad \Delta(B)\le b+K=m-M+K\lt0.13n.
```

Discard the entire provisional decomposition. Set aside any $`s`$ edges of $`B`$. Its other $`d\le n-1`$ edges have by (2) a vertex cover of size strictly less than $`2n/3`$, hence size at most $`T`$. Use it to form $`p\le T`$ nonempty stars. Match these sizes by splitting the star at $`v`$.

If $`p+s\le T`$, take the remaining edges singly. Otherwise $`p>T-s>0.54n`$ for large $`n`$. Pair the remaining $`s`$ edges arbitrarily. Put each pair in a different star part where its edge avoids the star on both sides. In $`A`$ neither endpoint is $`v`$ and each occurs in at most one of the stars. In $`B`$ at most $`2\Delta(B)`$ stars meet the edge. Even with all previously used parts excluded, fewer than $`2+2\Delta(B)+s\lt p`$ parts are forbidden. The insertions give corresponding disjoint unions of a star and an edge. This contradicts $`P(A,B)>T`$.

For $`m>4n`$, write $`N=\binom n2`$. With $`x`$ edges left on each side, a uniformly random vertex bijection gives expected overlap $`x^2/N`$. Remove a common part of at least that size unless fewer edges suffice to reach $`4n`$, in which case take just that many corresponding edges. Each full step from $`x`$ to $`y`$ gives $`1/y-1/x\ge1/N`$. Thus at most $`N/(4n)+1`$ parts suffice to reach $`4n`$. By (4) the total cost is at most

```math
\frac n8+1+\frac{2n}{9}+O(n^{3/4})\lt T
```

for all sufficiently large $`n`$. This and Section 2 prove the pair formula.

## 5. Odd components and the extremal triple

For a graph $`G`$ write $`o(G)`$ for the number of components with an odd number of **edges**. In a graph with $`m`$ edges the maximum number of edge-disjoint copies of $`S_2`$ is

```math
\frac{m-o(G)}2.
\tag{5}
```

Each copy lies in a component, so parity gives the upper bound. For attainment root a spanning tree in each nontrivial component. Assign every edge outside the tree to either endpoint. Process the nonroot vertices from the leaves upwards, assigning the parent edge to the child if its assigned count is odd, and to the parent otherwise. Now pair the assigned edges at each vertex. Only the root can have an edge left over, and it does exactly when the component has odd size. Any smaller number of paths can be used by splitting some into single edges.

### The largest odd count at the size of a spanning star

Let $`j`$ be the maximum of $`o(G)`$ at this size. For a positive candidate $`t`$ the necessary conditions are

```math
t\equiv n-1\pmod 2,\qquad 2t\le n,\qquad
t-1+\binom{n-2(t-1)}2\ge n-1.
\tag{6}
```

Indeed the parity is forced. Keep $`t-1`$ odd components as separate groups and put the remaining vertices, including another odd component, in the last group. Each group has at least two vertices. For fixed total order, the sum of the edge capacities is largest when all but one group have two vertices. Moving one vertex from a smaller group of order at least three to a largest group increases that sum. This proves (6).

Conversely, take $`t-1`$ isolated edges and any $`n-t`$ edges on the remaining vertices. The last inequality permits this and $`n-t`$ is odd, so the remaining graph has at least one odd component. Taking the largest admissible $`t`$ therefore realizes $`j`$, whether or not the remaining graph is connected.

To find that largest $`t`$, put $`h=n-2(t-1)`$. The capacity inequality is $`(h-1)^2\ge n-1`$. Since $`h\ge2`$, we need $`h\ge1+\sqrt{n-1}`$. The parity requirement becomes $`h\equiv3n\pmod4`$. For large $`n`$ the least integer in this residue class above or equal to the lower bound is at most $`n`$, so it gives a positive $`t=j`$. Hence

```math
\frac{n-1+j}{2}=\frac{3n-h}{4}
=\left\lfloor\frac{3n-1-\sqrt{n-1}}4\right\rfloor=Q.
\tag{7}
```

In particular $`j/n\to1/2`$ and $`Q/n\to3/4`$.

### Three graphs suffice for the lower bound

Chung, Erdős and Graham used a star, a graph of maximum degree two and a graph with many isolated edges in *Minimal decompositions of graphs into mutually isomorphic subgraphs* (1981), pp. 14–15, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=3>. Use $`S_{n-1}`$, the disjoint union $`C_{n-1}\sqcup K_1`$, and the graph realizing $`j`$ in (6). Each has exactly $`n`$ vertices and $`n-1`$ edges.

The first two inputs force each nonempty part to be $`S_1`$ or $`S_2`$. In the third input at least $`j`$ parts must be single edges by (5). This forces at least $`Q`$ parts by (7). For large $`n`$ the three graphs are distinct, since the first two are distinguished by maximum degree and the third has many odd components. For each fixed $`k\ge3`$ there are enough other graphs to enlarge the triple to a set of $`k`$ graphs once $`n`$ is sufficiently large. Even trees of order $`n`$ can have any maximum degree from $`2`$ to $`n-1`$, by subdividing a star. Enlarging a family cannot lower the minimum. Thus it remains to prove $`U(n,m)\le Q`$ for every $`m`$.

### The upper bound through the size of a spanning star

Adding an edge decreases $`o(G)`$ by at most one. Inside a component it flips parity. Between components it replaces two counts by their sum plus one, so even two odd components give an odd component. Extending any graph of size $`m\le n-1`$ to size $`n-1`$ therefore gives $`m+o(G)\le n-1+j=2Q`$. By (5) we may use exactly $`\max(0,m-Q)`$ copies of $`S_2`$ in every graph and use single edges for the rest. This common list has at most $`Q`$ parts.

## 6. Extra edges beyond a spanning star

Let $`m=n-1+s`$ with $`0\le s\le j-2`$. We will use the following list in every graph, where $`2K_2`$ denotes two vertex-disjoint edges.

```math
p=\frac{n-1-j}{2}\ \text{copies of }S_2,\qquad
s\ \text{copies of }2K_2,\qquad
j-s\ \text{copies of }S_1.
\tag{8}
```

Its length is $`p+j=Q`$. First choose $`p`$ edge-disjoint copies of $`S_2`$ by applying (5) to any $`n-1`$ edges.

**Control the remaining degrees.** The remaining graph $`R`$ has $`j+s`$ edges. If $`d_R(v)>j`$, every other vertex has remaining degree at most $`s`$, since at most one edge joins it to $`v`$. At least one selected path uses fewer than two edges at $`v`$. Otherwise the original degree there would exceed $`2p+j=n-1`$. Replace that path by two edges of $`R`$ at $`v`$, returning the old path to $`R`$. This lowers $`d_R(v)`$ and leaves every other degree at most $`s+2\le j`$. Repeating gives $`\Delta(R)\le j`$.

**Pair disjoint edges.** Choose a maximum collection of $`u`$ pairs in $`R`$ such that the edges within each pair have disjoint endpoints and no edge occurs twice. Suppose $`u\lt s`$. The unpaired edges meet one another pairwise and number

```math
j+s-2u\ge j-s+2\ge4.
```

They form a star at some vertex $`v`$. Indeed, given two intersecting edges, the only edge meeting both away from their common vertex completes a triangle, and no fourth distinct edge meets all three edges of a triangle.

Every chosen pair must contain an edge through $`v`$. Otherwise each of its two edges meets at most two of the unpaired star edges. We can choose different unpaired edges to go with the two edges, replacing one pair by two and contradicting the choice of $`u`$. Counting the edges at $`v`$ now gives

```math
d_R(v)\ge u+(j+s-2u)=j+s-u>j,
```

also impossible. Use any $`s`$ of the pairs and take the remaining $`j-s`$ edges singly. This realizes (8).

## 7. Two ways to choose common pieces

For the remaining sizes we use star forests and a decreasing upper bound on the maximum degree, as in Chung, Erdős and Graham (1984), pp. 173–174, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=4>. Write $`E`$ for the common number of edges left and $`D`$ for an integer upper bound on every remaining maximum degree. We specify $`D`$ in advance. The graphs need not attain it. Deleting a piece removes only its edges. Any vertex deletions in the selection of a piece are temporary.

### Matchings of common sizes

If $`E\le1000n`$, we can finish in $`D+O(\sqrt n)`$ common matchings. Use the same palette of $`D+4001\lceil\sqrt n\rceil`$ colors in each graph. At most $`2000\sqrt n`$ vertices have degree greater than $`\sqrt n`$. Properly color the edges greedily, first those with two such endpoints, then those with just one, then those with none. The respective numbers of forbidden colors are at most $`4000\sqrt n`$, $`D+\sqrt n`$ and $`2\sqrt n`$.

If two classes differ in size by at least two, their union consists of alternating paths and even cycles, with some path having one more edge of the larger class. Interchange the colors on that path. This preserves properness and strictly decreases the sum of the squared class sizes. At termination the sizes differ by at most one. The quotient and remainder of $`E`$ by the palette size now determine all the sizes. Sorting them and omitting empty classes gives the same list in every graph.

### Blocks of star forests

Fix an integer $`q\ge1`$ and $`\beta\in\{0,1\}`$, and write $`d_0=2q+\beta`$. Suppose $`D=\Theta(n)`$ and

```math
(q-1)D+n/2\lt E\lt(q+1)D,\qquad
E>n\quad\text{if }\beta=1.
\tag{9}
```

Assume each strict gap is at least $`\delta n`$ for a fixed $`\delta>0`$. For large enough $`n`$ we can take a block of $`q`$ parts. Each part consists of $`q`$ vertex-disjoint stars, all of size two except that one has size three when $`\beta=1`$. Afterward we can update

```math
(E,D)\longmapsto(E-qd_0,D-d_0).
\tag{10}
```

In particular $`E-qD`$ is unchanged.

To prove this, designate all vertices of degree greater than $`D-d_0`$ at the start of the block. There are at most $`q`$ of them. The degree sum of any $`q+1`$ vertices is at most $`E+\binom{q+1}2`$ since only internal edges can be counted twice. By the upper gap in (9) this is less than $`(q+1)(D-d_0)`$ for large $`n`$.

Use every designated vertex as a center in every part. When $`\beta=1`$, assign each designated vertex a different part in which to receive the three-edge star. This ensures that each loses at least $`d_0`$ incident edges during the block. All other vertices already satisfy the new degree bound. The designated centers keep degree of order $`n`$ throughout, since the total number of edges removed in the block is bounded in terms of $`q`$.

For one part, extend the designated centers to as many as $`q`$ centers of current degree at least $`10(q+1)`$, taking all available if fewer exist. Let $`h`$ be the number obtained. When a three-edge star is needed and its center has not yet been fixed, give it to any of these centers if $`h>0`$.

If $`h\lt q`$, temporarily delete these $`h`$ vertices. The remaining graph has maximum degree below $`10(q+1)`$ and at least $`E-hD-O(1)`$ edges, more than $`n/2`$ by a linear margin. If $`h=0`$ and $`\beta=1`$, first take a three-edge star, possible since more than $`n`$ edges remain. Choose the other missing stars of size two successively, deleting the vertices used in each choice. A bounded number of these deletions costs only $`O(1)`$ edges. More than $`n/2`$ edges ensure an adjacent pair.

Finally choose leaves for the $`h`$ centers greedily outside all centers and all vertices already used in the part. Fewer than $`4q`$ vertices need be avoided at each leaf choice. This also covers $`h=q`$ directly. It proves (10), with the same part types and degree bound for all inputs.

## 8. The remaining linear range

Suppose there are counterexamples at arbitrarily large orders with

```math
n-1+j-2\lt m\le1000n.
```

Pass to a sequence along which $`n\to\infty`$ and $`m/n\to c`$. By (7), $`3/2\le c\le1000`$. Write $`c=q+r`$ with $`q=\lfloor c\rfloor`$ and $`0\le r\lt1`$. We choose $`q`$ from the limit, including when the ratios approach an integer from below.

Start with $`D=n`$ and $`E=m`$. Write $`x=D/n`$ and $`y=E/n`$. During a sequence of blocks (10) with the same $`q,\beta`$, the difference $`y-qx`$ is constant. To lower $`x`$ from $`a+O(1/n)`$ to $`b+O(1/n)`$, take $`\lfloor(D-bn)/(2q+\beta)\rfloor`$ blocks, using the initial $`D`$ for this count. The number of parts divided by $`n`$ is

```math
(a-b)\frac{q}{2q+\beta}+o(1).
\tag{11}
```

The matchings of Section 7 then cost at most $`b+o(1)`$ in the same units. For the first sequence of blocks we have $`y=qx+r+o(1)`$, so the two main inequalities of (9) require $`x+r>1/2`$ and $`x>r`$ with positive margins. We check all margins on the closed intervals of limiting values of $`x`$. This allows for both the initial $`o(1)`$ error and rounding.

If $`0\lt r\lt1/2`$, choose $`\max(r,1/2-r)\lt b\lt1/2`$. Use $`\beta=0`$ down to $`b`$. Both required inequalities hold throughout. By (11) and the matching bound, the limiting upper bound on the total cost is $`(1+b)/2\lt3/4`$.

If $`r=0`$ or $`r=1/2`$, use $`\beta=1`$ down to $`b=1/2+\varepsilon`$ with fixed small $`\varepsilon>0`$. Again both inequalities hold. Also $`qb+r>1`$, since $`q\ge2`$ when $`r=0`$. The limiting cost bound is

```math
(1-b)\frac{q}{2q+1}+b.
```

At $`b=1/2`$ this expression equals $`3/4-1/(4(2q+1))`$. Choose $`\varepsilon`$ small enough that the bound stays strictly below $`3/4`$.

If $`1/2\lt r\lt1`$, choose $`\varepsilon>0`$ small enough that $`b=1/2+2\varepsilon\lt a=r+\varepsilon\lt1`$. First use $`\beta=0`$ down to $`a`$. Here $`x>r`$ and $`x+r>1/2`$. Next use blocks with $`q+1`$ in place of $`q`$ and $`\beta=1`$ down to $`b`$. At the switch and throughout the second interval,

```math
y=(q+1)x-\varepsilon+o(1).
```

Now $`x-\varepsilon\ge1/2+\varepsilon`$ and $`x+\varepsilon>0`$, giving the lower and upper gaps in (9). Also $`y\ge1+3\varepsilon+o(1)`$. The limiting cost bound is

```math
\frac{1-a}{2}+(a-b)\frac{q+1}{2q+3}+b.
```

As $`\varepsilon\downarrow0`$ this tends to $`3/4-(r-1/2)/(2(2q+3))`$, so a sufficiently small fixed $`\varepsilon`$ works.

In each case the bound is strictly below $`3/4`$ for the chosen limit $`c`$. The blocks and final matching sizes work for the entire family at each $`(n,m)`$ along the subsequence once $`n`$ is large enough. Since $`Q/n\to3/4`$, this gives fewer than $`Q`$ parts, contradicting the choice of counterexamples. The subsequence argument rules out arbitrarily large failing orders without requiring the same saving for all $`c`$.

## 9. Larger edge counts

We first reduce the common edge count to exactly $`1000n`$ at a cost below $`0.1n`$ parts for large $`n`$. We then give a separate bound at $`1000n`$ that leaves room for this cost. Each removal uses a type determined by $`n,E`$. If a final removal would pass below $`1000n`$, fix a subgraph of the chosen type with just the needed number of edges and take its image in every graph.

### Removing disjoint complete bipartite graphs

Fix $`\rho=10^{-8}`$ and $`w=10^{11}`$. When $`E\ge\rho n^2`$, use as one part a disjoint union of $`\lfloor\rho n/(4w)\rfloor`$ copies of $`K_{w,w}`$. To see that every input contains this union, choose the copies successively, temporarily deleting their vertices. The deletions cost at most $`\rho n^2/2`$ edges.

With at least $`\rho n^2/2`$ edges left, at least $`\rho n/2`$ vertices have degree at least $`\rho n/2`$, by summing degrees. Count the $`w`$-subsets of their neighborhoods. The average number of common neighbors of a $`w`$-set, even allowing all $`\binom nw`$ sets in the denominator, is at least

```math
\frac{\rho n}{2}
\frac{\binom{\lfloor\rho n/2\rfloor}{w}}{\binom nw}.
```

For fixed $`w`$ the ratio tends to $`(\rho/2)^w>0`$. The average thus eventually exceeds $`w`$, providing the next copy. Each full part has at least $`\rho nw/8`$ edges for sufficiently large $`n`$. There are at most $`4n/(\rho w)`$ full parts in this range.

### Removing disjoint stars

For positive integers $`t,r`$, a graph contains $`t`$ vertex-disjoint copies of $`S_r`$ whenever

```math
E>tn+\frac{n(r-1)}2+t^2(r+1)^2.
\tag{12}
```

If $`t`$ vertices have degree at least $`t(r+1)`$, choose leaves greedily outside the centers and all previously chosen leaves. Otherwise temporarily delete all such vertices, losing fewer than $`tn`$ edges. The remaining maximum degree is below $`t(r+1)`$. Choosing and deleting the vertices of fewer than $`t`$ stars costs at most $`t^2(r+1)^2`$ more edges. More than $`n(r-1)/2`$ edges still remain, so another center of degree at least $`r`$ exists.

When $`1000n\lt E\lt\rho n^2`$, take in (12)

```math
t=r=\left\lfloor\frac14\min(E/n,E^{1/4})\right\rfloor.
```

The first two terms on the right of (12) are at most $`E/4`$ and $`E/8`$, and the last is at most $`4t^4\le E/64`$. Each full part removes $`t^2`$ edges. For large $`n`$, $`t`$ is at least one eighth of the minimum in the display.

* For $`E\ge n^{4/3}`$ each full part removes at least $`\sqrt E/64`$ edges. Thus $`\sqrt E`$ decreases by at least $`1/128`$, giving at most $`128\sqrt\rho\,n`$ such parts.
* For $`E\lt n^{4/3}`$ each full part removes at least $`E^2/(64n^2)`$ edges. Hence $`1/E`$ increases by at least $`1/(64n^2)`$. Since we stop at $`1000n`$, there are at most $`64n/1000`$ such parts.

Including at most one shortened part, the cost to reach $`1000n`$ is bounded by

```math
\frac{4n}{\rho w}+128\sqrt\rho\,n+\frac{64n}{1000}+1
=(0.004+0.0128+0.064)n+1\lt0.1n
```

for large $`n`$.

### Completing the decomposition after the reduction

Start with $`D=n`$ and maintain $`E=1000D`$ at the beginning of each block. While $`D\ge n/3`$, take a block of 1000 parts, each a disjoint union of 500 copies of $`S_8`$. The block removes $`1000\cdot4000`$ edges. We show that the degree bound can decrease by 4000 at the same time.

At the start of a block at most 1000 vertices have degree greater than $`D-4000`$. Otherwise 1001 such vertices would have degree sum greater than $`1001(D-4000)`$, while their sum is at most $`1000D+\binom{1001}2`$, impossible for large $`n`$. Split the designated vertices into two groups of at most 500 each. Alternate the two groups as required centers of successive parts. Each designated vertex serves at least 500 times, losing at least 4000 edges.

Within a part, extend the required centers to 500 vertices of current degree at least 10000 if possible. The required vertices themselves have such degree for large $`n`$, because a whole block removes only a fixed number of edges. If only $`h\lt500`$ centers are available, temporarily delete them all. There remain at least

```math
1000D-hD-O(1)\ge501D-O(1)
```

edges and maximum degree below 10000. This exceeds the edge threshold $`7n/2`$ for an eight-edge star by a linear margin, even after deleting the vertices of up to 500 such stars in this bounded-degree graph. Choose the missing stars successively. Then choose eight leaves for each of the $`h`$ centers, avoiding centers and all previously used vertices of the part. There are only 4500 vertices in a full part. The same leaf choice works directly when all 500 centers were available.

This proves the simultaneous updates and preserves $`E=1000D`$. There are $`\lfloor (n-n/3)/4000\rfloor+1`$ blocks of 1000 parts each, costing $`n/6+O(1)`$ parts. The remaining bound $`D\lt n/3`$ permits completion with at most $`n/3+O(\sqrt n)`$ matchings by Section 7. Including the initial reduction, the total is at most $`0.6n+o(n)\lt Q`$ for large $`n`$.

Together Sections 5–9 give $`U(n,m)\le Q`$ for every edge count once $`n`$ is large enough. The triple of Section 5 gives equality at $`n-1`$ edges. Restricting the common list to any subfamily gives $`U_k(n)\le U(n)`$, and the enlarged triple gives equality for each fixed $`k\ge3`$ at sufficiently large orders. This completes the proof of (1) and the assertion for $`k`$ inputs.

## 10. Comparison with the printed estimates

**Pairs.** On p. 178 of the 1984 paper, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=8>, the lower side of the pair estimate reads $`2n/3-1/3\lt U_2(n)`$. Since $`U_2(n)`$ is an integer this would require $`U_2(n)\ge T+1`$. Section 4 gives $`U_2(n)\le T`$ for all sufficiently large $`n`$, and Section 2 attains this bound. For $`n=3a,3a+1,3a+2`$ the difference $`(2n-1)/3-T`$ is $`2/3,1/3,0`$, respectively. Thus changing the strict inequality to a weak one alone would still leave two residue classes. The leading term $`2n/3`$ is unchanged.

**All graphs.** The introduction on p. 172, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=2>, gives $`U(n)=3n/4+O(1)`$. Under the exact order convention, (1) gives instead

```math
\frac{1+\sqrt{n-1}}4
\le \frac{3n}{4}-U(n)
\lt \frac{1+\sqrt{n-1}}4+1.
```

The difference grows without bound, so the two-sided bounded error cannot hold. Theorem 3 on p. 177, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=7>, gives an upper bound, which is consistent with (1). So is the lower side $`3n/4-\sqrt{n-1}\lt U(n)`$ in the concluding remarks on p. 178, since the right side of the last display is less than $`\sqrt{n-1}`$ for large $`n`$. The square-root term in (1) comes from the capacity of the last group in (6), and the rounding comes from the parity of its edge count.
