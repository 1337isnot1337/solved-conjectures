# Compatible cycles on cubic bases with few short cycles

**Research draft, 12 December 2026.** This is a computer-assisted partial result for [Salehi Nowbandegani, Esfandiari, Shirdareh Haghighi and Bibak, Conjecture 8](https://bibliotekanauki.pl/articles/30148697.pdf#page=5) and hence for constructions by substitution in [Erdős #64](https://www.erdosproblems.com/64). No independent review or formal verification. The unrestricted problems remain open. See the [source and overlap record](SOURCES.md).

Call $`s`$ **compatible** if $`2s\le 2^k\lt 3s`$ for some integer $`k`$. All graphs are finite, simple and undirected. All paths and cycles are simple. Order is unrestricted.

**Theorem.** Suppose a cubic graph on $`n>0`$ vertices has no cycle of compatible length. Every edge set meeting all its cycles of lengths $`5,9,10`$ has size greater than $`n^{19/20}/34`$. In particular every nonempty cubic graph of girth at least 11 has a compatible cycle.

The corresponding gluing obstruction applies whenever each vertex of the cubic base is replaced by a disjoint piece with three ports, with joining edges as prescribed by the base, and every port pair admits all path lengths from $`2^a-1`$ through $`3\cdot 2^{a-1}-1`$ for a common positive integer $`a`$. Indeed each base cycle of length $`s`$ gives every cycle length from $`2^a s`$ to $`3\cdot2^{a-1}s`$, by choosing the paths independently. A compatible cycle therefore suffices. Triangles have $`a=1`$. By Proposition 6 and Corollary 7 of the cited paper, the square-free claw-free cubic case has exactly this triangle description. The girth restriction refers to the **base**, before replacement.

## A weighted deficit estimate

Write $`\lambda=483/250`$ and $`c=42/625`$. Let $`H`$ have maximum degree at most three, girth at least 11, and no compatible cycle. Let $`r`$ be any vertex and put $`w_v=\lambda^{-d(r,v)}`$, taking this to be zero outside its component. We prove

```math
\sum_v (3-\deg_H v)w_v
\ \ge\ 1+\lambda-2c+(2-\lambda-c)\sum_v w_v .
\tag{1}
```

The constants satisfy $`2-\lambda-c=1/1250`$ and $`1+\lambda-2c>47/17`$.

Take a breadth-first spanning tree of this component. Following [Yuta110972, sections 2–5](https://zenodo.org/records/24267487), call a non-tree edge a closure and the lowest common ancestor of its ends its apex. The two ends have depths differing by at most one. Neither is an ancestor of the other by simplicity. Its fundamental cycle consists of the tree path and the closure. All cycles of $`H`$ have lengths in the open intervals

```math
(P,4P/3),\qquad P=16,32,64,\ldots .
```

Indeed the complementary intervals are precisely the compatible lengths in this range, and the only possible smaller incompatible cycle lengths are 5, 9 and 10.

**Claim.** For a fixed apex $`v`$ and two fixed child branches, the sum of the weights of both ends over closures between them is at most $`cw_v`$.

To see why this suffices, sum the degrees with weights $`w_v`$. Each tree edge contributes the weight of its child and $`\lambda`$ times that weight for its parent. Each nonroot has at most one pair of branches, the root at most three. Thus

```math
\sum_v \deg_H(v)w_v
\ \le\ (1+\lambda)\left(\sum_v w_v-1\right)+c\left(\sum_v w_v+2\right),
```

which is (1). The argument also works for a single vertex.

Delete a set of $`t`$ edges as in the theorem. The remaining graph has no compatible cycle and has girth at least 11. Its total degree deficit is $`2t`$. For each fixed $`v`$, sum its weight over all roots. There are at most $`3\cdot 2^{i-1}`$ vertices at distance $`i\ge1`$. With $`b=\lfloor\log_2 n\rfloor`$ and $`\lambda^{20}>2^{19}`$, the sum is at most

```math
1+\frac32\sum_{i=1}^{b}(2/\lambda)^i+n\lambda^{-b-1}
\ \le\ \left(2+\frac{3}{2-\lambda}\right)n^{1/20}
\ \lt\ 47n^{1/20}.
```

Summing (1) over roots gives $`2t\cdot47n^{1/20}>(47/17)n`$, proving the theorem subject to the claim.

## Two binary words per closure

Fix the apex and branches in the claim. For closure $`i`$, let $`L_i`$ be its fundamental length. Its weight divided by $`w_v`$ is

```math
W(L_i)=\lambda^{-\lfloor L_i/2\rfloor}+\lambda^{-\lfloor(L_i-1)/2\rfloor}.
```

On each side encode the route from the apex to the end, including a final choice of the closure as an outgoing edge. After the fixed first step, each choice is binary since one incident edge goes to the parent. Distinct closures give distinct words on **each** side. No word is a prefix of another. Append arbitrary infinite tails if convenient. For distinct closures $`i,j`$, let $`p_{ij},q_{ij}`$ be the left and right common lengths, **including** the fixed first step. These are exactly the shared tree-edge lengths, even when one end lies on the path to another end.

The following cycles are physical.

1. Two closures give length $`L_i+L_j-2(p_{ij}+q_{ij})`$. Use the tree path joining the ends on each side, possibly trivial on one side.
2. If $`p_{ij}\lt p_{jk}`$ and $`q_{ij}>q_{jk}`$, three give
   $`L_i+L_j+L_k-2(q_{ij}+p_{jk})`$.
   Start at the apex, use the left path to $`i`$, cross, use the right path from $`i`$ to $`j`$, cross back, use the left path from $`j`$ to $`k`$, cross to the right and return to the apex. The strict inequalities make the two used paths on each side disjoint.
3. For four distinct closures, if the left paths pairing $`ij,kl`$ are vertex-disjoint and the right paths pairing $`ik,jl`$ are vertex-disjoint, they give a single cycle of length
   $`L_i+L_j+L_k+L_l-2(p_{ij}+p_{kl}+q_{ik}+q_{jl})`$.
   The left test is that $`p_{ij}+p_{kl}`$ strictly exceeds both other pairing sums, and likewise on the right. Indeed for four sites in a tree the two disjoint paths have smaller total distance than either crossed pairing by twice the distance between them. If two paths meet, routing the other pairings via a common site shows that their sum cannot be strictly smallest. Tree distance between two ends equals the sum of their depths minus twice the common length.

## The short calculation

For $`17\le L_i\le21`$, the first test forces $`p_{ij}+q_{ij}\le12`$, hence each common length is at most 11. [The finite enumeration](closure.cpp) retains families passing the three tests above. It deliberately allows common lengths up to 11 even for shorter arms. This enlargement can only increase the maximum used as a bound.

Order closures by nondecreasing length, breaking ties in lexicographic order on the left. When inserting a new word, take the least earlier index $`j`$ maximizing its common length $`h`$ with that word. No earlier word other than $`j`$ can have common length exactly $`h`$ with $`j`$. Such a word would use the only other binary choice and agree longer with the new word. For each $`i\ne j`$ the new common length with $`i`$ is the minimum of $`h`$ and the old common length with $`j`$. This gives the loop in `extensions`, independently on each side. On the left a new word tied in length with its predecessor agrees with that predecessor at least as long as with any earlier **tied** word. This follows because all words sharing a prefix form a lexicographic interval. The test only compares earlier indices of the same length.

The search includes every prefix of each actual family. It checks the newly created pairs, ordered triples and quartets at each step, and aborts if the array limit is reached. [The rational checker](weights.py) takes the maximum cost over the output profiles. It found 4,500,408 visits including the empty family and 396 profiles of counts by length. The largest cost occurs for counts $(2,1,0,2,3)$ in order of increasing length, and is less than 0.044800.

## Long lengths via matchings of prefixes

Fix a single length $`L`$ in $`(P,4P/3)`$ with $`P\ge32`$. We bound the number of closures of this length. Within a subfamily, remove any fixed prefixes common to all left words and to all right words, initially just the first step on each side. Let $`U`$ be $`L`$ minus the sum of the lengths removed. For a pair, let $`x,y`$ be the common lengths in the two remaining words. Half its two-closure cycle length is

```math
U-x-y\ \in\ \bigcup_{D=8,16,32,\ldots}(D,4D/3).
```

Two observations will be used repeatedly.

- If a subfamily has at least two elements, removing the longest common prefix on each side makes the remaining $`U`$ equal to the maximum half-length in that subfamily. Indeed now both first bits vary. Among the occupied cells of a two-by-two array meeting both rows and both columns there are two opposite cells. Their elements attain $`x=y=0`$.
- Write $`m(D)=\lfloor (4D-1)/3\rfloor`$. At a step with $`D\lt U\le m(D)`$ put $`d=U-D`$. Make a bipartite graph with the first $`d`$ remaining bits on each side as vertices and a closure as an edge. Common words on one side force $`x+y\ge d`$, hence half-length at most $`D`$, and therefore at most $`m(D/2)`$ when $`D>8`$. When $`D=8`$ there cannot be two such closures. A vertex cover therefore splits the family into at most its size many subfamilies for the next step, assigning a doubly covered edge just once. By König's theorem it suffices to bound a maximum matching. In any matching $`x,y\le d-1`$ for every two elements, so
  $`U-x-y\ge 2D-U+2>2D/3`$.
  By the forbidden interval this half-length is greater than $`D`$. Call these pairs far.

### First step

At the first step $`U=L-2`$. If $`U\le P`$ one passes directly to the smaller scales. Otherwise apply the matching observation with $`D=P`$. In any three matched edges, the two words agreeing longest on the left must also be the two agreeing longest on the right. On either side there is a unique such pair by binary branching. If the closest pairs differ, index the triple as in the three-closure test above. Its length is the sum of the two far cycle lengths for $`ij,jk`$ minus $`L`$ plus $`2(p_{ij}+q_{jk})`$. This is greater than $`4P-L>8P/3`$ and less than $`3L\lt4P`$, impossible.

The two hierarchies of splits of a matching thus agree. More explicitly, strip the longest common prefixes, then split on the first left bit. Any two words in the same part agree longer than with any word of the other part. Their right words must do likewise, so each part lies in a single first-right-bit class. Both right bits occur. This proves agreement also when both parts are singletons. Repeat inside each part. At depth $`h`$ in this abstract binary splitting, any pair still together has $`x+y\ge 2h`$, while being far requires $`x+y\lt d`$. Hence the number of matched edges is at most

```math
2^{\lceil d/2\rceil}.
```

### Subsequent steps

After the first step, only half-lengths at most $`m(P/2)`$ remain inside each subfamily. At each subsequent scale $`D`$ strip both common prefixes. If $`U\le D`$ skip the scale. Otherwise $`U\le m(D)`$ and a matching costs at most $`2^d\le 2^{m(D)-D}`$ by counting left vertices.

At scales 8 and 16 the following sharper bound saves a constant. Take $`a=\lfloor d/2\rfloor`$, $`b=d-a`$. Restrict the words of a matched family to $`a`$ bits on the left and $`b`$ bits on the right. No two occupy a cell together since all pairs are far. There is no full two-by-two rectangle. Such a rectangle would give a four-closure cycle, pairing within the two left rows and within the two right columns. These paths on each side are disjoint because the prefixes differ between the rows, respectively columns. Write $`S`$ for the sum of the four common lengths after stripping, two left and two right. We have $`2d=2a+2b\le S\le 4(d-1)`$. The cycle has length

```math
4U-2S\ \in\ (8D/3,4D],
```

since $`4U-8d=4(2D-U)>8D/3`$. This is impossible. For $`D=8`$ the array has at most two rows and two columns, so at most three occupied cells. For $`D=16`$ there are at most four rows and eight columns. Each nonempty column containing $`j`$ cells contributes one plus at most $`\binom{j}{2}`$ more. Each row pair occurs together at most once, so there are at most $`8+6=14`$ occupied cells.

### Summation

The search and the matching bounds give the following estimates per pair of branches. [The checker](weights.py) uses exact fractions. For the longer scales multiply $`W(L)`$ by the following upper bound for the number of closures and sum over all integer $`P\lt L\le m(P)`$.

```math
2^{\max(0,\lceil (L-2-P)/2\rceil)}
\cdot 42\prod_{D=32,64,\ldots,P/2}2^{m(D)-D}.
```

The empty product is one. For $`P\ge256`$ use the simpler upper bounds $`2^{(L-P)/2}`$ for the first factor, $`2^{(P-32)/3}`$ for the product, and $`2\lambda^{1-L/2}`$ for the weight. Since $`2/\lambda>1`$ and $`L-P\lt P/3`$, the total cost at this scale is at most

```math
\frac{84\lambda}{3\cdot 2^{32/3}}P
\left(\frac{\sqrt 2}{\lambda^{2/3}}\right)^P
\ \lt\ P(23/25)^P .
```

Successive bounds decrease by a factor of at least two. This accounts for **all** lengths.

| Scale | Strict upper bound on cost |
| --- | ---: |
| 16 | 0.044800 |
| 32 | 0.021034 |
| 64 | 0.001337 |
| 128 | 0.000005 |
| 256 and larger combined | 0.000001 |

Their sum is less than $`c=0.0672`$. This proves the claim and completes the argument.

## Reproduction and scope

Run `python3 weights.py` in this directory with Python 3.12+ and a C++17 compiler available as `g++`. The executable is built in a temporary directory. No external graph data or solver is required. The calculation at lengths 17 to 21 only enumerates necessary conditions on branch prefixes. It does not assume their sufficiency for graph realization.

A graph with many short cycles is the outstanding case for this method. Even the full compatible-length conjecture would address a special substitution model of Erdős #64. An arbitrary cubic graph need not be such an expansion, and higher degrees need separate treatment.
