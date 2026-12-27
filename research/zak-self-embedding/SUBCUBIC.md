# All subcubic graphs and all orders through fourteen

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** Under $`e(F)+\Delta(F)\le 2n-7`$, the only graphs failing to embed in their complements with $`n\le 14`$ or $`\Delta(F)\le 3`$ are [the two examples](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zak-self-embedding/README.md). In particular the smallest possible order is eleven.

Here is a finite verification and a reduction of the larger orders. A self-packing of a supergraph restricts to one of every spanning subgraph. The [finite check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/zak-self-embedding/check.cpp) tests only the following degree caps and edge counts.

* At order eight test maximum degree at most three with seven edges.
* At orders nine through fourteen test maximum degree at most three with $`2n-10`$ edges.
* At order fifteen test maximum degree at most three with twenty-one and twenty-two edges.
* At orders ten through fourteen also test maximum degree at most $`D`$, with $`2n-7-D`$ edges, for $`4\le D\le n-6`$.

The check finds both examples and gives a packing for every other graph tested.

## Sufficiency of the tested sizes

The [classical size theorem](https://home.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree.pdf#page=2) gives self-packing whenever $`e(F)\le n-2`$. Thus a counterexample must have $`D=\Delta(F)\le n-6`$. For $`D\le1`$ the inequality gives $`n\ge4`$, hence $`e(F)\le n/2\le n-2`$, and $`D=2`$ needs only order eight, since for $`n\ge9`$ the [Sauer–Spencer inequality](https://arxiv.org/pdf/1508.03672#page=1) $`2D^2\lt n`$ applies. With $`D=2,n=8`$ the bound allows seven edges. For $`D=3`$ the bound allows $`2n-10`$, so $`n\ge9`$.

For each tested cap $`d`$, edges can be added until the tested size is reached. Indeed, if no edge can be added while respecting the cap, the $`q`$ vertices of degree below $`d`$ induce a clique. Hence $`nd-2e(F)\le q(d+1-q)\le (d+1)^2/4`$. When $`d=3`$ this gives at least $`\lceil(3n-4)/2\rceil`$ edges, sufficient at all stated orders for this cap including fifteen, where the only possible maximal sizes are 21 and 22. For $`d\ge4,n\ge d+6`$, even at the target size the deficiency is
```math
 nd-2(2n-7-d) = n(d-4)+14+2d > (d+1)^2/4.
```

If a graph was completed to one of the two exceptions, every proper spanning subgraph packs. It suffices to remove one edge. Put one vertex of each source clique in each target clique using a different target vertex for each placement, and one more vertex of the damaged source clique in the target clique missing an edge. Use the endpoints of the missing source edge for the two placements onto the missing target edge. Fill the remaining places of the source cliques with distinct target isolates. For $`r=2`$ or $`3`$ cliques, this needs $`4r-r^2-1`$ isolates, exactly the number available. Send the isolated source vertices to the unused targets.

## Larger orders in the subcubic case

Every subcubic graph of order fifteen packs by the finite check. In a subcubic graph of order $`n\ge13`$ a vertex of degree at most two can be reinserted into a packing of the graph without it. In fact, writing $`S`$ for the neighborhood of that vertex and $`f`$ for the smaller packing, either $`f(S)`$ misses $`S`$ and we fix the new vertex, or $`r=|f(S)\cap S|\ge1`$. Trying each old vertex $`i`$ as the preimage of the new one and sending the new vertex to $`f(i)`$ rules out at most
```math
 \sum_{a\in f(S)} d_F(a)+\sum_{b\in f^{-1}(S)}d_F(b)-r\le12-r
```
choices. For the two tests of adjacency to unchanged vertices use the degrees in the smaller graph, losing $`r`$ from each sum. The only additional conflict is on the edge to $`i`$, possible at the $`r`$ positions with both $`i,f(i)`$ in $`S`$. As $`n-1\ge12`$, some choice works.

At order sixteen any noncubic subcubic graph therefore packs. In particular this covers every one under the proposed bound, which allows only 22 edges. At order seventeen choose a vertex of degree at most two, possible by parity. If its deletion leaves a noncubic graph, use the preceding argument. If its deletion leaves a cubic graph, the deleted vertex was isolated. Transpose it with any other vertex and pack the remaining fifteen. Thus every subcubic graph of order seventeen packs. At order eighteen the proposed bound of 26 edges rules out a cubic graph, so the same reinsertion applies. For $`n\ge19`$, Sauer–Spencer applies directly.

## Why the enumeration is exhaustive

The code tries every nonincreasing degree sequence of the specified sum within the cap. The recursion fills the upper triangle in row order, reflecting the chosen entries into the lower triangle. It branches over sets of later neighbors that fill the remaining degree and never exceeds a prescribed degree. It discards a row if there are too few later positions. Every completed matrix is checked against the prescribed degrees.

It suffices that one labeling of every graph survives. Fix a labeling with degrees in the specified order whose full adjacency matrix read row by row is lexicographically greatest. In two rows $`j\lt i`$ of equal degree, ignore columns $`i,j`$. At their first difference the earlier row must have a one. Otherwise exchanging the two vertices increases the matrix. If the first differing neighbor is $`h\lt j`$, the first changed entry is $`(h,j)`$, and otherwise it is $`(j,h)`$. This proves the comparison used in `ordered`.

When choosing later neighbors of $`i`$, consider consecutive later columns $`j-1,j`$ of equal prescribed degree with identical current masks. The masks record exactly the incidences chosen so far. If column $`j`$ is still available, equality implies that $`j-1`$ has not yet been joined to $`i`$. Joining $`j`$ while skipping $`j-1`$ would allow a swap that increases the matrix first at $`(i,j-1)`$. This proves the pruning step in `choose`. All other degree and sum tests are necessary conditions. The counts are of surviving labeled matrices, so they may count isomorphic graphs more than once.

For each matrix the code recognizes the two exceptional graphs by order, number of isolates and identical closed neighborhoods of size four along each edge. Otherwise it assigns images in order, using unused vertices and excluding neighbors of the images of earlier neighbors. It then separately checks that all images occur and every edge maps to a nonedge. The proof needs only the successful certificates. A search failure outside the recognized exceptions makes the program fail.

## Reproduction

Run the following commands in the directory containing the source. The argument `extended` includes the degree caps above three at orders twelve through fourteen.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror check.cpp -o check
./check extended
```

The source has SHA-256 `a4d586412e2a65e1249ce8a049b40dcbaccbb94fdd96010876be406f432740f8`. With GCC 13.3.0 the check completed successfully, with empty standard error and SHA-256 `5716745ce68a127a581f80eeda1c2eca24f48c8781206d3bcbf3acf8c5a61883` for standard output. The following are the counts by order, degree cap and number of edges.

| Order | Cap | Edges | Labelings | Examples | Unhandled |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 3 | 7 | 75 | 0 | 0 |
| 9 | 3 | 8 | 193 | 0 | 0 |
| 10 | 3 | 10 | 981 | 0 | 0 |
| 11 | 3 | 12 | 5848 | 1 | 0 |
| 12 | 3 | 14 | 37374 | 0 | 0 |
| 13 | 3 | 16 | 224245 | 0 | 0 |
| 14 | 3 | 18 | 1158755 | 1 | 0 |
| 15 | 3 | 21 | 2329776 | 0 | 0 |
| 15 | 3 | 22 | 381322 | 0 | 0 |
| 10 | 4 | 9 | 1036 | 0 | 0 |
| 11 | 4 | 11 | 9072 | 0 | 0 |
| 11 | 5 | 10 | 4109 | 0 | 0 |
| 12 | 4 | 13 | 93581 | 0 | 0 |
| 12 | 5 | 12 | 45517 | 0 | 0 |
| 12 | 6 | 11 | 15394 | 0 | 0 |
| 13 | 4 | 15 | 1094640 | 0 | 0 |
| 13 | 5 | 14 | 599679 | 0 | 0 |
| 13 | 6 | 13 | 196283 | 0 | 0 |
| 13 | 7 | 12 | 58311 | 0 | 0 |
| 14 | 4 | 17 | 14296442 | 0 | 0 |
| 14 | 5 | 16 | 9145434 | 0 | 0 |
| 14 | 6 | 15 | 2959088 | 0 | 0 |
| 14 | 7 | 14 | 827911 | 0 | 0 |
| 14 | 8 | 13 | 227141 | 0 | 0 |
