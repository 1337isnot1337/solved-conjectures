# An eleven-point inequality from two joined triangles

**Necessary condition for the Conway graph, 12 December 2026.** The following four unlabelled induced counts obey

```math
C_A-4C_B-C_C-C_D\ \in\ 2\mathbb Z_{\ge0}.
```

The proof uses a local restriction on **all** pairs of disjoint triangles with precisely two cross edges. It makes no assumption about symmetry, prism count or lattice minimum. It rules out the two earlier integer assignments in [#1963](https://github.com/1337isnot1337/solved-conjectures/pull/1963), even with freedom to change the underlying host distributions. It does not rule out varying the eleven-point counts.

## Graphs being counted

Use triangles 012 and 345 with cross edges 03 and 14. The vertices outside them meeting both form a set $X$ of size eight. Indeed each sees exactly one vertex of each triangle. The remaining common-neighbour quotas for the nine pairs are as follows, using two different letters for the two remaining common neighbours of 2 and 5.

| | 3 | 4 | 5 |
| --- | --- | --- | --- |
| 0 | $a$ | | $b$ |
| 1 | | $c$ | $d$ |
| 2 | $e$ | $f$ | $g,h$ |

For each row below take the two triangles and the indicated five vertices with their contacts specified by this array. The last column gives **all** edges among the five. Each $C$ counts subsets of eleven vertices inducing that graph, without labels or distinguished triangles.

| Graph | Davis catalogue index, zero-based | Five vertices | Edges |
| --- | ---: | --- | --- |
| A | 437708 | $a,c,d,f,g$ | $ad,af$ |
| B | 508407 | $a,b,c,d,f$ | $ad,af,bc$ |
| C | 508947 | $a,c,d,f,g$ | $ad,af,dg$ |
| D | 508867 | $a,c,d,f,g$ | $ad,af,cg$ |

## A six-site inequality

For $`S\subseteq X`$ put $`k=\lvert S\rvert`$, let $e$ be the number of edges inside $S$, write $`z_v=\deg_S(v)`$ and let $`r=z_0+z_1+z_3+z_4`$. Put $`I=\{0,1,2,3,4,5\}`$. Then

```math
e+\sum_{i\in I}\binom{z_i}{2}+\sum_{x\in X}\binom{z_x+1}{2}
\le k^2-7k+33-r.
```

To see this, split the remaining vertices into $P$ meeting one of the six anchors and $R$ meeting none. They have sizes 52 and 33. Put $`t=\sum_{x\in X}z_x`$. Summing the common-neighbour counts between $S$ and the six anchors gives $`12k-2k=10k`$. The anchors themselves contribute $`4k+r`$ since four have three neighbours in $I$ and two have two. The points of $X$ contribute $`2t`$. Therefore

```math
\sum_{v\in P}z_v=6k-r-2t,\qquad
\sum_{v\in R}z_v=14k-2k-t-(6k-r-2t)=6k+r+t.
```

Now $`\sum_v z_v^2=12k+2k^2-2e`$. Insert the lower bounds $`z_v^2\ge z_v`$ on $P$ and $`z_v^2\ge3z_v-2`$ on $R$ to get the claimed inequality. For fixed $S$ its left side is monotone under addition of edges in $X$.

## The local restriction

Suppose $ad,af$ occur. **At most one** of the following eight edges can occur.

```math
bc,\ ce,\ cg,\ ch,\ dg,\ dh,\ fg,\ fh.
```

For any point of $X$ the neighbours it has in $X$ must have distinct row labels and distinct column labels. Indeed each of the three row anchors already has one common neighbour with the point in the row triangle if they are nonadjacent. For the anchor adjacent to it the quota is one from the start. The same applies to columns. Thus at $a$ a further neighbour would need row 0 and column 3, impossible. At $d$ and $f$ the neighbour $a$ blocks row 0 and column 3. Also $cd$ and $cf$ are impossible since $c$ is the common neighbour of 1 and 4, so the edges $1c,4c$ already lie in triangles with those two anchors. Finally $gh$ would have two common neighbours. Hence the only other possible edges besides the displayed eight are $bg,bh,eg,eh$.

Of the 28 pairs of displayed edges, eleven violate the row or column rule. They are one of $bc,ce$ with one of $cg,ch$, the pair $cg,ch$, one of $cg,ch$ with a second edge at its $g$ or $h$ from $d$ or $f$, and the pairs $dg,dh$ and $fg,fh$. For the others, transpose the array or exchange $g,h$ as needed. Apply the inequality with $k=6$ and the four known edges including $ad,af$. The five numerical columns give the three terms on the left, $r$ and the right side.

| Further edges | $S$ | $e$ | Anchor term | $X$ term | $r$ | Bound |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| $bc,ce$ | $abcdef$ | 4 | 6 | 10 | 8 | 19 |
| $bc,dg$ | $abcdfg$ | 4 | 7 | 10 | 7 | 20 |
| $bc,fg$ | $abcdfg$ | 4 | 7 | 10 | 7 | 20 |
| $cg,dh$ | $acdfgh$ | 4 | 8 | 10 | 6 | 21 |
| $dg,fh$ | $abdfgh$ | 4 | 10 | 11 | 5 | 22 |
| $dg,fg$ | $abdfgh$ | 4 | 10 | 12 | 5 | 22 |

All six rows violate the inequality. In the same way $bc,bg$ are impossible together, with the numbers of the second row on $abcdfg$. These exclusions do not require a prior bound on the full edge count in $X$.

## Counting

For each unordered pair of triangles distinguish one of the two cross edges, naming it 03. Retain the choice if $ad,af$ are present. The labelling is immaterial up to transposition and the order of $g,h$. Let $p$ count $bc,ce$ and let $q$ count the six remaining displayed edges. We proved $`p+q\le1`$.

Take $a,c,d,f$ plus one of $g,h$. This gives $`2-q`$ occurrences of A and $q$ occurrences of C or D with their roots distinguished. Taking $b$ or $e$ instead gives $p$ distinguished B occurrences. Thus the combination with coefficients $`1,-2,-1,-1`$ on distinguished occurrences contributes $`2(1-p-q)`$.

To erase the roots, graphs A, C and D each support just one such choice. Graph B supports two. For a direct check the only triangles in A, B and D are $012,345,03a,14c$. Graph C also has $5dg$. Its possible disjoint partners $012,03a,14c$ leave $c,c,0$ respectively without contacts to both triangles. For the original pair $012,345$ only $03$ works as the distinguished edge since $c$ has fewer than two contacts among the five. In the alternative pair $03a,14c$, the site $g$ lacks a contact to the first triangle when present. That leaves only B. In B, order the alternative pair as $03a,14c$ with matching $01,34$. The new $a,c$ positions are the original 2 and 5. The new $b,d,e,f$ positions represented in the subset are the original $b,d,f$ in positions $b,e,f$ respectively. Thus 5 has both required contacts to $b,d$ and 2 has just one to $f$. This gives exactly one further B occurrence, with $34$ distinguished. The [replay](check_pairs.py) tries each pair, each order and each distinguished cross edge. The ordered counts are 2, 4, 2, 2, including transposition. This proves the coefficient four and the claim.

## Checks and limits

Run `python3 check_pairs.py` in this directory. It checks all 28 pairs, the extra exclusion, and all choices on the four graphs using the lower triangle encodings of their catalogue entries. Inputs use the [Davis catalogue generator](https://github.com/1337isnot1337/conway-99/blob/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/workspace/subgraph_counts.py) in the order used by [c9911](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/check.py). The numerical indices are for locating the graphs. Only the four patterns matter in the theorem.

| Assignment by SHA-256 prefix | A | B | C | D | Left side |
| --- | ---: | ---: | ---: | ---: | ---: |
| 9866863f, first in #1963 | 49 | 10 | 38 | 9 | −38 |
| 0db95ca5, second in #1963 | 49 | 9 | 38 | 9 | −34 |
| 5478ea60, trial lift of c9911 | 52 | 3 | 38 | 6 | −4 |
| 3b7b931b, trial of c9918 | 52 | 1 | 38 | 6 | 4 |

Passing this inequality is necessary. It does not imply that a graph has these counts. See [sources](SOURCES.md) for related results and the [six-anchor variance test](HEIGHT.md) for the original fixed-support comparison.
