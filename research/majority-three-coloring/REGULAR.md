# Majority three-coloring of regular digraphs

[Question 4 in §5 of Kreutzer, Oum, Seymour, van der Zypen and Wood, p. 8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i2p25/pdf/#page=8) asks whether every regular digraph has a majority three-coloring. Here a finite loopless digraph has at most one arc in each direction between distinct vertices. Opposite arcs are allowed. Every vertex has exactly $k$ incoming and $k$ outgoing arcs. It may have at most $\lfloor k/2\rfloor$ outgoing neighbors of its color.

**Partial results for [#2572](https://github.com/1337isnot1337/solved-conjectures/issues/2572), within [#1762](https://github.com/1337isnot1337/solved-conjectures/issues/1762).**

* [Every degree at least 113](REGULAR-LISTS.md) works even with an arbitrary list of three distinct colors at each vertex.
* Degrees five and six work through order 15. These colorings can also be equitable, with class sizes differing by at most one.
* At degree five, every maximum three-cut can fail. In a strongly connected family, the minimum number of violations among maximum three-cuts and the extra cost needed for a majority coloring both grow linearly with the order.

The general regular question remains open here. The [tournament theorem](TOURNAMENT.md) assumes exactly one arc between each pair. The regular question allows missing pairs and digons.

## Reductions and scope

[Anastos, Lamaison, Steiner and Szabó, p. 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i2p31/pdf#page=5) give degrees through four, discuss the range starting at 144 from the original local lemma argument, and explain the following reduction. Make a left and a right copy of the vertices and join left $x$ to right $y$ for each arc $x\to y$. At positive degree this regular bipartite graph has a perfect matching by Hall's theorem. Delete the corresponding arcs. Each vertex loses one incoming and one outgoing arc. If the original degree was even, restoring these arcs after coloring increases the allowance and the number of possible new matches by one each. This preserves the class sizes and any list restrictions.

In a regular digraph every cut has the same number of arcs in both directions. In particular a source strong component has no arcs to the rest. Removing it and iterating shows that all components are isolated. Thus the order bound below can be applied component by component. To maintain equitability, permute each new component's colors so that its largest classes go to the smallest totals so far.

## Degrees five and six through order 15

It suffices to handle degree five. Through order 12 use the [density bound](README.md#the-dense-digraph-case), since $5\gt 7n/17$. Now let $13\le n\le15$. Choose a uniform five-set $S$ and set $R=V\setminus S$, $m=n-5$. Write $X$ for the number of vertices in $S$ with at least three successors in $S$, and $Y_j$ for the number in $R$ with exactly $j$ successors in $R$. For a uniform class of size $b$ the expected number of its vertices with $j$ successors in it is

```math
E(b,j)=b\binom{5}{j}\binom{n-6}{b-1-j}\bigg/\binom{n-1}{b-1}.
```

Indeed, given a vertex in the class, the other $b-1$ members form a uniform sample from its five successors and $n-6$ other vertices. Use $\mathbb E X=E(5,3)+E(5,4)$ and $\mathbb E Y_j=E(m,j)$.

At order 13, $\mathbb E(X+Y_5)=32/33$. Hence some $S$ has $X=Y_5=0$. Give $S$ color one and split $R$ uniformly into two fours. A vertex of $R$ has at most four successors there. Its probability of matching three of them is at most $\binom{4}{3}/\binom{7}{3}$. The expected total is at most $32/35$, so some split works. This argument uses only the outdegrees.

At orders 14 and 15, respectively,

```math
\mathbb E\left[X+Y_0+\tfrac12(Y_1+Y_5)\right]
=\frac{134}{143},\quad \frac{165}{182}.
```

Choose $S$ with the expression inside the expectation below one. Then $X=Y_0=0$ and $Y_1+Y_5\le1$. Let $e(U)$ count arcs internal to a set $U$. By regularity the arcs from $R$ to $S$ number $25-e(S)$. Consequently

```math
\sum_j jY_j=e(R)=5(m-5)+e(S)\le5(m-5)+10.
```

Give $S$ color one. If $m=9$, add an isolated vertex to $R$. We seek a split of the resulting ten vertices into two fives with at most two matches at each vertex. Discarding the extra vertex then gives the prescribed class sizes.

### Finite split lemma

For each vertex, call its set of successors in the ten-set its row. Rows of length at most two impose no restriction. Sort the other lengths in decreasing order, writing them as a string. Domination means coordinatewise comparison after padding on the right with zeros. The inequalities just proved imply that the string is dominated by one of the following five strings.

| Dominating string | Search prefixes including the root |
| --- | ---: |
| `44444444` | 3,128,724 |
| `444444433` | 2,991,244 |
| `5444433333` | 269,153 |
| `54444433` | 158,625 |
| `5444444` | 106,822 |

The first part of [the checker](check_regular_split.cpp) verifies this by listing every nonincreasing sequence of $m$ lengths between zero and five obeying the inequalities, before adding the isolated vertex. One may enlarge every active row to its corresponding length in a dominating string and supply any additional required rows, always avoiding the center and repeated successors. A valid split for the larger rows works for the original ones. No indegree condition is used in this step.

For each displayed string the second part proves that **no choice of the indicated rows can jointly rule out every balanced split**. Name the centers in string order. There are $\binom{9}{4}=126$ splits up to exchanging the two parts. A candidate row of length $d$ rules out exactly the splits with at least three of its entries on its center's side. For $d=3,4,5$ the counts are $6,21,45$ respectively.

The search assigns one row at a time and keeps the set of splits still possible. An empty set would be a counterexample. It uses two reductions.

1. For each later center, find the largest number of currently possible splits excluded by any of its rows. If, after the proposed row, more splits remain than the sum of these upper bounds, the branch cannot exclude them all.
2. Two vertices strictly after the current center are interchangeable if they have the same prescribed length and the same membership in every earlier row. Within each such block the new row need take only an initial segment. Any choice can be put in this form by a permutation fixing the earlier rows and the current center. The permutation acts on the set of unordered balanced splits.

The search never empties the possible set. This proves the lemma and the order bound. A second Python enumeration reproduced the prefix counts.

## A linear loss for maximum three-cuts

The [earlier 11-vertex example](https://github.com/1337isnot1337/solved-conjectures/issues/1762#issuecomment-7653015171) exhibits a cycle of cost-preserving moves. Here the failure holds for **every** maximum three-cut, including every possible choice among ties.

Count each monochromatic arc as one unit of cost. Minimizing cost maximizes the number of crossing arcs. At a minimum each vertex has at most three incident arcs of its color, since the ten incident arcs split into three color counts and the vertex could choose a smallest one. Thus a violating vertex has exactly three matching outgoing arcs and no matching incoming arc.

Use the fifteen rows in `CUT` in [the checker](check_regular_five.py), starting at vertex zero. Up to permuting colors the full table through cost eight is

| Cost | Violating vertices | Colorings up to permutation |
| ---: | ---: | ---: |
| 7 | 1 | 6 |
| 8 | 0 | 8 |

The checker introduces colors in order of first appearance, charging each arc when the higher numbered endpoint is assigned. Nonnegative charges justify discarding prefixes of cost above eight. The six optima are precisely `000011112222xyz` with `xyz` a nonconstant binary string. Vertices 12, 13 and 14 form a directed triangle. The tail of its one monochromatic arc also sees two external successors of its own color. The coloring `000011112222012` is valid at cost eight. A separate unpruned enumeration of all $3^{15}=14{,}348{,}907$ labeled colorings confirmed 36 optima, 48 colorings of cost eight and 847,872 majority colorings in total.

**Strongly connected family.** The checker also verifies that vertices 0 and 5 differ in every coloring of cost at most eight, and deleting $0\to5$ preserves strong connectivity. Take $h\ge1$ copies with this arc deleted. Join vertex 0 of each copy to vertex 5 of the next cyclically, preserving both degrees and making the whole graph strongly connected.

An internal coloring of cost at most seven in a copy would have cost at most eight after restoring its deleted arc. That arc must then be bichromatic. Thus the internal cost is at least seven, with equality only in the defective patterns above. The triangle's outgoing arcs are unchanged. Repeating the same optimum in every copy attains $7h$. Every optimum has this cost, with all intercopy arcs bichromatic and exactly one violating vertex per copy. Every majority coloring costs at least $8h$, attained by repeating the displayed valid coloring. The gap is $h$ on $15h$ vertices.

## A limitation of choosing the first class

The twelve rows in `FIRST` in [the same checker](check_regular_five.py) show that one cannot always find a class $A$ such that

* every member has at most two successors in $A$, and
* every nonmember has at least two successors in $A$.

The second property would leave residual outdegree at most three. The checker tests both degrees and simplicity, checks all 4,096 subsets and finds none obeying both properties. Exactly 125 obey the first and fail the second at just one vertex. The coloring `000001112221` has at most three of each color in each set formed by a vertex and its five successors. It therefore satisfies the required two-match bound.

## Reproduction

From this directory run the following with assertions enabled.

```sh
python3 check_regular_five.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror check_regular_split.cpp -o /tmp/check_regular_split
/tmp/check_regular_split
python3 check_regular_lists.py
```

The checks for degree five do not enter the [large-degree proof](REGULAR-LISTS.md). The two obstructions concern specific strategies, and both graphs admit majority colorings.

## Sources and verification status

The original journal question explicitly gives the range $k\ge144$. [Anastos et al.](https://arxiv.org/pdf/1911.01954#page=14) also discuss the stronger hypergraph condition at degree five. Each edge of that hypergraph consists of a vertex and its successors. Avoiding four copies of any color on each such edge suffices, while Question 4 tests only the center's color.

The search on 15 December 2026 covered the journal and preprint, the sparse and [fractional](https://arxiv.org/abs/2610.11997) follow-ups, citation searches, the repository's two permanent branches, issue and PR discussions and the [prior-art venues](../../docs/prior-art-venues.md). We also checked [Wang and Wu](https://ijmttjournal.org/public/assets/volume-69/issue-1/IJMTT-V69I1P505.pdf), the public abstract of [Cai, Xia and Yan](https://doi.org/10.1007/s10255-025-0002-0), the [Graph Theory AI Eulerian argument](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/attacks/1608.03040__04/output.md) and [finite experiments](https://github.com/aleksanderkatan/majority-coloring-brute-attempts). The Eulerian argument states a regular threshold of 197. The search found no full resolution of Question 4. The search was bounded, some requests were rate-limited and several direct database pages were inaccessible. No priority claim or optimality claim for 113 is intended.

Clear1nsight directed this contribution using OpenAI Codex, two GPT-6.3-Astra researchers and GPT-6-Luna for research support. Luna checked the conditioning and branching steps and suggested clarifying private trials and padded clauses. The computations were run on an external contributor host. The finite split lemma and the five smaller odd degrees in the list theorem use the reproducible calculations above. These checks have not had independent human review or a maintainer replay.
