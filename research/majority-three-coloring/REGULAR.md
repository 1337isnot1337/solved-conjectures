# Majority three-coloring of regular digraphs

[Question 4 in §5 of Kreutzer, Oum, Seymour, van der Zypen and Wood, p. 8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i2p25/pdf/#page=8) asks whether every regular digraph has a majority three-coloring. Here a finite loopless digraph has at most one arc in each direction between distinct vertices. Opposite arcs are allowed. Every vertex has exactly $k$ incoming and $k$ outgoing arcs. It may have at most $\lfloor k/2\rfloor$ outgoing neighbors of its color.

**Partial results for [#2572](https://github.com/1337isnot1337/solved-conjectures/issues/2572), within [#1762](https://github.com/1337isnot1337/solved-conjectures/issues/1762).** Every regular degree at least 77 works, even for lists of three colors. The first degree still open here is five. The [reduction in Lean](REGULAR-LEAN.md) leaves 36 odd degrees $5,7,\ldots,75$ with no bound on graph order.

| Scope | Result | Evidence |
| --- | --- | --- |
| $k\le4$ or $k=6$, any order | Majority coloring even with separate permutations of three labels on the arcs | [Incident degree proof and Lean files](REGULAR-LEAN.md) |
| $k=5$ | A digon at every vertex suffices. Marking some single arcs allows vertices without digons as well. | [Marked arcs](REGULAR-DIGONS.md) and [Lean proof](../../lean/Conjectures/MajorityRegular/Marked.lean) |
| $k=5,6$, at most 17 vertices | An equitable majority coloring, with class sizes differing by at most one | [Counting and finite search below](#degrees-five-and-six-through-order-17) |
| Every $k$ | A sufficient condition is that distinct directed walks with common endpoints have combined length at least 29. In particular this covers oriented graphs of underlying girth at least 29. | [Walks and random palettes](REGULAR-WALKS.md) with exact checks |
| $k=73$, any order | Three common colors under a pairwise intersection bound or a grouping condition. Individual repair without these hypotheses. | [Proof and five checks](OVERLAP.md) |
| $k=73$, at most 4,874 vertices | Arbitrary lists of three colors. The order bound holds for every minimum outdegree at least 73. There is also a block condition for arbitrary orders. | [Capacity argument](CAPACITY-REPAIR.md) and [integer checks](check_capacity_repair.py) |
| $k=77,78$ | Arbitrary lists of three colors | [Direct suppression](REGULAR-77.md) and [a paired estimate](REGULAR-PAIRED.md), plus the [Lean proof](REGULAR-LEAN.md#the-paired-comparison-at-77-and-78) |
| $79\le k\le82$ | Arbitrary lists of three colors | [Transfer for one occurrence](REGULAR-79.md) and [Lean proof](REGULAR-LEAN.md) |
| $k=83,84$ | Arbitrary arc permutations, hence also arbitrary lists of three colors | [Nine-site averaging](REGULAR-83.md) and [Lean proof](REGULAR-LEAN.md) |
| $k\ge85$ | Arbitrary arc permutations, hence also arbitrary lists of three colors | [Pivotal estimate](REGULAR-PIVOTAL.md) and [Lean proof](REGULAR-LEAN.md) |

The [weighted increments argument](REGULAR-WEIGHTED.md) gives a second proof for the two pairs of degrees from 79 through 82. The [earlier overlap proof](REGULAR-LISTS.md) gives a separate result at unequal degrees, including minimum outdegree 123 and maximum indegree 129. At degree five, [every maximum three-cut can fail](#a-linear-loss-for-maximum-three-cuts). A strongly connected family has linearly many violations at every optimum and a linear extra cost for a majority coloring.

The general regular question remains open here. The [tournament theorem](TOURNAMENT.md) assumes exactly one arc between each pair. The regular question allows missing pairs and digons.

## Reductions and scope

[Anastos, Lamaison, Steiner and Szabó, p. 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i2p31/pdf#page=5) give degrees through four, discuss the range starting at 144 from the original local lemma argument, and explain the following reduction. Make a left and a right copy of the vertices and join left $x$ to right $y$ for each arc $x\to y$. At positive degree this regular bipartite graph has a perfect matching by Hall's theorem. Delete the corresponding arcs. Each vertex loses one incoming and one outgoing arc. If the original degree was even, restoring these arcs after coloring increases the allowance and the number of possible new matches by one each. This preserves the class sizes and any list restrictions.

In a regular digraph every cut has the same number of arcs in both directions. In particular a source strong component has no arcs to the rest. Removing it and iterating shows that all components are isolated. Thus the order bound below can be applied component by component. To maintain equitability, permute each new component's colors so that its largest classes go to the smallest totals so far.

## Degrees five and six through order 17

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

### Order 16

Here take a six-set $S$, so $R$ again has size ten. Keep $X$ and $Y_j$ as before. Let $T$ count vertices in $S$ with exactly two successors in $S$, and put $Y=Y_5$, $Z=Y_0$. For each of the $\binom{16}{6}=8008$ choices consider the score

```math
W=9(X-1)-3\binom X2+3\binom Y2+TZ.
```

If $X\ge 1$, then $(X-1)(9-3X/2)\ge0$ since $X\le6$, so $W\ge0$. We will find a negative score.

Over all six-sets, the sum of $X$ is $16(10\cdot45+5\cdot10+1)=8016$, by fixing one member and choosing three, four or five of its successors. For each unordered pair $u,v$, write $a,b$ for the indicators of $u\to v,v\to u$, and $c$ for their number of common successors. Their closed outgoing neighborhoods intersect in $\ell=a+b+c$ vertices.

Let $H$ be the number of six-sets with both centers counted by $X$, $P$ the number with both counted by $Y$, and $J$ the number with one counted by $T$ and the other by $Z$. Then

```math
3(H-P)-J\ \ge\ 6(\ell-1).
```

Here are the values of the left side, with columns indexed by $c$.

| $a+b$ | 0 | 1 | 2 | 3 | 4 | 5 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 22 | 48 | 57 | 33 |
| 1 | 0 | 47 | 97 | 129 | 33 | |
| 2 | 105 | 243 | 317 | 357 | 303 | |

To reproduce the table, use $x,z$ to indicate membership of $u,v$ in $S$. Among the other 14 vertices, choose $i,m,f$ from the $5-a-c$ successors unique to $u$, the $5-b-c$ unique to $v$, and the $c$ common successors, respectively. Fill the remaining $6-x-z-i-m-f$ places from the vertices in none of these three sets. Multiply the four binomial counts. The two successor counts in $S$ are $az+i+f$ and $bx+m+f$. This determines every contribution to $H,P,J$. The function `check_sixteen` in [the checker](check_regular_five.py) does the arithmetic.

Each vertex belongs to six closed outgoing neighborhoods by regularity. Hence $\sum\ell=16\binom62=240$ over the 120 pairs. Summing the pair inequality gives

```math
\sum_S W\ \le\ 9(8016-8008)-6(240-120)=-648.
```

Choose a set with $W\lt 0$. Now $X=0$, so we can give $S$ color one. The other members of $S$ outside the $T$ counted vertices have at most one successor in $S$. Thus $e(R)=20+e(S)\le26+T\le32$. In particular

```math
3\binom{Y_5}{2}+Y_0\max(0,e(R)-26)\lt9.
```

We again need a split of $R$ into two fives.

### Order 17

Choose a six-set $S$, leaving eleven vertices in $R$. We need a 5–6 split of $R$. Put $`V_4=\#\{v\in S:|N^+(v)\cap S|\ge4\}`$ and set $z=(X,V_4,Y_3,Y_4,Y_5)$. We use a quadratic integer polynomial $P$ in these five counts. The coefficients are in the function `polynomial` in [the exact checker](check_regular_seventeen.py). The following describes the whole certificate. It requires only addition, multiplication and binomial counts.

Let $z_i$ be the contribution of a single vertex to $z$. A member of $S$ with four or five successors in $S$ contributes to **both** of the first two coordinates. Define

```math
\begin{aligned}
p_0&=P(0),\qquad p_i=P(z_i)-p_0,
\\ p_{ij}&=P(z_i+z_j)-p_0-p_i-p_j,
\\ B_{ij}&=16p_0+136(p_i+p_j+16p_{ij}).
\end{aligned}
```

Since $P$ has degree at most two, $P(z)=p_0+\sum_i p_i+\sum_{i\lt j}p_{ij}$. Hence $\sum_{i\lt j}B_{ij}=16\cdot136P(z)$.

As before, a pair is described by $a,b,c$, taking $a\ge b$ by symmetry. The checker finds that for every one of the 16 possible types,

```math
\sum_{|S|=6}\left(B_{ij}-16\left[4623(16(a+b)-10)+2450(16c-20)\right]\right)
\ \le\ -2529056.
```

It suffices for each type to form the two rows on vertices 0 and 1, give them $c$ common successors and disjoint remaining successors away from 0 and 1, then visit each of the $\binom{17}6=12376$ six-sets. Relabeling the other vertices does not affect the sum. Across all pairs, $\sum (a+b)=17\cdot 5$ and $\sum c=17\binom52$ by counting arcs and pairs of predecessors. Thus both correction terms vanish in the sum over pairs. Some $S$ satisfies $P(z)\lt0$.

For the implication of this sign, list all nondecreasing sequences of six internal outdegrees in $S$ and eleven in $R$, with entries from zero to five. Retain precisely those with $e(R)=e(S)+25$, by balance across the cut. Of these 38,572 pairs of sequences, every one with $P(z)\lt0$ has $X=0$. The maximal remaining profiles for $R$, ordered by the domination relation below, are exactly the ten in the second table. These two finite checks are independent of the search for a split.

### Finite split lemma

For each vertex, call its set of successors in the remaining set (including any added isolated vertex) its row. Rows of length at most two impose no restriction. Sort the other lengths in decreasing order, writing them as a string. Domination means coordinatewise comparison after padding on the right with zeros. For a ten-set the inequalities just proved imply that the string is dominated by one of the following eight strings. Only the first five are needed at orders 14 and 15.

| Dominating string | Search prefixes including the root |
| --- | ---: |
| `44444444` | 3,128,724 |
| `444444433` | 2,991,244 |
| `5444433333` | 269,153 |
| `54444433` | 158,625 |
| `5444444` | 106,822 |
| `553333333` | 5 |
| `55443333` | 1,520 |
| `5544443` | 232,272 |

For the eleven-set at order 17, the corresponding table is

| Dominating string | Search prefixes including the root |
| --- | ---: |
| `44443333333` | 6,278 |
| `4444433333` | 735,918 |
| `44444433` | 94,998 |
| `54433333333` | 28,430 |
| `544433333` | 16,808 |
| `5444433` | 4,994 |
| `5533333333` | 211,442 |
| `55433333` | 1,045 |
| `554433` | 815 |
| `55533` | 236 |

At orders 14–16 the first part of [the checker](check_regular_split.cpp) verifies domination by listing every nonincreasing sequence of $m$ lengths between zero and five obeying the inequalities, before adding the isolated vertex. One may enlarge every active row to its corresponding length in a dominating string and supply any additional required rows, always avoiding the center and repeated successors. A valid split for the larger rows works for the original ones. No indegree condition is used in this step.

For each displayed string the C++ search proves that **no choice of the indicated rows can jointly rule out every balanced split**. Name the centers in string order. There are $\binom{9}{4}=126$ splits of a ten-set up to exchanging the two parts. On eleven vertices the five-element side determines the split, so there are $\binom{11}5=462$ possibilities. A candidate row of length $d$ rules out exactly the splits with at least three of its entries on its center's side. For $d=3,4,5$ the counts are $6,21,45$ on ten vertices and $28,91,181$ on eleven vertices.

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
python3 check_regular_seventeen.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror check_regular_split.cpp -o /tmp/check_regular_split
/tmp/check_regular_split
python3 check_regular_lists.py
python3 check_regular_walks.py
python3 check_regular_weighted.py
python3 check_regular_paired.py
python3 check_regular_77.py
python3 check_regular_77_lean.py
python3 check_regular_79.py
python3 check_regular_83.py
```

The [paired checker](check_regular_paired.py) reads [the integer multipliers](regular-paired.txt) from its directory. It must pass together with [the direct checker](check_regular_77.py) for the argument at degree 77. The [separate numerical check](check_regular_77_lean.py) reads the 25 plans and sparse coefficients from the Lean files and checks the variant used in the formal proof. The [Lean guide](REGULAR-LEAN.md) gives the separate commands and declaration names for the formal results. Neither finite obstruction above is a counterexample to majority coloring.

## Sources and verification status

The original journal question explicitly gives the range $k\ge144$. [Anastos et al.](https://arxiv.org/pdf/1911.01954#page=14) also discuss the stronger hypergraph condition at degree five. Each edge of that hypergraph consists of a vertex and its successors. Avoiding four copies of any color on each such edge suffices, while Question 4 tests only the center's color.

The search on 15 December 2026 covered the journal and preprint, the sparse and [fractional](https://arxiv.org/abs/2610.11997) follow-ups, citation searches, the repository's two permanent branches, issue and PR discussions and the [prior-art venues](../../docs/prior-art-venues.md). We also checked [Wang and Wu](https://ijmttjournal.org/public/assets/volume-69/issue-1/IJMTT-V69I1P505.pdf), the public abstract of [Cai, Xia and Yan](https://doi.org/10.1007/s10255-025-0002-0), the [Graph Theory AI Eulerian argument](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/attacks/1608.03040__04/output.md) and [finite experiments](https://github.com/aleksanderkatan/majority-coloring-brute-attempts). The Eulerian argument states a regular threshold of 197. The search found no full resolution of Question 4. The search was bounded, some requests were rate-limited and several direct database pages were inaccessible. A follow-up on 16 December checked regular and high-girth variants, including [work on random processes](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/jlms.70010). We make no claim of priority or optimality.

Clear1nsight directed the research using OpenAI Codex, six GPT-6.3-Astra research roles and two GPT-6-Luna research support roles. Astra researchers developed and cross-checked the probabilistic estimates, structural arguments and obstructions. An Astra researcher developed and formalized the weighted crossing at degree 85, the nine-site refinement at 83 and the list arguments at 81, 79 and 77. Codex developed the incident degree proof, extended the transfer to all higher degrees, combined the 79 and 81 list cases in one proof, compressed the degree-77 certificate for kernel verification, integrated the Lean proofs and checked the finite cases and numerical certificates. Luna checked proposed arguments, including conditioning, tie breaks and the scope of partial conclusions. Independent implementations agreed on the residual profiles, the weighted estimates and the two halves of the degree-77 calculation. A separate calculation of the walk bounds used polynomial convolution and upper bounds from secants. These checks ran on the external contributor host. Independent human review and a maintainer replay of Question 4 are pending.
