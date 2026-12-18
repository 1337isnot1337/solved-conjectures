# Equitable tournament coloring with one possible exception

**Theorem.** Every finite tournament has an equitable three-coloring in which all but at most one vertex satisfy the majority condition. At a possible exception the outdegree $d$ is odd, $d\lt31$, and exactly $(d+1)/2$ out-neighbors have the vertex's color. If all odd outdegrees are at least 23, allowing **one vertex of outdegree 21** as an exception to that hypothesis, there is a coloring with **zero violations**. This includes minimum outdegree at least 22. Both guarantees have deterministic polynomial-time algorithms.

Equitable means that the class sizes differ by at most one. There is no minimum outdegree hypothesis. The [tournament question](https://arxiv.org/pdf/1608.03040v1#page=7) asks for zero exceptions.

The [earlier proof](README.md) of OpenAI Codex and Cinna Davis gives two exceptions in general and one for minimum outdegree at least 12. It gives zero for minimum outdegree at least 28. We keep their random permutations of consecutive triples, generating polynomial and tail estimate. We add signed weights at pairs of positions and use the effect of moving one vertex across every interval on either side. A secondary ordering rule gives extra information when a move preserves the number of backward arcs.

[The subsequent tournament theorem](TOURNAMENT.md) removes all violations when the class sizes may vary. Its proof uses the order and interval bounds below with a different score.

## Consequences

* Any [smallest tournament counterexample](REDUCTIONS.md#consequences-for-a-smallest-counterexample) would need an odd outdegree at most 19 or at least two vertices of outdegree 21.
* In general one may delete at most one arc to get an equitably majority three-colorable digraph. At an exception of degree $2j+1$ delete one monochromatic outgoing arc. Both the allowed and actual counts are then $j$. If the other endpoint originally had odd outdegree, reversing the arc instead also works, since that endpoint gains one win and one unit of allowance.
* Suppose $S$ is a terminal set of size $s\ge2$, so every outside vertex beats every member of $S$. If $S$ has a majority three-coloring with every class of size at most $\lfloor s/2\rfloor$, the whole tournament has a majority three-coloring. Apply the theorem outside $S$, then permute names so a possible exception uses the smallest class in $S$. An outside vertex of a color used $m$ times in $S$ gains $s-2m$ in outdegree minus twice its same-color wins. This is nonnegative for all colors and positive for the smallest class. The only possible deficit was one. Thus a **terminal pair** suffices, using different colors on it.
* If $S$ itself admits an equitable majority three-coloring and $s=3$ or $s\ge5$, the whole coloring can be equitable. In this case $s-2\lceil s/3\rceil\ge1$ for every outside color. Match the largest outside classes with the smallest inside ones. Their sums differ by at most one. In particular a terminal triple works in either orientation.

## Order and distribution

Let $n$ be the original order. Number positions from zero, write $d_j$ for the outdegree at position $j$ and put $e_j=\min(d_j,43)$. For the proof choose an order in which no single-vertex insertion improves the following pair of objectives lexicographically. The algorithm only needs the interval inequalities and the priority rule for ties to the left derived below.

1. Maximize the number of arcs pointing toward earlier vertices.
2. Maximize $\sum_j j(n+1)^{e_j}$.

Append new vertices one by one, each beating every predecessor, until the length is a multiple of three and at least 93. All added arcs point toward earlier vertices and the original outdegrees are unchanged.

Read the vertices before a source $v$ from nearest to farthest. On every prefix the number of wins of $v$ is at least its number of losses. Otherwise moving $v$ before that prefix would improve the first objective. On the other side, read from nearest to farthest again. The number of losses is at least the number of wins on every prefix, by moving $v$ later. Both properties persist after appending the new vertices.

Call the source **tied** if some nonempty earlier prefix has equally many wins and losses. Such a prefix has even length $t\ge2$. A new vertex cannot be tied. Moving an original tied vertex at position $v$ before this prefix preserves the first objective and changes the second by

```math
\sum_{u=v-t}^{v-1}(n+1)^{e_u}-t(n+1)^{e_v}.
```

If any crossed $e_u$ exceeded $e_v$, this would be positive since $t\le n-1$. In particular, **both** immediate predecessors of a tied vertex have capped degrees at most its own.

Number consecutive triples from $i=0$, with positions $r=0,1,2$ within each triple. Give each triple an independent uniform permutation of the three colors. Each vertex beats its immediate predecessor, so the internal outdegrees in position order are either $(0,1,2)$ or $(1,1,1)$. Write $c$ for the source's internal outdegree. Let $a,b,f$ count other triples in which it wins against exactly one, two or three vertices respectively. Its total outdegree is $d=a+2b+3f+c$. Given its color, the number $X$ of same-color wins has generating polynomial

```math
\mathbb E[z^X]=\frac{z^f(2+z)^a(1+2z)^b}{3^{a+b}}.
```

## Counting the more serious failures twice

Write $k=\lfloor d/2\rfloor$ and let $u$ be one if $d$ is odd and below 31, and zero otherwise. Give the row score

```math
Z=\mathbf 1_{\{X\gt k\}}+\mathbf 1_{\{X\gt k+u\}}.
```

A total score below two proves the theorem. We also record the ordinary count using only the first indicator. In either calculation let $p(a,b,f,c)$ be the expected score of the row. For cutoff $h$, take the top $\max(0,a+b+f-h)$ coefficients of $(2+z)^a(1+2z)^b$ and divide their sum by $3^{a+b}$. Use $h=k$ for the first term and $h=k+u$ for the second.

## Adjusting the row bounds

Put $M=10^9$. Use positions $v=3i+r$ in the first $3K$ vertices, including in cyclic triples. All adjustments are in units of $1/M$. The unrestricted calculation uses $K=30$. The calculation for zero violations uses $K=31$ and omits odd degrees below 23 from both finite maximizations. We handle a single degree 21 afterwards.

| Calculation | Signed weights | Tie adjustments |
| --- | --- | --- |
| Unrestricted | [3,915 integers](one-weights.txt) | [1,636 terms](one-ties.txt) |
| Restricted degrees | [4,185 integers](zero-weights.txt) | [1,166 terms](zero-ties.txt) |

1. For each pair in different triples add a symmetric integer $W_{vw}$ at the winner and subtract it at the loser. Read the signed weights in lexicographic order of $(v,w)$ with $v\lt w$, skipping pairs within a triple and ignoring line breaks. These contributions cancel.
2. Each line in the tie file starts with $v,l$ followed by pairs $h,w$. For each pair, add $w$ at $v-l$ if $e_{v-l}\lt h$. Subtract $w$ at $v$ if $v$ is tied and $e_v\lt h$. Here $l$ is one or two, $h\le43$ and $w\ge0$. Every subtraction has a matching addition by the capped-degree property, so the total adjustment is nonnegative.

Thus the sum of the adjusted scores bounds the original expectation from above. We can bound the adjusted rows separately, even if individual adjustments are negative.

### The two interval checks

For a source in triple $i\lt K$, scan the other weighted triples to its left and right separately, starting at the nearest on each side. On the left keep the surplus of wins over losses, and on the right the surplus of losses over wins. Include the appropriate part of the source's own triple first. The starting surpluses in position order are as follows.

| Internal degrees | Left | Right |
| --- | --- | --- |
| $(0,1,2)$ | $(0,1,2)$ | $(2,1,0)$ |
| $(1,1,1)$ | $(0,1,0)$ | $(0,1,0)$ |

On each side try all eight win patterns against each subsequent triple. Scan positions $2,1,0$ on the left and $0,1,2$ on the right. Check the running surplus at **each** position. Require a nonnegative surplus on the right. On the left consider two cases.

* For a tied source use nonnegative surplus and apply the tie deductions. We can relax the requirement that a tie actually occurs when maximizing over this case, since every genuinely tied row is included.
* For an untied source require strictly positive surplus on every nonempty earlier prefix and omit the deductions. In a cyclic triple, position 2 already has a tie from its own preceding two members. Exclude this case for that position. An empty prefix may have surplus zero.

For each win add the corresponding integer pair weight and for each loss subtract it, on both sides. After $t$ triples on one side, keep just the largest such sum at each count vector $(a,b,f)$ for that side. Relative to the starting surplus, the current change on the left is $2(a+2b+3f)-3t$, and on the right it is the negative of that expression. Every continuation from equal counts therefore has the same feasibility and increments.

### Accounting for unweighted triples

Combine one terminal state from each side by adding their counts and weight sums. For each capped degree $e$, take the largest value of $\lceil M p(a',b',f',c)\rceil$ over

```math
a'\ge a,\quad b'\ge b,\quad f'\ge f,\qquad
d'=a'+2b'+3f'+c\lt260,\qquad \min(d',43)=e.
```

Allow zero at $e=43$ to cover omitted higher degrees. At each possible $e$ add the bonuses and applicable deductions from the tie table **before** maximizing over $e$. Add the combined signed pair weight. Maximize over the terminal states and the two tie cases. This bounds the row, excluding only its expected score if $d\ge260$. At those high degrees the degree-dependent adjustments vanish and the signed pair weights were already included.

The [checker](check_one.py) records all counts with $d\lt260$, capping each coordinate at $K-1$, then takes suffix maxima on all three coordinates within each degree bin. Since every query coordinate is at most $K-1$, capping preserves every comparison used by the maximum. For each triple sum the three row bounds for each possible internal orientation and take the larger sum.

## Unweighted range and tail

Write $g$ for wins in strictly earlier triples and $w$ for wins against the $r$ predecessors in the vertex's own triple. The left interval bound gives $3i+r\le2(g+w)$. Since $2w-r\le c$ and $g\le\min(d-c,i+b+2f)$, we get

```math
3i\le2d-c,\qquad i\le2b+4f+c.
```

For each $K\le i\lt160$ and each $c$, take the largest rounded-up expected row score in units of $1/M$ compatible with these inequalities and $d\lt260$, allowing zero. The checker stores each case at the largest allowed index capped at 159 and takes suffix maxima. For each triple it again uses the larger sum for the two orientations. These bounds are nonnegative, so they also cover absent triples.

A triple containing $s$ wins contributes a factor at most $1+s/3\le(4/3)^s$ to $\mathbb E[2^X]$. Markov's inequality gives $\Pr(X\gt d/2)\le(8/9)^{d/2}$. For the ordinary count charge at most $480(8/9)^{130}$ for degrees at least 260 among the first 160 triples. On later triples use $d\ge3i/2$ and $(8/9)^3\lt(11/12)^4$ to sum a geometric series. The omitted contribution to the ordinary count is at most

```math
R=480(8/9)^{130}+36(11/12)^{160}\lt 1399/10^7.
```

The score $Z$ costs at most twice as much in the tail. The following finite numerators are in units of $1/M$. The totals use the exact rational tail.

| Calculation | Score | First $K$ triples | Triples $K$ through 159 | Tail | Total below |
| --- | --- | --- | --- | --- | --- |
| Unrestricted | Ordinary violations | 1880961524 | 18661013 | $R$ | 1.8997625 |
| Unrestricted | Double penalty where required | 1960284557 | 37321774 | $2R$ | 1.9978861 |
| Restricted degrees | Ordinary violations | 973191809 | 15870939 | $R$ | 0.9892027 |

The second expectation is below two, proving the one-exception result. The first also gives probability greater than $0.05$ of at most one violation without the restrictions on its location and excess. Removing the appended suffix leaves all original out-neighborhoods unchanged. The complete triples and at most one partial triple among the original vertices ensure equitability.

## Allowing one outdegree of 21

Suppose every odd degree is at least 23, except possibly one of degree 21. For $n\le21$ all degrees are even, so the one-exception result already gives zero. Otherwise the appended vertices have outdegree at least 22. If there is no degree 21, the third calculation above gives an expected count below one, as required.

For the unique degree 21, use $e_v=23$ in the ordering and tie file, leaving all other ranks unchanged. The argument for the two interval checks uses the assigned ranks throughout and still applies. In the probability bound at this one vertex only, use the profile $(a+2,b,f,c)$ of degree 23, as if two extra independent triples each contributed a single win. This profile dominates the actual counts on the weighted triples. It still satisfies both index inequalities in the unweighted range since only $a$ and $d$ increased. Thus the third calculation bounds the expectation with this one probability replaced.

If $X$ counts the actual same-color wins and $J$ is an independent binomial variable with two trials and success probability $1/3$, the loss is

```math
\Pr(X\gt10)-\Pr(X+J\gt11)
=\frac{4\Pr(X=11)-\Pr(X=10)}9
\le\frac{240787456}{31381059609}\lt0.0077.
```

The checker uses the generating polynomial for every $a+2b+3f+c=21$ with $0\le c\le2$. Consequently the actual expectation is below $0.9892027+0.0077\lt1$. This proves the zero-violation claim.

## Finding the coloring and checking the bound

Start from any order. Use an improving move whenever the backward arc count increases, or when a tied move to the left crosses a vertex of larger capped degree. These are the only improvements needed for the two interval properties. The first objective is bounded by $\binom n2$ and the second by $n^2(n+1)^{43}$. They are nonnegative integers and each move increases their lexicographic pair. Thus a polynomial number of moves suffices and each scan takes polynomial time.

Fix the triple permutations one by one. For each of the six choices compute the conditional expected sum of $Z$. Under the restricted degree hypothesis use twice the actual ordinary count instead. Both initial expectations are below two. At any vertex condition on its color, averaging over the three colors if its own triple is still unfixed. The fixed triples contribute a known number of same-color wins. The other unfixed triples use the same generating polynomial as before. These expectations take polynomially many arithmetic operations on numbers of polynomial bit length. Keep the choice with the smallest conditional expectation. The mean of the six choices was the previous expectation, so the expectation never increases. At the end it is an integer below two.

[construct_one.py](construct_one.py) implements this algorithm. Supply the outgoing bit masks in vertex order, with bit $j$ recording a win against vertex $j$, numbered from zero. For example, run `python3 construct_one.py 2 4 1` on a directed triangle. The program counts failures only among the original vertices. Dummy vertices never contribute to an original vertex's wins, so the same argument applies without explicitly storing them.

Run `python3 check_one.py` with all four weight and tie files beside it and assertions enabled. The weights were obtained by numerical optimization of smoothed row bounds and rounding. The verifier uses only integer and rational arithmetic. See [the review record](README.md#follow-up-on-issue-1762) for scope and attribution.
