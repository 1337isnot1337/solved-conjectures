# An exact count for four active parts in rank four

For [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659), the [rank-four result](RANKFOUR.md) forces two pairs of active parts at $`r=k=4`$. This allows an exact count on the same intervals. We use [the construction for two parts](DOUBLE.md#1-the-construction) twice. The upper bound must allow the two pairs to share marks and also account for a pivot seeing marks of the other pair.

Write $`S=n-T_4(n,c)`$ as in [MULTI.md](MULTI.md). Thus $`S`$ is the maximum number of vertices with no twin in a maximal $`K_5`$-free graph on $`n`$ vertices with at least $`t_4(n)-cn\log_2 n`$ edges. Fix $`3/4\lt\alpha=c\log_2 3\le1`$. For $`L=\log_3 n`$ and an integer $`m>1`$ set

```math
 \begin{aligned}
 B&=\lfloor\alpha nL\rfloor-t_4(n)+t_4(n-4),
 \\ H&=\left\lfloor\frac{B+14m-6m(m-1)+4\cdot2^m+6}{m-1}\right\rfloor.
 \end{aligned}
```

**Theorem.** For some $`\xi\gt0`$ depending only on $`\alpha`$ and every sufficiently large $`n`$ with $`3^{m-\xi}\le\alpha n/4\le 3^m`$,

```math
                       S=4+8m+H+3\mathbf 1_{\{\alpha=1\}} .
```

The [capacity extension](RANKFOUR.md#interior-coefficients-above-powers) also covers some orders just above a power when $`\alpha\lt1`$. This is a written partial result on [Tyomkyn and Uzzell's Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22). The main structural inputs are Cinna Davis's [rigidity lemma](WINDOW.md#1-rigidity-of-the-main-choices) and [core estimates](CORE.md), followed by the [representative argument](DOUBLE.md#2-net-savings-and-distinct-representatives), [first recipients](STAR.md#2-a-first-recipient-for-every-pivot) and [rank-four count](RANKFOUR.md).

## 1. Construction

Reserve four pivots, one for each of four balanced parts on the other $`n-4`$ vertices. Pair the labels as $`\{1,2\}`$ and $`\{3,4\}`$. Join the two pivot pairs by all four edges, keeping each pair independent. For each pair use the $`r=4`$ construction of [DOUBLE.md](DOUBLE.md#1-the-construction), with its two active labels the labels of the pair and its two numerical labels the other two parts in increasing order. Here are the details of combining the constructions.

* Each pair uses its own $`m`$ rows of marks, one mark per part in each row. In its array remove the edge between the two active marks in each row. Remove all cross pairs from the last numerical mark of each row to the marks of every other row in that array.
* Assign each user to just one pair. For each pair, in each of its active parts take distinct words on the other three labels. Include all $`2^m`$ words on the two numerical labels and the constant word on the other active label with all its one-position changes. Add one user in the first numerical part with constant word on the last numerical label. A letter deletes the cross edge to the indicated mark of that row in the assigned array. All other cross edges are present.
* Both pivots of the pair see every mark of that array and all users of the pair with wholly numerical words. The other users of this pair see just their own pivot. There are no other edges.

Use exactly $`H`$ users. As in (3) of [MULTI.md](MULTI.md), $`H=\alpha n-\Theta(n/L)`$. If $`\alpha\lt1`$, divide the $`H-2`$ active words as evenly as possible across the four parts, then place the two numerical users of the opposite pairs. If $`\alpha=1`$, fill three parts except for marks and **one** unmarked nonuser per part, and use the remaining users in the fourth. Each filled part takes at most $`n/4\le3^m`$ users. The fourth takes $`n/4-\Theta(n/L)`$. In this endpoint allocation, subtract any numerical user of the other pair in a part before assigning the active words there. The active counts fit the $`3^m`$ words and contain all the required words since $`2^m=o(n/L)`$. Outside the three indicated singleton cases, each part has many unmarked nonusers.

The edge count is

```math
 t_4(n-4)+4+2\big(8m-m-3m(m-1)+2\cdot2^m+1\big)-(m-1)H.
```

Indeed the $`4`$ counts cross edges between pivot pairs, and each array has $`2\cdot2^m+1`$ users with both contacts. Thus the graph meets the budget.

For either pair, delete just the other two pivots. The resulting graph is the [two-part construction](DOUBLE.md#1-the-construction) with the other array's marks and users treated as nonusers, **except** that some cross edges between these additional nonusers are absent. Thus no forbidden clique occurs with at most one pivot. Two adjacent pivots have no common neighbor. The saturation witnesses for a pair use only that pair's own marks, users and pivots, except that same-part pairs use actual unmarked nonusers in the other three parts. In particular a missing edge from a pivot to a mark or user of the other pair uses the nonuser witness of the corresponding label. All the required edges of these witnesses are present. This covers every missing edge, since the two pairs account for every deletion.

Actual unmarked nonusers distinguish different parts and separate all part vertices from the pivots. The prescribed ordinary users distinguish the pivots. Within a part the pivot contacts separate the two pairs' vertices from one another and from the actual nonusers. For one pair, the distinctions between marks and users and within each class are exactly those of [DOUBLE.md](DOUBLE.md#1-the-construction), witnessed by that pair's users and marks. Thus only repeated classes of unmarked nonusers have twins, as required.

## 2. The saving from users

Choose $`\xi`$ small enough for [RANKFOUR.md](RANKFOUR.md), requiring also $`3^\xi\alpha\lt1`$ if $`\alpha\lt1`$. In an extremal graph use the notation and representatives of [Section 2 of MULTI.md](MULTI.md#2-accounting-in-an-extremal-graph). By [RANKFOUR.md](RANKFOUR.md), the first recipients form two reciprocal pairs. Each pair has a $`4m`$-mark array, with the two families aligned as in that proof. Denote the intersection size of the two arrays by $`\omega=O(1)`$, so $`|M|=8m-\omega`$.

A user seeing pivots of both pairs misses at least $`2m-\omega`$ cross marks, since it needs one per row in each array. Its saving $`g_x`$ is negative for large $`m`$. Consequently the single users with positive saving are exactly those seeing both pivots of one pair and missing precisely $`m`$ cross marks, one numerical mark per row of their array. Each saves one edge. In particular $`\Pi\le b`$ by the component count in [MULTI.md](MULTI.md).

In each pair at most $`2\cdot2^m+1`$ representatives are possible. Indeed each active part of the pair allows at most $`2^m`$ numerical words. Each numerical part allows only the constant word on the other numerical label, and they cannot both occur. Otherwise the two numerical representatives, one representative in an active part of this pair, an ordinary single of its other active part and the latter's pivot form a five-clique. The active representative exists by [Section 2 of STAR.md](STAR.md#2-a-first-recipient-for-every-pivot). The representatives are mutually adjacent and the ordinary single sees all of them. Hence

```math
                        \Pi\le 4\cdot2^m+2.                       \tag{1}
```

## 3. Pivot edges and missing mark pairs

In each pair the pivots are nonadjacent. Otherwise take one representative of each active part seeing both pivots and omitting the same numerical mark in a prescribed row. These choices exist by [STAR.md](STAR.md), and the other numerical mark of that row gives a five-clique with both representatives and both pivots.

Within one array count the edges from its pivots to its marks, less the missing cross pairs of these marks. There are $`6m`$ required incidences and at least $`3m(m-1)`$ missing cross pairs by the two rules of [RANKFOUR.md](RANKFOUR.md). Only the edges from a pivot to a mark of its own label remain possible. In any row such an edge requires the two active marks to be nonadjacent by clique avoidance with that pivot and both numerical marks. This gives at most one net extra edge per row, as in [Section 4 of DOUBLE.md](DOUBLE.md#4-numerical-labels-and-the-forced-missing-pairs). The contribution per array is thus at most $`7m-3m(m-1)`$. Missing pairs counted twice across arrays number at most $`\binom{\omega}{2}`$.

Consider any remaining pivot-to-mark edge $`z_i y`$, where $`y`$ lies only in the other array. It forces at least one missing cross pair from $`y`$ to each $`E_{is}`$. For label $`i`$ this is immediate from clique avoidance. For another label $`j`$, if $`y`$ saw the two marks of $`E_{is}`$ outside label $`j`$, these three marks would form a clique containing no whole $`E_{it}`$. An ordinary single in $`i`$ would see it by rigidity, giving a five-clique with $`z_i`$. Discarding any misses to marks shared by the arrays leaves at least $`m-\omega`$ missing pairs across their exclusive portions. These were not counted within either array, and each can arise from at most four such pivot-to-mark edges. Since $`m-\omega\ge4`$, these missing pairs pay for all the remaining incidences.

Allowing the four possible cross edges between pivot pairs, this proves

```math
                 Z-W\le 4+14m-6m(m-1)+\binom{\omega}{2} .                 \tag{2}
```

## 4. Counting singles

Let $`h`$ be the number of users, of which $`h_{\mathrm s}`$ are single. Each nonsingle user costs at least $`m-4`$. Retain that cost in (4) of [MULTI.md](MULTI.md) and apply (1) and (2). Write $`\rho`$ for the remainder of the numerator defining $`H`$ upon division by $`m-1`$. We obtain

```math
 (m-1)h_{\mathrm s}+(m-4)(h-h_{\mathrm s})
        \le (m-1)H+\rho+\binom{\omega}{2} .
```

Since $`\omega=O(1)`$, $`\binom{\omega}{2}\le (m-1)\omega`$ for large $`m`$. Therefore $`h_{\mathrm s}\le H+\omega`$. This cancels any overlap in the mark count, giving at most $`4+8m+H`$ singles among the pivots, marks and users.

The construction and the trivial bound of four single nonusers give $`h_{\mathrm s}\ge H-O(1)`$, so $`h-h_{\mathrm s}=O(1)`$ and $`h=\alpha n-\Theta(n/L)`$. At $`\alpha=1`$, there are many unmarked nonusers in total, so at most three parts can contain a single such vertex.

For $`\alpha\lt1`$, each part contains $`n/4+o(n)`$ vertices but at most $`3^m\le 3^\xi\alpha n/4`$ ordinary core singles. As in [Section 5 of DOUBLE.md](DOUBLE.md#5-vertices-missing-both-pivots), only $`o(n)`$ core singles see a pivot of a foreign part. Indeed $`mh\ge\lfloor\alpha nL\rfloor-O(n)`$, so the edge budget leaves only $`O(n)`$ cross misses beyond $`m`$ per user in total, counting any missing pair at most twice. A class of $`s`$ core singles with a fixed pivot neighborhood including a foreign pivot has mean misses at least $`\log_3 s+(1-\log_3 2)m`$ by [Section 2 of WINDOW.md](WINDOW.md#2-cost-of-using-another-parts-pivot). Any positive limiting proportion would cost $`\Omega(nL)`$ extra along a subsequence, and there are only boundedly many classes. Since only $`o(n)`$ vertices lie outside the core, a positive fraction in each part are unmarked nonusers. None are single. This proves the theorem.

## Checks and scope

Run `python3 -I -B check_pairs.py` in this directory. The [checker](check_pairs.py) uses integer powers for the logarithmic floors. For $`(m,\alpha)=(3,7/8),(4,1),(4,7/8),(4,4/5)`$ it tested the four orders ending at $`\lfloor4\cdot3^m/\alpha\rfloor`$. In all 16 examples, up to order 405, [the graph checker](check_examples.py) verified clique avoidance, the exact single set and a common triangle at every missing pair, 228,876 pairs in total. No saturation additions were used. The script also checked the edge deficit and both rounding boundaries for the user count. These are construction checks only.

The [Lean verification](DOUBLE.md#verification-and-scope) applies to the selection of representatives. The counting theorem here is a written argument. The [explicit capacity test](FOURCAP.md) gives additional orders above powers, including the endpoint. General orders in rank four remain open.
