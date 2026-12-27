# Seventy-one rainbow five-sets through a prescribed point

**Partial result for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$, every point $`z`$ lies in at least **71 rainbow five-sets**, each having ten different edge colours. Also, for every prescribed root $`z`$, at least **16 distinct six-sets** of ordinary vertices have no tripled colour together with $`z`$ and admit a legal split of score at most 46.

The [earlier counts](structure-count.md) were 38 and nine. We use the [cubic links](structure.md#eight-rainbow-five-sets-through-a-prescribed-pair) of rooted closures and the [rooted alternating cycles](rooted-starts.md) in Cinna Davis's profile method. The new count tracks simultaneous rooted and ordinary repetitions, then relates the four-clique components of different links. The argument for starts uses the earlier [extension tests](extensions.md). These bounds alone do not guarantee a completion on the last nine vertices. The [order-15 case](README.md) of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remains open.

## Two kinds of doubles

The fifteen vertices other than the root are ordinary. Name each colour by its mate of $`z`$. On the fifteen ordinary points form a triple system $`\mathcal H`$ by recording $`abc`$ once whenever the colour of $`ab`$ is $`c`$. Call a triple supported if it occurs at least once. Write $`d,t`$ for the numbers of triples with multiplicity two and three. Every pair $`ab`$ belongs to exactly three occurrences, provided by its own edge and by the edges of colour $`a`$ at $`b`$ and colour $`b`$ at $`a`$.

A colour occurs at most twice on five points since its edges form a matching. Call it a double if it occurs twice. For each ordinary four-set $`Q`$ let $`h`$ count its triple occurrences and $`q`$ its distinct triples. Let $`v`$ count colours pairing all four points of $`Q`$ internally. Thus $`h`$ and $`v`$ count doubled colours on $`Q+z`$ meeting and avoiding $`z`$, respectively. The five-set is rainbow if and only if $`q=v=0`$. We have

```math
\sum_Q v=15\binom72=315,\qquad
\sum_Q hv=210-2d-6t.
```

For the second identity fix two colours. Their union consists of alternating even cycles. A rooted and an ordinary double on five points must form an alternating path of four edges with $`z`$ at an end. Indeed their supports overlap in three points, giving degree two there and degree one at each remaining point. Conversely either direction around the cycle of $`z`$ gives such a path unless that cycle has length four. In the exceptional case the colours close the same rooted triple. There are $`d+3t`$ exceptional pairs out of 105.

The same mixed count can be taken one ordinary triple at a time. Its three edges each have a unique way to complete a same-coloured matching on four points. If the triple has multiplicity $`w`$, exactly $`w`$ of those completions use the root. The others supply $`3-w`$ ordinary doubles counted with multiplicity, so its contribution is $`w(3-w)`$. Summing gives the same identity.

Let $`T`$ be the sum of the triangle counts in the fifteen **simple** links of $`\mathcal H`$, with multiplicities suppressed. The link at $`x`$ has the other fourteen vertices and an edge $`ab`$ for each supported triple $`xab`$. Write $`N,F`$ for the numbers of four-sets with $`q=2,4`$, respectively. Let $`H,B`$ count the four-sets with $`v=0`$ and $`q=3,4`$, respectively. Then

```math
\sum_Q q=12(105-d-2t),\quad
\sum_Q\binom q2=315-6d-9t,\quad
\sum_Q\binom q3=T.
```

For the second sum count pairs of distinct triples at their common pair. The usual contribution three drops to one or zero when the pair belongs to a doubled or tripled triple. The third sum counts a link triangle at the vertex common to the three triples. Thus the number of $`Q`$ with $`q=0`$ is $`420+6d+15t-T+F`$. Also $`\binom q2-3\binom q3+6[q=4]=[q=2]`$, so

```math
2F=T-105+2d+3t+N/3.
```

We have $`h\le4`$. If $`h=4`$ and $`v>0`$, the ten edges on the five points consist of five doubles. Each vertex meets four different colours and misses exactly one of the five, so the five double supports are distinct. In particular $`q=4`$ and $`v=1`$. Hence $`\sum hv\le3\sum_{q>0}v+F-B`$. The number $`R`$ of rainbow five-sets through $`z`$ satisfies

```math
\begin{aligned}
R &\ge 420+6d+15t-T+F-315+\sum_{q>0}v,
\\ 3R &\ge 525+16d+39t-3T+2F+B
\\    &= 420+18d+42t-2T+B+N/3 .
\end{aligned}
```

A second estimate gives weight to $`H`$. We have $`v\le1`$ if $`h\ge3`$, since five doubles would use all four root edges and hence give $`h=4`$. Among the $`T-4F`$ four-sets with $`q=3`$ at most $`T-4F-H`$ have $`v>0`$. At most $`3d+12t`$ further four-sets have $`h=3`$ and $`q<3`$. Indeed a doubled triple leaves just one further occurrence through each of its pairs, so at most three fourth points can give $`h=3`$. A tripled triple has twelve possible fourth points. Thus

```math
\sum hv\le2\sum_{q>0}v+(T-4F-H)+3d+12t+2(F-B).
```

Substituting in the same rainbow count gives

```math
2R\ge210+11d+18t-T+H+2B+2N/3.
```

Take the first bound once and the second three times. We obtain

```math
9R\ge1050+51d+96t-5T+7B+3H+7N/3.
```

## Four-cliques seen from different vertices

In a link every vertex has degree three with multiplicities. For every four-clique component of the simple link at $`x`$, call its four vertices together with $`x`$ a group $`S`$ with centre $`x`$. Equivalently all six triples in $`S`$ containing $`x`$ occur. They occur once, since for each other $`y\in S`$ all three occurrences at $`xy`$ are accounted for. Thus any pair in $`S`$ containing a centre determines the group by its three other points.

Write $`C`$ for the number of groups counted with their centres. Call a group large if it has at least two centres. If two points are centres, all triples of $`S`$ except possibly the triple on the remaining three points are supported. Thus a large group is either full, with all ten triples and five centres, or missing one triple, with exactly two centres. Write $`f,g`$ for the respective numbers of distinct groups of these two types.

**Two distinct large groups meet in at most one point.** Suppose $`S,S'`$ share $`p,q`$. If $`p`$ is a centre of $`S`$, every centre of $`S'`$ lies in $`S`$, being either $`p,q`$ or one of the three other points occurring with $`pq`$. For a centre $`r`$ of $`S'`$ use the shared pair $`pr`$, or $`pq`$ if $`r=p`$. This pair determines both groups. The argument also applies with the groups or points interchanged. Otherwise both sets of centres lie among at most three points occurring with $`pq`$. Since each has size at least two, they share a centre and again the groups coincide.

## Four-sets with two supported triples

We claim

```math
N\ge30f+21g-9d-18t.
```

Fix a large group $`S`$. For each pair $`ab`$ of the ten ordinary vertices outside $`S`$, write $`k_{ab}`$ for the number of $`x\in S`$ with $`xab`$ supported and $`\ell_{ab}`$ for the number counted with multiplicity. Put $`L_S=\sum_{ab}(\ell_{ab}-k_{ab})`$.

In a full group every internal pair uses its three occurrences internally. In a group with two centres, every supported internal triple contains a centre, so occurs only once. Each pair in the one missing triple occurs twice internally and once with an outside point. These are the only three occurrences using exactly two points of $`S`$.

For each $`x\in S`$, the ten outside vertices in its link have total degree 30 with multiplicity. At a centre all these incidences stay outside, so there are 15 edges between outside points. At a noncentre exactly two incidences go to other points of $`S`$, giving 14 outside edges. Hence $`\sum_{ab}\ell_{ab}`$ is 75 for a full group and $`2\cdot15+3\cdot14=72`$ for a two-centre group. In particular

```math
\sum_{ab}\binom{k_{ab}}2\ge\sum_{ab}(k_{ab}-1)=\sum_{ab}\ell_{ab}-45-L_S.
```

Each term chooses $`x,y\in S`$ with both $`xab,yab`$ supported. The resulting four-set contributes to $`N`$ unless $`xya`$ or $`xyb`$ occurs. There are no such exceptions for full groups. For a two-centre group each of the three occurrences with two points in $`S`$, say $`xya`$, allows at most two choices of the remaining $`b`$, since $`xa`$ already occurs with $`y`$ and must also occur with $`b`$. Thus at most six choices are lost. This leaves at least $`30-L_S`$ or $`21-L_S`$, respectively.

The two supported triples determine their common pair $`ab`$ and hence also $`xy`$. At most one large group contains $`xy`$, so the contributions to $`N`$ are disjoint. A point belongs to at most three large groups since their sets of four other points are disjoint among fourteen vertices. Thus each extra occurrence of a repeated triple contributes to $`L_S`$ at most nine times across the large groups, with three choices for its point in $`S`$ and at most three groups through each. Summing proves the claim.

## Four-sets with three or four supported triples

For each nonfull group choose one centre $`x`$ and let $`i`$ count the supported triples on the four other points, called leaves. For $`i=0,1,2`$ the centre is unique. The case $`i=3`$ gives two centres.

The four edges from $`x`$ to its leaves use their four names as colours. Indeed the edge of each such colour $`a`$ incident to $`x`$ provides one of the three occurrences through $`xa`$ and must stay in the group. The resulting permutation has neither a fixed point nor a two-cycle, since a two-cycle would repeat a triple through $`x`$. Label the leaves cyclically $`a,b,c,e`$ so that $`xb,xc,xe,xa`$ have colours $`a,b,c,e`$. The two diagonals $`ac,be`$ have colour $`x`$, since the triples $`xac,xbe`$ must occur.

Now $`abc`$ occurs exactly when $`ab`$ has colour $`c`$, because $`ac`$ has colour $`x`$ and $`bc`$ cannot have colour $`a`$ already used at $`b`$. The only possible ordinary double on $`xabc`$ pairs $`xa`$ with $`bc`$, since $`ac`$ has colour $`x`$ and $`ab`$ cannot have colour $`b`$. Thus $`v>0`$ there exactly when $`bc`$ has colour $`e`$, equivalent to $`bce`$ occurring.

Apply this around the cycle. Each present leaf triple followed by an absent one contributes a four-set to $`B`$. Each absent leaf triple followed by an absent one contributes to $`H`$. The four-sets are distinct even across groups. A shared four-set would contain both chosen centres, or the same centre and another common point, and that pair determines the whole group.

| $`i`$ | Centres | $`B`$ contributed | $`H`$ contributed | $`7B+3H`$ contributed |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 0 | 4 | 12 |
| 1 | 1 | 1 | 2 | 13 |
| 2, adjacent | 1 | 1 | 1 | 10 |
| 2, opposite | 1 | 2 | 0 | 14 |
| 3 | 2 | 1 | 0 | 7 |

Write $`r=d+2t`$ for the number of extra triple occurrences and $`m=5f+2g`$ for the number of centres in large groups. In particular $`6m\le N+9r`$ by the bound for large groups.

## Counting supported leaf triples

For each group $`S`$ with centre $`x`$ write $`i(S,x)`$ for the number of supported triples on its four leaves. Each gives a four-set with $`q=4`$ containing $`x`$. Different groups cannot claim the same such four-set, as proved for $`B,H`$ by the shared-centre argument. A full group has five such four-sets. A group with two centres has three, obtained by deleting one of the three points of its missing triple. Thus the new contributions in the two-centre and full cases are at least their respective centre counts.

For a group with just one centre, adding $`i(S,x)`$ to the table's charge $`7B+3H`$ gives respectively $`12,14,12,16`$ for zero, one, two adjacent or two opposite supported leaf triples. The $`F`$ term supplies at least one per centre in a large group, so

```math
7B+3H+F+11m\ge12C.
```

Next allow a group to contribute for **every** choice of centre. Write $`I=\sum_{S,x}i(S,x)`$. A group with one centre contributes just once per four-set. Each of the three four-sets in a two-centre group is counted twice. Each of the five in a full group is counted four times. Therefore $`I\le F+3m`$.

At each centred group consider the six pairs $`ab`$ of leaves. Of the three occurrences through $`ab`$, exactly one uses $`x`$. This gives twelve further occurrences per centre. After suppressing repetitions, those on the four leaves contribute $`3i(S,x)`$. Each remaining supported triple $`abs`$ with $`s\notin S`$ yields the four-set $`\{x,a,b,s\}`$ counted by $`N`$. Indeed $`xab,abs`$ occur, and $`xas,xbs`$ cannot occur since all occurrences through $`xa,xb`$ lie in $`S`$.

Each such four-set determines $`ab`$ as the common pair of its two supported triples. There are at most two choices for $`x`$, and $`xa`$ then determines the group. Repetitions, whether on the leaves or involving an outside point, cost at most $`3r`$ overall. Fix a repeated triple and one of its three pairs $`ab`$. At most one other point $`x`$ can occur with $`ab`$ because the repeated triple already uses at least two of its three occurrences. Again $`xa`$ determines the group. Consequently

```math
12C\le 2N+3r+3I\le 2N+3r+3F+9m.
```

## Bounding the link triangles

In any simple link, outside four-clique components, triangles occur singly or in pairs sharing an edge (diamonds), with these configurations vertex-disjoint. Indeed two triangles meeting at just one vertex would require degree four. Two sharing an edge saturate its endpoints, and the only possible further triangle meeting them would complete the four-clique. If there are $`c`$ four-cliques, $`u`$ single triangles and $`b`$ diamonds, the triangle count $`T_x`$ satisfies

```math
4c+3u+4b\le14,\qquad T_x-2c=2c+u+2b\le6.
```

The last expression is at most $`6.5`$ when $`u>0`$, and otherwise is even and at most seven. Summing gives $`T-2C\le90`$.

## Integer obstruction

Let $`s=N+9r-6m`$ and $`L=90+2C-T`$, both nonnegative integers. Use $`T=105+2F-2d-3t-N/3`$ in the weighted bound, writing $`-5T=-6T+T`$. Using $`7B+3H+F+11m\ge12C`$ gives

```math
\begin{aligned}
9R
&\ge1155+49d+93t-6T+7B+3H+2F+2N
\\ &\ge615+31d+57t+6L+F+m+2s.
\end{aligned}
```

Suppose $`R\le70`$. Then $`d=t=0`$ and $`F+m+2s+6L\le15`$. Now $`N=6m+s`$, $`T=105+2F-N/3`$ and the earlier bound for $`3R`$ gives

```math
210\ge3R\ge210-4F+N+B,\qquad 4F\ge6m+s.
```

The leaf-pair inequality $`12C\le2N+3r+3F+9m`$ and $`12C=6(T-90+L)`$ imply $`33m+4s\ge90+9F+6L`$. Using $`4F\ge6m+s`$ to eliminate $`F`$ yields

```math
10m+9s+24L\le60,\qquad
78m+7s\ge360+24L.
```

Multiply the first by 39 and subtract five times the second to get $`316s+1056L\le540`$. Hence $`L=0`$ and $`s\le1`$. The identity for $`T`$ forces $`3\mid N`$, so $`s=0`$. But $`T=90+2C`$ is even while $`T=105+2F-2m`$ is odd. This contradiction gives **at least 71 rainbow five-sets through each root**.

## Consequence for starts

Use [Krystian Boruszewski's endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md). A start is a six-set of ordinary vertices whose union with the root has no tripled colour and which admits a legal split into two triples. A split is legal when no doubled colour covers the root and one triple. Its score is $`36+h+3j`$, where $`h`$ now counts the doubles touching the root on these seven points and $`j`$ counts the other doubles meeting each side twice.

Call a six-set containing $`z`$ a core, productive if it has no tripled colour and at most two doubles. As in [Boruszewski's extension count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/five.md), a rainbow five-set through $`z`$ extends to eleven cores, none with a tripled colour. Each of its ten colours has three vertices to match outside, so the counts $`b`$ of doubles on these cores sum to 30. Give each core $`\max(3-b,0)`$ units. This assigns at least $`33-30=3`$ units to productive cores.

Use the [earlier transfer to seven-sets](structure-count.md#from-rainbow-five-sets-to-cores). A productive core gives two units to every extension yielding a start of score at most 46. It gives three units per such extension if it has two doubles, one touching the root and the other containing all three ordinary points of the first. The [local extension bounds](extensions.md#extending-a-five-set), including the [eleven two-double cases](extensions.md#two-old-doubles), ensure that each productive core gives at least as much as it received. Each qualifying seven-set [receives at most fourteen units](structure-count.md#how-many-cores-can-pay-three-units).

There are at least $`3\cdot71=213`$ units in all and $`15\cdot14=210`$. Thus at least sixteen distinct six-sets of ordinary points give starts of score at most 46, counting a six-set only once regardless of how many splits work.

## Checks and scope

[WildRootCount.lean](WildRootCount.lean) proves `WildFour.Factorization.Rooted.rainbow_through` for any factorization on sixteen vertices and any prescribed point, without a search or a counting hypothesis. [WildRootMoments.lean](WildRootMoments.lean) uses the ordinary-triple calculation of the mixed count. The final Lean arithmetic combines repetitions into $`r=d+2t`$ and keeps the difference between the pair count $`\sum_Q\binom{q}{2}`$ and its lower bound $`315-6r`$. The written calculation above keeps $`d,t`$ separate.

[WildRootSurplus.lean](WildRootSurplus.lean) proves the extension sum of 30 and the lower bound of three units per rainbow five-set in aggregate. [WildRootFees.lean](WildRootFees.lean) proves the fourteen-unit cap. In [WildRootStarts.lean](WildRootStarts.lean), `starts_of_transfer` reduces the count to the inequality between the units paid and received by each productive core.

[WildTransfer.lean](WildTransfer.lean) proves that inequality for every productive core. The proof uses the [existing mask checks](WildExtensions.lean) as follows.

1. [Label the core](WildTransferOld.lean), fixing the root. With no doubles there is one case, with one double there are two cases, and with two doubles the [orbit calculation](WildTransferOrbit.lean) gives eleven cases.
2. [Encode a valid extension](WildTransferAssign.lean) by recording at each old vertex a blank for an absent colour or the old edge whose colour is repeated. [Locate the assignment](WildTransferColumns.lean) in the finite table. The [local implication](WildTransferLocal.lean) and the [split correspondence](WildTransferSplit.lean) turn a successful table entry into a legal split of score at most 46.
3. [Sum the charges](WildTransferBounds.lean) using the [capacity of each slot](WildTransferCapacity.lean) and the [row bounds](WildTransferRows.lean). This supplies the required payment even when some extensions fail.

The resulting theorem `sixteen_splits` assumes only the one-factorization and the order of the graph. It displays the two triples, the restrictions on their colours and the score bound. No Python output is used by Lean. The proof concerns starts, leaving open whether any of them can be completed on the remaining nine vertices.

Run the Lean replay from the repository root in the pinned environment.

```sh
(cd lean && lake env bash ../research/wild-number-complete-graphs/verify_rooted.sh)
```

The verifier builds and kernel-replays 47 modules under Lean 4.35.0. It checks eight statements and audits 97 public theorems, which use only `propext`, `Classical.choice` and `Quot.sound`.

For an arithmetic check on examples and a replay of the earlier [local extension tests](extensions.md), run the following from the repository root with Python 3.10 or newer.

```sh
python3 -B research/wild-number-complete-graphs/rooted_five.py
python3 -B research/wild-number-complete-graphs/extensions.py
```

The first script checks all 15 nonfull leaf patterns and all 26 link counts satisfying the packing inequality. It also tests the aggregate inequalities and the distinctness of the counted four-sets at every root of the five examples below. It computes the rainbow counts directly from the ten edge colours. The last two columns list the distinct numbers of full and two-centre groups as the root varies.

| Factorization | Minimum | Maximum | Values of $`f`$ | Values of $`g`$ |
| --- | ---: | ---: | --- | --- |
| Binary | 840 | 840 | 0 | 0 |
| Cyclic | 210 | 246 | 1, 3 | 0 |
| Score-40 example | 286 | 320 | 0 | 0 |
| Six-point subsystem | 258 | 340 | 0, 1 | 0 |
| Switched subsystem | 272 | 343 | 0 | 0, 1 |

The first three examples come from [anchor.py](anchor.py), including [Boruszewski's score-40 example](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/score40-trap.json). The fourth has an internal one-factorization on vertices 0 through 5. In the fifth we switch colours 3 and 6 around the alternating cycle $`2,4,14,12,2`$ to exercise the two-centre case. The checker verifies the matching property for every example, counts leaf pairs directly and checks the multiplicity correction. These examples do not establish sharpness.

Clear1nsight used OpenAI Codex to develop the proof, formalize it in Lean and implement the example checks. The earlier extension and endgame results are used as cited.
