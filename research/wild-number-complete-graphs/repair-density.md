# Counting starts that need two exchanges

Fix any one-factorization on 34 points and a root. Partition the other 33 points into eleven triples. Keep the root as a singleton. A colour succeeds when its matching connects the twelve blocks after contraction. A win means that every colour succeeds. Count partitions without naming the triples or ordering their points.

Let $`W`$ count wins. Let $`D`$ count partitions with all of the following properties.

* Two different triples, in two different colours, are each closed together with the root. Such a triple will be called **isolated**. A closed set is one paired internally by the specified matching.
* No exchange of two ordinary points wins.
* Two exchanges on four different triples win in either order.

**Theorem.** For every such factorization and every prescribed root,

```math
W\le440D.
```

More precisely, suppose every four-set containing the root is closed in at most $`h`$ colours, for $`h=1,2,3`$. Then

```math
9W\le h^2(56+128h)D.
```

The coefficients on the right are $`184,1248,3960`$. Three always works because a matching closing the set pairs the root to one of the three other points. One works if no pair of colours has an alternating four-cycle through the root. Indeed two different matchings on the four points must form such a cycle.

This strengthens the counting conclusion of the [two-isolated-triple theorem](two-isolated-triples.md) when there are many wins. That theorem still gives **100 distinct starts** as soon as one win exists. The present proof controls how often different wins can produce the same start. It allows the two exchanges to end at a different win from the one used to find the start. Neither theorem establishes the existence of a win for an arbitrary factorization.

## Consequences at orders 33 and 34

The [root completion](order-39/README.md#reduction-to-triples) applies at order 33. The same partitions and ordinary exchanges work after deleting the root. At order 34 we keep the specified singleton throughout. Applying the universal inequality to the counts on three teams of eleven gives the following bounds.

| Hypothesis | Wins guaranteed | Distinct starts needing two exchanges |
| --- | ---: | ---: |
| [At least 31 regular colours](three-teams-33.md) | 120,982,740,480,000 | 274,960,773,819 |
| [At least 30 regular colours](three-exceptions-33.md) | 16,000,000,000,000 | 36,363,636,364 |
| [At least 29 regular colours](four-exceptions-33.md) | 51,849,745,920 | 117,840,332 |
| [Two exceptions at each of two homes](four-exceptions-33.md) and none at the third | 10,338,026,591,681 | 23,495,514,982 |
| [At least 21 regular colours at two homes](two-homes-33.md) | 58,000,000,000,000 | 131,818,181,819 |

The first numerical column uses the written arguments and computations in the linked proofs. The theorem relating the two columns has a separate Lean proof.

## When each rooted triple has at most one witness

Here is a family where the bound with $`h=1`$ gives **5,917,634,045,218** starts. We use the first row of the table and show that no two colours close the same four-set through the root.

Take the ordinary points $`(i,u)`$ with coordinates modulo three and eleven. Choose a permutation $`\pi_i`$ of the second coordinates for each team. The colour with root mate $`(i,u)`$ reflects the rest of team $`i`$ about $`u`$ and pairs $`(i+1,v)`$ to $`(i+2,v+\pi_i(u))`$ for all $`v`$. This is a one-factorization. On each team, every edge has one midpoint, and across two teams each difference occurs at exactly one home coordinate. All 33 colours are regular.

Use the following sets of residues and restrictions for every $`i,u`$.

```math
\begin{aligned}
A_0&=\{0,2,4,7,9\},&
A_1&=\{0,1,2,6,7\},&
A_2&=\{1,4,7,9,10\},
\\ \pi_i(u)-u&\in A_i,&
-\pi_i(u)-u&\notin A_{i-1}.
\end{aligned}
```

Suppose two colours with different root mates $`a,b`$ close a four-set containing the root. They must send $`b,a`$ respectively to the same fourth point. For two root mates in the same team this would give $`2u-v=2v-u`$ for different residues $`u,v`$ modulo eleven. For root mates $`(i,u),(i+1,v)`$ it gives $`v+\pi_i(u)=u-\pi_{i+1}(v)`$, contradicting the two restrictions at $`i`$ and $`i+1`$.

The [example check](density_examples.py) constructs the permutations one image at a time and tests the matching pairs directly. There are 34, 34 and 36 choices respectively. The $`41{,}616`$ combinations yield different factorizations on the given point set even up to colour names. The matching containing a specified root edge determines its shift. Isomorphisms of point sets are allowed in this count.

## Ordered pairs of forcing exchanges

Work first with labelled layouts. Assign the points to eleven named rows of three named positions, keeping the root separate. A witness to isolation is the position paired to the root in the colour in question. There are at most $`h`$ witnesses in any row.

At a win draw an arrow from each ordinary position $`p`$ to the position $`f(p)`$ holding the mate of the root in the colour of the edge between the other two points of its row. The arrow must go to another row. Exchanging its ends isolates the source row, witnessed by $`p`$. Count arrows by their sources, retaining both directions when they occur.

**Claim.** At least 324 ordered pairs of arrows use four different rows.

For row $`i`$, let $`d_i`$ be the number of arrivals. Each position receives at most six arrows. Indeed a successful colour uses at least eleven of its seventeen edges between blocks. Each arrival at its root mate uses a different internal edge. Thus $`\sum_i d_i=33`$ and $`d_i\le18`$.

There are $`3+d_i`$ arrows incident with row $`i`$. For each arrow $`p`$, let $`r_p`$ count other arrows joining its two rows in either direction. The number of partners disjoint from both rows $`i,j`$ is

```math
33-(3+d_i)-(3+d_j)+1+r_p.
```

Consequently the number $`N`$ of ordered pairs satisfies

```math
N=33\cdot34-\sum_i(3+d_i)^2+\sum_p r_p
 =825-\sum_i d_i^2+\sum_p r_p.
```

Take the two largest arrival counts $`x\ge y`$ on rows $`a,b`$. We have $`\sum_i d_i^2\le x^2+y(33-x)`$. Let $`m`$ arrows join these rows. Only six positions can send them, so $`m\le6`$. The two rows together meet $`x+y+6-m\le33`$ arrows.

The $`m`$ common arrows contribute $`m(m-1)`$ repetitions. Group the remaining arrows meeting $`a`$ according to the other row, and do the same for $`b`$. There are eighteen groups, allowing empty ones. A group of size $`s`$ contributes $`s(s-1)\ge2s-2`$. Therefore

```math
N\ge825-x^2-y(33-x)+m(m-1)+2(x+y+6-2m)-36\ge324.
```

For the last step check the integers $`0\le y\le x\le18`$, $`0\le m\le6`$, $`x+y\le\min(33,27+m)`$. The minimum of the displayed expression is at $`(18,15,6)`$.

## Marking two isolated rows

Write $`W_*`$ for the number of winning labelled layouts. Let $`\mathcal D`$ be the set of labelled layouts satisfying the three conditions in the theorem. If a layout has $`k`$ isolated rows, it has $`k(k-1)`$ possible marks, each an ordered pair of different isolated rows. Their colours are necessarily different as the root has only one mate in each colour.

Every exchange to a win has to touch every isolated row. Two exchanges to a win have to touch all of them between the two moves. Thus in $`\mathcal D`$ we have $`2\le k\le4`$. Let $`A`$ count **marked** layouts from which one exchange wins. Here the only isolated rows are the two marked ones, and any winning exchange must be between them.

Apply both arrows of each ordered pair counted above and mark their source rows in order. The two isolations persist together since the four rows are distinct. The marked result either contributes to $`A`$ or lies over $`\mathcal D`$. Indeed undoing the two moves wins in either order. To recover the original win together with the two directed arrows, record their two witness positions in the marked rows and the two destination positions in order.

The two destinations are in different unmarked rows. They must cover all $`k-2`$ additional isolated rows. The number of possible ordered position pairs is at most

```math
b_2=27\cdot24=648,\qquad b_3=2\cdot3\cdot24=144,\qquad b_4=2\cdot3^2=18.
```

As each witness has at most $`h`$ choices, we obtain

```math
324W_*\le648h^2 A+\sum_{R\in\mathcal D} k(k-1)h^2 b_k,
\qquad k=k(R).
```

## Leaving the layouts with a winning single exchange

Fix one of the $`A`$ marked layouts. Hold the marked rows fixed. In any of the 27 other positions $`y`$ take the colour matching its point to the root. Denote the other two positions of its row by $`l,r`$ in cyclic order. We will place a matching edge of this colour into $`l,r`$.

For the first endpoint $`u`$ allow $`l`$ and the 24 positions outside all three rows. For its partner $`v`$ allow $`r`$ and the same 24 positions. The matching permutes the 32 positions other than the root and $`y`$. By intersection there are at least $`25+25-32=18`$ choices of $`u`$ with an allowed partner $`v`$. This gives at least **486** plans per marked layout.

First exchange $`l,u`$, then $`r,v`$, skipping a step if its points coincide. These moves keep $`y`$ fixed. The final row is isolated with witness $`y`$, so no single exchange can win from the end of the plan. Stop as soon as a single exchange can no longer win. This last step is a genuine exchange between unmarked rows. Reversing it and using the winning single exchange of the preceding layout gives a win. These two exchanges use four different rows and commute. The stopped layout belongs to $`\mathcal D`$.

Keep the mark. Every extra isolated row at the stop must have been touched by the last exchange. There are two kinds of records.

* At the first step record $`y,u`$. These determine the original layout by undoing the exchange. The partner $`v`$ is then determined. There are at most $`b_k`$ records.
* At the second step record $`y,v`$ and also $`u`$. The pair $`y,v`$ covers the extra rows, and $`y`$ witnesses isolation in one of them. The pair therefore has at most $`t_2=0`$, $`t_3=24h`$ or $`t_4=6h`$ choices. In the last case there are two choices for the row of $`y`$ and three positions in the other extra row for $`v`$. For each pair, at most 24 choices of $`u`$ remain since the original 25 possibilities include $`v`$ and the mates are distinct. The two reverse exchanges recover the original layout, including the case in which the first step did nothing.

Counting these records gives

```math
486 A\le\sum_{R\in\mathcal D} k(k-1)(b_k+24t_k).
```

Multiply the first inequality by three and the second by $`4h^2`$, then eliminate $`A`$. Each labelled stop contributes at most

```math
k(k-1)h^2(7b_k+96t_k)\le108h^2(56+128h)
```

by the three rows of bounds, with the largest value at $`k=3`$. This proves $`9W_*\le h^2(56+128h)\lvert\mathcal D\rvert`$. Every unlabelled win has exactly $`11!\,(3!)^{11}`$ labellings. Each partition counted by $`D`$ contributes at most that many layouts to $`\mathcal D`$. Cancelling this factor gives the claim.

## Lean verification

From [lean/](../../lean/) run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_density.sh
```

The [script](verify_density.sh) restates the theorems, checks the public theorem dependencies, verifies the rounding of all six lower bounds and replays the modules with `leanchecker`. Neither the comparison of counts nor its specialization to $`h=3`$ needs an input from an external enumeration.

The [matching test](WildDensityShifts.lean) is checked for every permitted shift in every colour, including pairs which need not occur together in any of the examples. Lean checks the [three lists of choices](WildDensitySelect.lean) and [constructs the factorizations](WildDensityFamily.lean), proves their count up to colour names and checks the multiplicity-one condition. The construction reuses the [ordinary partner maps](WildColumnLayout.lean) and the [involution lemma](WildSectorInvolution.lean) from the earlier work on switches. Exhaustion of the permitted shifts uses the separate program. The bound for the number of wins in these examples uses the earlier three-team proof.

Run `python3 -IB density_examples.py` from this directory.

* [Incidence identity](WildDensityArrows.lean) and [repeated pairs](WildDensityPressure.lean) give the 324 ordered pairs. The bound of six uses the earlier [connected-colour count](WildRepairLabels.lean).
* [Counting reversible records](WildDensityCount.lean) gives a common finite-set lemma for the two counts. [Isolated rows](WildDensityStates.lean), [positions](WildDensityShape.lean) and [witness counts](WildDensitySlots.lean) bound the number of possible records over each marked layout. The [four-set lemma](WildDensityRoot.lean) uses `Factorization.doubles` from the [shared definitions](WildFourDefs.lean). The [pairwise test](WildDensityPairs.lean) gives the case of multiplicity one.
* [Forcing](WildDensityStart.lean), [adding a third isolation](WildDensityPlant.lean) and [stopping](WildDensityExit.lean) give the two inequalities. They use the earlier [transition lemma](WildRepairWitness.lean).
* [Reindexing](WildDensityNames.lean) proves the cancellation using the permutations preserving the root and row equivalence. [The conclusion](WildDensityFinish.lean) uses `partitionCount`, the number of different relations `together` on vertices. See `WildExchange.Double.Density.bounded` for bounded multiplicity and `many_starts` for a version starting with any finite set of wins at the given root.

## Credit

This is a partial result toward [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), listed under #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). It uses the rooted triples from [Krystian Boruszewski's one-failure argument](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure), the [two-exchange framework](two-exchange.md) and the [two isolated rows and stopping argument](two-isolated-triples.md). The count here keeps the directions of forcing exchanges, counts the possible stops over all wins and records how the multiplicity of a rooted triple enters the bound. Clear1nsight used OpenAI Codex for this argument and its formalization.
