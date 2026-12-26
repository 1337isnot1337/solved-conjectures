# Six starts of score at most 46 at every prescribed root

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Fix any one-factorization of $`K_{16}`$ and any root $`z`$. At least **six distinct six-sets** $`S`$ among the other fifteen vertices satisfy both conditions.

1. No colour has three edges in $`\{z\}\cup S`$.
2. Some legal split of $`S`$ into two triples has score at most **46**.

At order 15 the conjecture asks whether every minimum proper edge colouring of $`K_{15}`$ admits ten edges whose union with each colour class is connected. The theorem applies to the prescribed root adjoined in the [order-15 reduction](README.md). The [previous bounds](start-cuts.md) in [#2809](https://github.com/1337isnot1337/solved-conjectures/pull/2809) give larger counts at higher thresholds, 108 at 48 and 904 at 49. [PR #2864](https://github.com/1337isnot1337/solved-conjectures/pull/2864) proved five at 46. This refinement changes the integer prices in the growth argument and counts the contributions of the two ordinary-double rows more carefully. The exchange arguments now give [two sets at 45](exchanges.md) and [one at 44](exchanges44.md).

We use [Krystian Boruszewski's endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md). A score of at most 39 suffices for completion. There are [additional tests for higher scores](https://github.com/NOELOO6/wild-number/tree/main/cases/k15/endgame). The present bound leaves open how to complete a split on the last nine vertices. Order 15 of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remains open here.

**Prior work checked on 24 December 2026.** I compared the statement with the original paper, the [published cases](../../results/wild-number-complete-graphs/), the linked issue and pull requests, the research notes and [Boruszewski's order-15 results](https://github.com/NOELOO6/wild-number/tree/main/cases/k15). The previous guarantee at 46 was five qualifying six-sets in #2864. The extension argument bounds how many extensions of the same five-set can all have high scores.

## Extending a five-set

A **double** is a colour with exactly two edges inside the set under consideration, including the root. For a seven-set satisfying condition 1, a split is legal when neither triple together with the root consists of two edges of a colour. A double meeting the root rules out just one of the ten splits. There are at most six such doubles, so a legal split always exists. Write $`h`$ for their number and $`j`$ for the number of other doubles with two endpoints in each triple. The score of a legal split is $`36+h+3j`$.

Fix a five-set $`C`$ of ordinary vertices. Call $`\{z\}\cup C`$ the old set. An extension adds one of the ten other vertices. It is **valid** if condition 1 holds and **good** if both conditions hold. Call a valid extension **high** if every legal split has score at least 47.

Give $`C`$ weight zero if any colour has three old edges. Otherwise let $`d`$ count old doubles and define

```math
w(C)=
\begin{cases}
10 & d=0,
\\ 4 & d=1,
\\ 1 & d=2,
\\ 0 & d\ge 3.
\end{cases}
```

We claim that $`C`$ has at least $`w(C)`$ good extensions. Assume the weight is positive. Since there are fifteen old edges and fifteen colours, exactly $`d`$ colours are absent. Each old double has only two old vertices still to match, so at most $`2d`$ extensions are invalid. Each absent colour joins all six old vertices to distinct outside vertices. Thus it occurs in exactly six extensions.

If a valid extension uses every absent colour, the 21 edges use all fifteen colours and give exactly six doubles. The [split table](start-cuts.md) gives a legal score at most 46 in this case. For the cases needed here the local check below also verifies this directly. When $`d=0`$ all ten extensions qualify. When $`d=1`$ at least four of the six using the absent colour qualify.

### Two old doubles

At least six extensions are valid. We show that at most five are high. Label the root 0 and the other old vertices 1 through 5. Encode an edge by the sum of its two endpoint bits, with bit $`i`$ of value $`2^i`$. The two doubles form an unordered pair of matchings of size two with no common edge. They may share vertices. There are 45 choices of one matching and

```math
\binom{45}{2}-15\binom{6}{2}=765
```

pairs, since any fixed edge occurs in six matchings. Permuting the five ordinary labels gives the eleven representatives in [WildExtensions.lean](WildExtensions.lean).

In a valid extension each edge from the new vertex to an old vertex $`i`$ either uses an absent colour or repeats the colour of a single old edge $`e`$ missing $`i`$. In the first case record a blank. In the second record the slot $`(i,e)`$. No single edge may be used twice in the extension, and at most two blanks are possible. The identities of the blank colours have no effect on the doubles or score.

Each row assigns a nonnegative fee to certain slots and a charge $`q`$ for each absent colour left unused by an extension. Across all ten extensions a slot occurs at most once because the mate of $`i`$ in the colour of $`e`$ is unique. Each absent colour goes unused four times. Hence the sum of slot fees and unused-colour charges over the high extensions is at most $`B=8q+\sum_{i,e}\mathrm{fee}(i,e)`$.

| Row | Old doubles, in edge masks | Minimum required charge $`t`$ | $`q`$ | $`B`$ |
| ---: | --- | ---: | ---: | ---: |
| 1 | (3,12) (5,10) | 2 | 1 | 8 |
| 2 | (3,12) (5,18) | 2 | 1 | 9 |
| 3 | (3,12) (5,24) | 2 | 1 | 11 |
| 4 | (3,12) (5,48) | 2 | 1 | 11 |
| 5 | (3,12) (6,24) | 5 | 2 | 29 |
| 6 | (3,12) (6,48) | 4 | 1 | 22 |
| 7 | (3,12) (17,36) | 4 | 2 | 23 |
| 8 | (3,12) (18,36) | 4 | 1 | 23 |
| 9 | (3,12) (20,40) | 3 | 1 | 14 |
| 10 | (6,24) (10,20) | 1 | 0 | 4 |
| 11 | (6,24) (10,36) | 2 | 1 | 9 |

The finite check takes every allowed assignment, forms the doubles and tests all ten splits. A new double has endpoints given by its old edge, the old vertex of the slot and the new vertex. An assignment with $`b`$ blanks pays $`(2-b)q`$ plus its slot fees. Every high assignment costs at least $`t`$. In every row $`B<6t`$, proving the claim. This argument uses the ten extensions together even though the finite test examines them one at a time.

**Extra room in rows 10 and 11.** When neither old double meets the root, the respective budgets 4 and 9 are strictly below $`5t`$ in both rows. At most four valid extensions can be high. Thus any such five-set has at least **two** good extensions.

## Getting enough five-sets

We prove $`\sum_C w(C)\ge26`$. Use [Cinna Davis's rooted profile argument](rooted-starts.md), recording the reward after **five** ordinary vertices and keeping the sixth step for its constraints.

Order six distinct ordinary vertices uniformly. At size $`k`$ write $`A_i`$ for the number of colours having $`i`$ edges among the ordinary vertices chosen so far and no edge from the root to them. Use $`B_i`$ when the root edge is present. The profile is

```math
x=(A_0,A_1,A_2,A_3,B_0,B_1,B_2),\qquad k=B_0+B_1+B_2.
```

Write $`x,y`$ for successive profiles. The move vector $`m`$ first counts the three types $`A_i\to B_i`$ for $`i=0,1,2`$, then $`A_i\to A_{i+1}`$ for the same indices, then $`B_i\to B_{i+1}`$ for $`i=0,1`$. Exactly one root move and $`k`$ ordinary moves occur. They use distinct colours. An ordinary move needs a free old vertex in its colour, so $`k>2i`$ in class $`A_i`$ and $`k>2i+1`$ in class $`B_i`$. Trying every choice with these restrictions covers all actual paths.

Use the following vectors, with counts evaluated at the indicated profile.

```math
\begin{aligned}
 U(x)&=(A_0,A_1,A_2,kA_0,(k-2)A_1,(k-4)A_2,(k-1)B_0,(k-3)B_1),
 \\ D(y)&=(B_0,B_1,B_2,2A_1,4A_2,6A_3,2B_1,4B_2).
\end{aligned}
```

For a fixed old set, sum $`m`$ over all $`15-k`$ choices of the new vertex. The result is $`U(x)`$ since each free old vertex in a colour has a unique outside mate. For a fixed new set, sum over all $`k+1`$ possible last vertices. This gives $`D(y)`$ by counting the root's mate and both endpoints of each internal ordinary edge. Both choices are conditionally uniform. Consequently, for arbitrary integer price vectors $`p(x),q(y)`$, the step cost

```math
G=p(x)\cdot[U(x)-(15-k)m]+q(y)\cdot[D(y)-(k+1)m]
```

has mean zero. This uses separate conditioning for the two terms.

[WildGrowth.lean](WildGrowth.lean) lists a lower potential $`L`$ and the two price vectors at each profile needed. At size six, missing rows have zero prices and $`L=83978`$. Set $`R(y)=0`$ except at size five, where it equals $`w(C)`$. At that step $`A_3+B_2>0`$ means a colour has three edges, and otherwise $`d=A_2+B_1`$. The prices were found by linear programming. Only the following exact integer inequalities enter the proof.

- The initial profile $`(15,0,0,0,0,0,0)`$ has $`L=0`$. Every terminal profile has $`L\ge83978`$.
- On every enumerated transition, $`L(y)\le L(x)+G+10^7R(y)`$.

Sum over the six steps and take expectations. The first five vertices form a uniform five-set. Equivalently, each such set occurs in $`5!\cdot10=1200`$ of the $`3603600`$ paths. Hence

```math
10^7\sum_C w(C)\ \ge\ \binom{15}{5}\,83978
=252185934 > 25\cdot10^7.
```

The integer sum is at least 26.

## How many times can a start be counted?

Count good extensions of positive-weight five-sets. Give each incidence two units, except that a five-set in row 10 or 11 contributes one unit per good extension. Every five-set contributes at least $`2w(C)`$ units, by the extra room in those two rows. The total is at least 52.

Fix a good six-set $`S`$. At most six five-sets contribute to it. If at most five do, they contribute at most ten units. Suppose all six do. Let $`b`$ be the number of doubles on the rooted seven-set, $`h`$ of them meeting the root. We have $`b\ge6`$ since 21 edges use at most 15 colours. Sum the numbers of remaining doubles after deleting each ordinary vertex. A root double survives three deletions and an ordinary double survives two. All six resulting five-sets have positive weight, so

```math
12\ \ge\ 3h+2(b-h)=2b+h\ \ge\ 12.
```

Thus $`h=0`$ and all six five-sets have exactly two ordinary doubles. They contribute only six units in total. In every case a good six-set receives at most ten units. Since $`52>5\cdot10`$, at least six distinct good sets exist. In the equality case of the displayed inequality, each ordinary vertex is missed by two ordinary doubles. Each vertex is then incident to four ordinary double edges, so the three ordinary edges outside them form a perfect matching. This also meets the [score-42 test](exchanges.md#completion-tests-on-the-ordinary-edges).

## Verification and scope

Run the [standard-library Python replay](extensions.py) from the repository root with Python 3.10 or later. For the Lean replay use the pinned toolchain and the project's built Mathlib dependencies.

```sh
python3 research/wild-number-complete-graphs/extensions.py
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_extensions.sh
```

The Python replay reads the two tables from the Lean files. It uses the existing [move generator](start.py) to minimize the total cost with reward over 6,201 transitions and 304 terminal profiles. It obtains 83,978. Separately it enumerates all 1,147,458 allowed assignments across the eleven representatives, including 4,364 high ones. It also checks the cases with zero and one old double that use all absent colours.

As a check on interpretation, the replay uses [the three examples](anchor.py), including [Boruszewski's score-40 example](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/score40-trap.json). For each surviving split it counts blocked triples on the nine remaining vertices directly from the matchings, with multiplicity by colour. It compares this count with the score formula and checks the claimed extension bound for each five-set. The numbers of six-sets at score at most 46 at root 0 are 1,960 for binary, 2,010 for cyclic and 2,106 for the score-40 example. These examples play no role in the universal bound.

The [Lean replay](verify_extensions.sh) builds eight research modules, audits the theorem axioms and runs `leanchecker`.

- [WildExtensions](WildExtensions.lean) checks the relabellings, budgets and local tests by kernel reduction. It packs assignments into bits. In a column of radix $`r`$ and stride $`s`$ (product of earlier radices), digit $`i`$ has a run of $`s`$ ones starting at $`is`$ in every block of length $`rs`$. For $`N`$ assignments this mask is $`2^{is}(2^s-1)(2^N-1)/(2^{rs}-1)`$. The test removes repetitions and excludes any underpriced assignment for which all ten splits are illegal or score at least 47.
- [WildGrowth](WildGrowth.lean) checks the initial row, transition inequalities, presence of successor rows before size six and terminal bound by kernel reduction. Its theorem `sixSteps` chains six successful transition checks.
- [WildCount](WildCount.lean) proves the charge bound, path summation and final double count for finite sets under explicit hypotheses.
- [WildCuts](WildCuts.lean) checks the splitting criteria in [the companion note](exchanges.md).
- [WildAvoid](WildAvoid.lean) checks [additional degree and four-set tests](avoid.md). [WildPair](WildPair.lean) proves the [six-star search implication](exchanges.md#what-lean-verifies-about-the-six-star-search).
- [WildCompletion](WildCompletion.lean) and [WildTraps](WildTraps.lean) check parts of the [fixed-split tests and counterexamples](completion.md).

The interpretation of the encodings in a factorization, the slot capacities, the conditional counting identities and the identification of each actual step with an enumerated transition are written arguments. The full graph theorem has no end-to-end Lean proof here. No independent mathematical review is claimed.
