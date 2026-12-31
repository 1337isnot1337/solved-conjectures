# When two teams supply 21 regular colours

Use the [three-team setup](three-teams-33.md) with a prescribed root $`x`$. Each team has eleven points and is home to the eleven colours pairing those points with the root. A colour is regular if its remaining home points are paired internally and the other two teams are paired across.

**Theorem.** Suppose at least **21 of the 22** colours at home in two specified teams are regular. There is no condition on the third team. The wild number is **22** at both orders 33 and 34 and there are at least **58,000,000,000,000** winning partitions. For each win, at least [100 distinct starts](two-isolated-triples.md) reach it via two exchanges on four distinct triples, in either order. A separate set of at least 100 starts requires two exchanges.

The [example with alternating six-cycles](six-cycles.md) can have just 27 regular colours, even when allowed to change the root and the division into teams. The argument uses [Krystian Boruszewski's three-team method](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams), the [31-colour prices](three-teams-33.md#the-regular-colours) and the [three-exception count](three-exceptions-33.md). It gives a restricted case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), listed under #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056).

## Five colours against one

Name the teams so that all eleven colours at home in $`C`$ are regular and at least ten in $`B`$ are regular. Set aside one colour in $`B`$ leaving ten regular. We call the colour set aside special, even if it too is regular. Let $`c`$ be its root mate.

The eleven colours in $`C`$ take all $`CC`$ and $`AB`$ edges. A matching at home in $`A`$ therefore has internal counts $`(5-j,j,0)`$ in order $`A,B,C`$. Indeed it has eleven edges meeting $`C`$ and five other ordinary edges. Its $`AC,BC`$ counts are $`2j,11-2j`$ respectively. Similarly the special colour at home in $`B`$ has internal counts $`(5-l,0,l)`$ in order $`B,C,A`$. Here $`0\le j,l\le5`$.

Counting all 55 edges of $`AA`$ gives $`\sum j=l`$ over the eleven colours of $`A`$. Only colours with $`j>0`$ are irregular there. Set aside **five** colours in $`A`$, including those. Thus we have 27 regular colours and six special colours, with the same equation on the five special indices.

## Twenty first seeds

Use the [common count](three-exceptions-33.md#the-common-count) and the orientation $`AAB,BBC,CCA`$. Choose any of the five special root mates $`a`$ in $`A`$. Choose $`e`$ in $`C`$, excluding the following points.

* Special partners of $`a`$. Ten regular colours in $`B`$ already use ten of its eleven edges to $`C`$, leaving at most one exclusion.
* Special partners of $`c`$. Six regular colours in $`A`$ use six of its edges to $`C`$, leaving at most five exclusions.
* The root mate in the colour of $`ac`$.

At least four choices remain for every $`a`$. The seed $`ace`$ has only regular edges and cannot close with the root. In particular none of the six special colours has an ordinary edge inside this seed.

Fix this first seed and vary $`b,d,f`$ over the 1,000 remaining choices, one from each team. At most 26 regular colours among the 27 can close the second seed with the root. As [before](three-exceptions-33.md#two-root-mates-in-the-first-seed), each has at most nine choices for the other two points, with a bonus of one if the two excluded points are partners. At most three bonuses occur.

The four remaining special colours in $`A`$ admit at most nine choices each. If $`j\ge1`$ there are at most nine $`BC`$ edges in total. If $`j=0`$, deleting $`c,e`$ leaves exactly nine cross edges since they are not partners in a special colour. Thus at most $`26\cdot9+3+4\cdot9=273`$ assignments close the second seed. At most 57 close the union by the same argument as before. We can use any 669 of at least 670 good assignments, retaining the previously checked upper means.

## Pricing the six colours together

The base in parts per million becomes $`717405-3\cdot23408=647181`$. The same upper bound 31,791,600 applies to the total surcharges since the special colours use at least two of the six marked root edges. All three first-seed edges are regular. Thus the [correction](three-exceptions-33.md#a-correction-when-a-regular-colour-has-three-components) is at least $`483(27-4-3-6)+844\cdot3=9294`$.

Take the maximum of the [upper means](three-exceptions-33.md#exceptional-costs) over the possible markings in each case. The anchor is the root mate of the colour. The column index is $`j`$ for colours of $`A`$ and $`l`$ for the colour of $`B`$.

| Colour | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Anchored at $`a`$ | 25,348 | 64,319 | 76,776 | 67,312 | 54,379 | 42,454 |
| Anchored at $`c`$ | 25,348 | 43,165 | 63,217 | 76,776 | 65,889 | 43,749 |
| Other special in $`A`$ | 24,366 | 49,105 | 59,213 | 55,989 | 43,729 | 28,011 |

The rows are bounded above by $`41319+23000j`$, $`158749-23000l`$ and $`26105+23000j`$ respectively. Use the last row four times. Since $`\sum j=l`$, all the variable terms cancel. The total adjusted cost is at most $`41319+158749+4\cdot26105=304488`$. This bound is attained in the table when all five indices are one.

Hence the sum of the winning fractions in parts per million for each first seed is at least

```math
(10^6-647181+9294-304488)\cdot669-31791600=6759525.
```

The two transversal triples in a partition are the seeds. The first one is the triple containing $`c`$, so choices of $`a,e`$ cannot overlap. Taking four choices of $`e`$ for each $`a`$ and [removing the ordering](three-exceptions-33.md#distinct-partitions) gives at least

```math
20\cdot6759525\cdot432081216000/10^6=58413275631648
```

winning partitions. Apply the [graph transfer](WildExchangeSharp.lean) and the [two-exchange distance theorem](two-isolated-triples.md).

## Verification

Use the same [commands and scope](three-exceptions-33.md#verification) as for three exceptions. In [Lean](WildThirdChoice.lean), `Six.total` records the internal-edge equation and `six_total` proves the uniform bound. Use `Schedule.six` and `Mode.five` in the [combined theorem](WildThirdThirty.lean). The derivation of the scheduling and counting inputs from the graph is written above. The [Python check](team30.py) also covers all 252 ordered choices of the five indices with sum at most five.

Clear1nsight used OpenAI Codex for this argument and verification.
