# Changing individual matchings on three teams of eleven

This is a sufficient condition for [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), listed under #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). We use the [root completion and triple criterion](order-39/README.md#reduction-to-triples). At order 34 fix the vertex to be left isolated by the wild edges. At order 33 adjoin a root in the missing colours.

**Theorem.** Suppose that in one common labelling each of the 33 perfect matchings has one of the forms below. Then at least **1,188** distinct partitions into eleven triples and the singleton connect every colour after contraction. The wild number is **22** both before and after deletion of the root. Every one of the 33 matchings can be of the changed form, as in the [example](#changing-all-33-colours).

By the [two-exchange theorem](two-isolated-triples.md), each winning partition can be reached from at least **100** different failing partitions by two exchanges on four different triples. Both intermediate partitions fail. There are also at least 100 starts from which no single exchange wins but two exchanges on four different triples win in either order. These two collections can differ.

For [independent choices on all five six-cycles of each designated pair](cycle-moves.md) there is a common start and a fixed pair of exchanges, with no successful single exchange. That family includes the example below and also an example outside the present theorem under every relabelling.

## Allowed matchings

Give each of three teams $`A,B,C`$ eleven coordinates modulo 11. Use their cyclic order. Write $`v=(a,b,c)`$ for an origin in each team, in the fixed order $`A,B,C`$. The offset of a vertex with coordinate $`x`$ in team $`i`$ is $`x-v_i`$.

* The ordinary matching $`M_j(v)`$ pairs the root with the origin in team $`j`$. Within $`j`$ it pairs opposite nonzero offsets. It pairs the other two teams by equal offsets.
* To change $`M_j(v)`$, choose a different team $`l`$ and a step $`d`$ from 1 through 5. On the six points at offsets $`\pm d`$ use $`M_l(v)`$ instead. These six points form an alternating six-cycle. Each of the two matchings pairs them internally, their edge sets there are disjoint, and a union of two disjoint perfect matchings on six points can only be a six-cycle.

There are $`3\cdot11^2=363`$ ordinary maps, since only the difference of the two other origins matters. There are $`6\cdot11^3\cdot5=39{,}930`$ changed maps. The home team and its origin are recovered from the root edge. The missing home pair identifies the step. The new internal pair identifies the second team and its origin, and the two new edges out of the home team identify the remaining origin.

We assume a one-factorization throughout. The origins, direction and step may differ from colour to colour. We do not require a simultaneous choice of disjoint pairs of matching colours to switch. In particular, three colours can be cycled on the same six vertices. Switching changes the input colouring. The two exchanges in the conclusion change only the partition.

## Counting winners

Use $`0,\ldots,10`$ for the first team, $`11,\ldots,21`$ for the second and $`22,\ldots,32`$ for the third. The root is 33. Start with this partition.

```text
22 23 25     14 28 29      9 24 31      1  5 30
 0  4 32      6 13 15     11 12 19      8 16 21
10 26 27      2  7 17      3 18 20     33
```

Permute the teams arbitrarily and, in the three source teams, replace the coordinates $`x`$ by $`ux+t_i`$. Use one nonzero multiplier $`u`$ and three arbitrary translations. This gives $`6\cdot10\cdot11^3=79{,}860`$ different partitions even after forgetting the names of the triples. To check distinctness, in each target team record the unordered pairs in a common triple. All $`3\cdot10\cdot11=330`$ choices of source team, multiplier and translation give different records. Equivalently, comparing two such records reduces to checking which affine maps carry the within-team pairs of one original team to those of another. Only identities on the same team work. This recovers the whole relabelling.

For the original partition, check each matching by adding its edges after contracting the triples and asking whether all twelve vertices are connected. For each of the three ordered pairs of teams in the table, the first column of counts starts with the first team and changes to the second on the six points. The second column reverses this change. Each count uses the $`5\cdot11^3=6{,}655`$ choices of step and origins. The last column counts failures of the ordinary matching with the first team at home, retaining the unused step in the count.

| Teams | Forward | Backward | Ordinary |
| --- | ---: | ---: | ---: |
| $`A,B`$ | 182 | 102 | 0 |
| $`B,C`$ | 232 | 299 | 0 |
| $`C,A`$ | 187 | 190 | 55 |
| Total | 601 | 591 | 55 |

The only failing ordinary map has home $`C`$, centre 0 and shift 4 from $`A`$ to $`B`$. It occurs $`11\cdot5`$ times.

Pull a fixed changed matching back to the original partition. For each team permutation its two teams are now prescribed. The pulled-back step is $`u^{-1}d`$ up to sign, taking each of the five values twice. For any fixed multiplier the translations give each triple of origins exactly once. As we run over team permutations each ordered pair occurs once. A changed matching therefore rules out $`2(601+591)=2{,}384`$ choices. An ordinary one rules out $`2\cdot2\cdot55=220`$. In particular at least

```math
79{,}860-33\cdot2{,}384=1{,}188
```

partitions win. Taking two edges of a tree in each triple gives the 22 wild edges. The [formal transfer](WildExchangeSharp.lean) includes the lower bounds and deletion of the root.

## Changing all 33 colours

Begin with the ordinary matching at centre $`a`$ of each team, matching the next team to the last by adding $`-2a`$. This is a one-factorization. The centre determines a unique root edge, each internal edge has a unique midpoint, and $`a\mapsto-2a`$ is bijective.

For each team $`j`$ and each $`a\in\{1,3,4,5,9\}`$, take origins $`a,8a,6a`$ in cyclic order starting at $`j`$. Switch the colours based at the first two origins on the six-cycle of step 1. The shifts agree with the two ordinary matchings since $`6a-8a=-2a`$ and $`a-6a=-2(8a)`$ modulo 11. The five values of $`8a`$ are exactly the other five nonzero residues. These fifteen pairs of colours are disjoint. In the three remaining colours use origins zero and cycle all three matchings forward on their six common points of step 1. Each of these operations preserves the set of edges used, so the result is again a one-factorization.

Every colour sends a point of its home team to a different team. Thus no colour is regular for this division, in the sense of the [three-team theorem](three-teams-33.md). Even allowing **any root and any new division into teams**, the maximum number of regular colours is **three**. Here is a separate finite check.

Write $`t`$ for the team labels of the 33 ordinary points, viewed in the field of three elements. In a regular colour with partner map $`m`$ at root $`r`$, every edge $`xy`$ away from the root satisfies

```math
t(x)+t(y)+t(m(r))=0.
```

This says that the two endpoints are both at home or are in the two different other teams. Conversely these equations suffice for regularity when there are eleven points of each label.

For each root and unordered triple of colours, form the corresponding 48 equations in 33 variables. Constant solutions give rank at most 32. Of the $`34\binom{33}{3}=185{,}504`$ systems, 185,479 have rank 32 and the other 25 have rank 31. Every four colours at the same root contain a rank-32 triple, so they cannot all be regular. To see this last check it suffices to extend each deficient triple by any larger fourth index and check the other three triples. At root 0, the labels in vertex order below use 3 to denote the root and give regular colours 0, 11 and 22, named by their mates of the **original** root.

```text
3200000000220111111110112222222210
```

The example also lies outside the [mixture of row and split matchings](circle-switches.md#two-kinds-of-matching) in any labelling. Split matchings are regular on the three layers, so at most three colours could be split. At least eight of the eleven rows would then have all three root mates belonging to row matchings. Each such row and the root would induce a four-set using just three colours, since each of the three row matchings pairs these four points internally. Testing all four-sets gives just one, $`\{0,11,22,33\}`$.

## Reproduction and credit

Run `python3 -IB switched_columns.py` here. The [program](switched_columns.py) uses graph connectivity for the counts, tests distinctness and properness, and checks the example by elimination modulo three. It also counts 28,503 successful partitions of the 79,860 for that particular example.

From [lean/](../../lean/) run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_switched_columns.sh
```

The [Lean statement](WildColumnWins.lean) uses the [individual matching condition](WildColumnChoose.lean). The [layout](WildColumnLayout.lean) stores the displayed triples and inverse permutation in six-bit entries starting at the low end. The [table](WildColumnTable.lean) groups the checks by direction, team, step and first coordinate. Each [forward](WildColumnForward.lean), [backward](WildColumnBackward.lean) and [ordinary](WildColumnPlain.lean) calculation uses kernel reduction. Lean proves the [affine change of coordinates](WildColumnAffine.lean), [team permutation](WildColumnFlip.lean), [distinctness](WildColumnDistinct.lean), union bound, repair conclusions and sharp values. It also verifies the [example](WildColumnExample.lean) as a one-factorization of the required form with every colour irregular on the specified teams. The comparison over all roots and teams, four-set count and number of successes on this particular example are outside Lean.

This uses [Krystian Boruszewski’s three-team setting](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams), the [affine counting method](circle-switches.md), [six-cycle switches](six-cycles.md) and [two-exchange results](two-exchange.md). For switching operations see [Kaski, de Souza Medeiros, Östergård and Wanless](https://doi.org/10.37236/3606). The unrestricted cases at both orders remain open.

Clear1nsight used OpenAI Codex for the construction, proof and checks.
