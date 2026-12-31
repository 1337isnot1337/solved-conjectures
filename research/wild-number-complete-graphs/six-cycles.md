# A simultaneous repair on alternating six-cycles

We use [Krystian Boruszewski's three-team construction](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams) and the conventions of the [five-prism example](prisms.md). This is a restricted result for [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), listed under #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056).

**Theorem.** There is a family of **4,588,850,656,051,200,000** labelled factorizations, up to colour names, on which the same two exchanges win from the same failing start. No single exchange wins. Each intermediate layout has exactly one failure. The wild number is 22 both at order 34 with the root prescribed and at order 33 upon deleting it. Each factorization has at most **27 regular colours** for any choice of root and division into teams. These examples attain the minimum number of regular colours implied by the [two-home hypothesis](two-homes-33.md).

See also the [individual column test](switched-columns.md), where the choice of the two teams and the six points can depend on the changed matching. It allows all 33 colours to change. The winning partition and the exchanges there may depend on the factorization.

## The switches

Use coordinates modulo eleven on $`A,B,C`$, numbered 0 to 10, 11 to 21 and 22 to 32 respectively. The root is 33. Use $`M(j,i,k)`$ for the matching with home $`j`$, centre $`i`$ and shift $`k`$. It pairs the root with the centre, reflects the other points of the home team about the centre and pairs the next team to the last by adding $`k`$, with teams in cyclic order.

For each $`d=1,\ldots,5`$ choose $`i_d`$ so that the five centres are distinct and all ten coordinates $`i_d\pm d`$ are distinct. Use $`M(B,0,0)`$ and all five $`M(A,i_d,i_d)`$. Complete the unused centres on each team by matching them bijectively to the unused shifts, independently on each team. As [before](prisms.md#the-family) this is a factorization.

For each $`d`$, writing $`i=i_d`$, take the six vertices

```math
A_{i\pm d},\quad B_{\pm d},\quad C_{i\pm d}.
```

They form one alternating cycle in $`M(A,i,i)`$ and $`M(B,0,0)`$. The first colour pairs the two $`A`$ points and matches $`B`$ to $`C`$ with like signs. The second pairs the two $`B`$ points and matches $`C`$ to $`A`$ with like signs. Interchange the two colours on this cycle. The five cycles are vertex-disjoint and avoid the root. This preserves properness and changes exactly six colours, all of which are now irregular.

The [enumeration](six_cycles.py) tries centres in order, maintaining the set of already used coordinates. There are four possibilities with $`i_1=0`$.

```text
0 2  6 9  1
0 4  1 7  2
0 7 10 4  9
0 9  5 2 10
```

Adding a common residue gives 44 lists. Each gives $`6!\,10!\,11!`$ choices of the shifts. The root identifies the colours even when their names are forgotten. The mates of $`B_d`$ in the colour of $`B_0`$ recover $`i_d`$, and the unused shifts are read off the unchanged colours. This proves the stated count.

## The same two moves

Use the following start.

```text
23 24 25     29 30 31      6 10 22      1  5 28
 0  3 32      9 13 15     12 17 19      8 16 18
11 26 27      2  7 14      4 20 21     33
```

Swap 24 with 22 and 30 with 28. Name colours by the root mate.

| Moves made | Failed colours |
| --- | --- |
| Neither | 24, 27, 30 |
| Only the first | 30 |
| Only the second | 24 |
| Both, in either order | None |

The first and second triples are each closed with the root, in colours 24 and 30 respectively. Their union without the root is closed in colour 27. All three colours are unchanged matchings at home in $`C`$. A single exchange leaves one triple intact or exchanges points between the two triples and preserves their union. Hence no single exchange wins.

The failure table follows from the [cut test](WildExchangeCuts.lean) on each of the following partner maps individually.

* The 363 ordinary choices of team, centre and shift.
* The 55 first-team matchings obtained by switching for one choice of $`i,d`$.
* The 44 matchings at $`B_0`$ obtained by switching at all five steps.

In particular the result about the table and both sharp values holds for **any** factorization using only these 462 maps.

## Why 27 is optimal even at another root

Any two unchanged colours with the same home have distinct centres and distinct shifts. Their union consists of a 12-cycle on the home and root, and a 22-cycle on the other two teams. For the latter cycle, alternating the shifts generates a nonzero translation. On the home team regard each reflection as fixing its centre. A set invariant under both reflections is invariant under their product, again a nonzero translation, and so is empty or full. This proves connectivity there on reattaching the root. Thus the only 12-set invariant under both matchings is the original home with the original root.

Suppose a new choice of root and teams has at least 28 regular colours. At least 22 of these are unchanged. Group them by their new homes. A group without a pair from the same original home has at most three members. Hence at least two groups contain such a pair, since $`11+3+3<22`$. Each pair forces its new home plus the new root to equal its original 12-set. The two forced sets meet in just one point, which must be the original root. This recovers all three teams as well, a contradiction.

## Partial choices of the switches

There is a larger family if some steps are omitted and the same first-team colour can participate several times. Keep the condition that all the coordinates $`i_d\pm d`$ used by the switches are distinct. Keep shift zero at $`B_0`$ and the identity shift at each used centre in $`A`$. The remaining shifts are arbitrary bijections as before.

For each step try omission or one of eleven centres, discarding repetitions of a used coordinate. If there are $`k`$ distinct centres, the number of lists for $`k=0,\ldots,5`$ is $`1,\ 341,\ 1980,\ 3300,\ 1430,\ 44`$, respectively. Each has $`(11-k)!\,10!\,11!`$ completions. An omitted step is recognizable by the pair $`B_d,B_{-d}`$ in the matching at $`B_0`$. This gives **309,419,316,461,548,339,200,000** labelled factorizations up to colour names.

The same failure table holds without any changes for 6,712 of the 7,096 lists. Translating all coordinates of $`A,C`$ by one and keeping $`B`$ fixed gives a further 363 successes. Translating by two covers the remaining 21. Indeed this translation adds the same amount to the chosen centres, carries each switching cycle to the corresponding new cycle and preserves the set of ordinary maps. Use the inverse translation on the start and both moves. The [check](six_cycles.py) tests the altered matchings of each list in all four layouts, trying the three translations in order. The three closed sides are carried back at the same time.

## Verification

From [lean/](../../lean/) run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_six_cycles.sh
python3 -IB ../research/wild-number-complete-graphs/six_cycles.py
```

The [Lean definitions](WildSixLayout.lean) specify the 462 maps and the two exchanges. The [finite checks](WildSixChecks.lean) use kernel reduction. The [proof](WildSixRepairs.lean) gives the failure table, commutation, absence of any single repair and both sharp values from the condition on the individual partner maps. It uses the [shared three-cut lemma](WildPrismRepairs.lean).

The construction, enumeration of lists and optimality of 27 are written or computer-assisted. The extension to all partial lists uses Python. This separate calculation checks connectivity directly, tests all 495 single moves against the cuts, and checks properness for the identity completion of every list.

Clear1nsight used OpenAI Codex for this result and verification.
