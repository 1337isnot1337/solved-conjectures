# Two fixed exchanges for all five steps

Use the [three teams and ordinary matchings](switched-columns.md#allowed-matchings) with vertices $`0,\ldots,10`$ in $`A`$, $`11,\ldots,21`$ in $`B`$, $`22,\ldots,32`$ in $`C`$ and singleton 33. The coordinates in each team are taken modulo 11.

**Theorem.** The same two exchanges work throughout the following family of $`2^{75}6^5`$ one-factorizations up to colour names on the labelled vertices. The wild number is **22** at both orders 33 and 34. At order 34 the singleton is prescribed. For order 33 the hypothesis concerns the completion by the missing colours.

For a different extension see [permutations on all 55 prisms](sectors.md). There the winning pair of exchanges may depend on the colouring.

## The family

Begin with the [ordinary factorization](switched-columns.md#changing-all-33-colours) in which the colour with centre $`a`$ matches the next team to the last by adding $`-2a`$. Name each colour by the mate of 33. Keep the same fifteen pairs of colours. For each cyclic choice of first team and each $`a\in\{1,3,4,5,9\}`$, take the colours centred at $`a`$ and $`8a`$ in the first two teams. Use origins $`a,8a,6a`$ in this cyclic order.

* At **each** step $`1\le d\le5`$ the six vertices at offsets $`\pm d`$ give an alternating six-cycle. Independently exchange the two matchings there or leave them as they are.
* For the three colours at centre zero, the six points at each step support the three matchings of a triangular prism. Independently permute these matchings at each of the five steps.
* In every group leave the edges on the origins and 33 alone.

The groups use disjoint sets of colours, and each step within a group has its own vertices. Every operation preserves the edges used. Different choices can be distinguished by the colour on some edge, and the edges at 33 fix the colour names. This gives the stated count.

## The common start

```text
 7 14 24      0 11 22     10 13 26     23 29 32
 3  6 21      1 25 31      2  5 30      4 20 28
 8 15 16     12 17 19      9 18 27     33
```

Exchange **7 with 0** and **26 with 29**. These exchanges involve four different triples. Both orders end at the same winning partition.

| Exchanges made | Colours guaranteed to fail |
| --- | --- |
| Neither | 0, 10, 11, 14, 22, 24, 26 |
| Only 7 with 0 | 10, 26 |
| Only 26 with 29 | 0, 11, 14, 22, 24 |
| Both | All colours succeed |

Indeed the first three triples are origin triples. Together with the root they are closed respectively in colours $`14,24`$, in $`0,11,22`$ and in $`10,26`$. Any exchange of two ordinary vertices leaves at least one of those triples intact. In particular **no single exchange wins**. Some colours beyond the ones displayed can fail. Equality in every row occurs for the example that makes every switch of steps 1 and 2, cycling the three zero colours forward there, and leaves steps 3, 4 and 5 unchanged.

For the last row, consider just one colour at a time. Each of the thirty nonzero-centre colours has $`2^5`$ partner maps. Each of the other three has $`3^5`$. Check the $`30\cdot32+3\cdot243=1{,}689`$ maps by contracting the final triples and testing whether all twelve vertices are connected. Every test passes. In fact the conclusions hold for **any** one-factorization whose partner maps are in this list. Apply the [triple criterion](order-39/README.md#reduction-to-triples) to give the 22 wild edges and the [sharp transfer](WildExchangeSharp.lean) for both orders.

## Why one switch per colour does not suffice to describe the example

Consider a one-factorization satisfying the [individual one-switch hypothesis](switched-columns.md) in some labelling. Adjoin the root to one of its three teams. In this twelve-set every colour based in that team has at least five internal edges, since at most one home edge was changed. Every other colour has at most one internal edge. This applies to the team of the mate of the root under **any chosen colour**.

In the example with steps 1 and 2 switched take colour 0 as the chosen colour. Choose five of its internal edges in the proposed twelve-set. For every one of the $`\binom{17}5=6{,}188`$ possible five-edge choices there is a colour having **exactly two** edges on the ten-set. Adding two vertices leaves that colour with two to four internal edges. This contradicts the necessary condition. The argument permits changing both the teams and the root.

## Checks and credit

Run `python3 -IB cycle_moves.py` here. This [separate check](cycle_moves.py) includes all 495 exchanges at the start, the example and all 6,188 ten-sets. From [lean/](../../lean/) run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_cycle_moves.sh
```

Lean checks the [terminal partition](WildCycleMoves.lean), [seven forced failures and distance](WildCycleObstruction.lean), [construction](WildCycleBuild.lean), [count and coverage](WildCyclePlans.lean), [exact example](WildCycleTight.lean), [five-edge test](WildCyclePairs.lean), [ten-set implication](WildCycleGap.lean) and [obstruction under arbitrary relabellings](WildCycleExclude.lean). The count distinguishes labelled vertices, with colours fixed by their root mates. Isomorphic colourings are allowed.

This is a restricted case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), under #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). It builds on [Krystian Boruszewski's three-team work](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams), the [prism construction](prisms.md), [six-cycle switches](six-cycles.md), [two-exchange arguments](two-exchange.md) and [individual column example](switched-columns.md#changing-all-33-colours). See also [Kaski, de Souza Medeiros, Östergård and Wanless](https://doi.org/10.37236/3606) on switching. The unrestricted cases remain open.

Clear1nsight used OpenAI Codex in developing the example, proofs and checks.
