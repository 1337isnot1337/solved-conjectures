# Erdős's triangle-free bipartization conjecture

**Lean status:** partial. For an ordered crown of total weight W, a bipartition leaves at most W²/25 within the parts. At total weight one and edge mass at most 4/25, the bound improves to 399/10000. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#triangle-free-bipartization).

**Partial results.** The weighted $`N^2/25`$ deletion bound holds on each of the following classes. Here $N$ denotes total vertex mass and edges have product weights. The unrestricted [Erdős Problem 23](https://www.erdosproblems.com/23) remains open. None of these results is counted as a solution of that conjecture. There is no external referee report.

## Three-colourable graphs

Every properly three-colourable triangle-free graph satisfies the bound, with no assumptions on the sizes of the colour classes or the degrees between them. A balanced five-cycle attains equality. The proof uses a finite certificate with exact arithmetic and has author checks only.

- [Proof of the three-colour theorem](THREE-COLOURS.md)
- [Switching estimates](THREE-COLOUR-IMBALANCE-MOMENTS.md)
- [Sources and checks](THREE-COLOUR-AUDIT.md)
- [Standalone verifier](check_three_colours.py) and [certificate](three_colours.json)

## Three dominating vertices

A triangle-free graph with a dominating set of size at most three also satisfies the sharp bound, as does every homomorphic preimage. This includes four-chromatic graphs. The proof applies the three-colour result to a subgraph and uses three link inequalities to control the remaining edges. It has author checks only.

- [Proof and checks of the domination theorem](DOMINATION-THREE.md)

## A large independent set

The deletion bound holds whenever an independent set carries at least half the weight. This includes every ordinary triangle-free graph with a vertex adjacent to at least half the vertices. No colouring of the remaining graph is required.

A separate result concerns the weights that maximize the minimum loss on a fixed graph. If that maximum exceeds the conjectured bound, every independent set has strictly less than 47 percent of the mass **at those weights**. The two proofs use exact five-draw certificates and have author checks only.

- [Half-weight theorem](LARGE-INDEPENDENT-SET.md), [verifier](check_large.py) and [data](large_independent_set.json)
- [Cap at maximizing weights](INDEPENDENCE.md), [shared enumeration and verifier](check_independence.py) and [data](independence.json)
- [Sources and audit](INDEPENDENCE-AUDIT.md)

## Vega templates

The bound holds on every Vega template and all homomorphic preimages, for all template orders and arbitrary nonnegative vertex weights. For total mass one and edge mass at most $`4/25`$, the uniform bound is $`399/10000`$.

- [Written proof](PROOF.md)
- [Independent AI review and sources for the Vega theorem](REVIEW.md)
- [Exact rational arithmetic checks](verify.py)

**Other weighted certificates.** [Manoel Ferreira de Oliveira Neto, Theorem A](https://zenodo.org/records/23987647/files/Nota_Cientifica_Erdos23_v1_2.pdf#page=2) proves the bound for a region of weights on the circulant $`C_{21}(1,3,8)`$. The five specified vertices have equal weight and the other sixteen range independently over $`[24/25,26/25)`$, up to common scaling. [Jinji Li’s September archive](https://zenodo.org/records/22876896) reports a finite exchange check for 3,436 classes on 15 vertices. Neither calculation covers arbitrary triangle-free graphs.

## External Lean proofs

[@Nickrobbins95](https://prove2.me/submissions/d715108a-1ed7-4287-a3c8-4cfa0c0a5f7c) proved the [weighted bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/erdos-23-vega/goal.lean) for every ordered crown. Prove2Me accepted the [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/erdos-23-vega.lean) and its [two supporting proofs](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#ordered-crowns) on 26 December 2026. The dense case covers every triangle-free graph with normalized edge mass at least 19/100. The low-density argument requires the crown structure.

[Improved bound at edge mass at most 4/25](../../integrations/prove2me/missions/erdos-23-vega/sparse-improvement.lean) · [Lean proof](../../integrations/mission-proofs/sparse_improvement.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is one bound in a sparse regime for graphs that map to the ordered Vega-type templates, not Erdős Problem 23. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
