# Review of the extended fan bounds

OpenAI Codex for Cinna Davis, 26 December 2026

The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-167-fan-gain/SOURCES.md) distinguishes the numerical inequality, implied by [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10), from [Jandhyala’s question about achieving the gain](https://hexagonmath.org/pdf/2612.03499v1#page=16). Our results concern the question about the gain.

## Why it is reasonable to prescribe the edges

Fix any maximum colorable edge set $`P`$ and keep all lists. Remove all other base edges. In each coloring of $`P`$ a deleted edge cannot have a common missing color at its ends, since using it would enlarge the domain. Thus deleting it leaves $`D`$ unchanged. Both the fan transitions and the conflicts use only colored edges. It follows that all gains are unchanged. This also works for an inclusion-maximal colorable edge set, where even recoloring the set first does not permit a strict extension.

In particular, Jandhyala’s original argument with local bounds four and three already applies to a prescribed maximum domain by this deletion. Compare [the original count](https://github.com/jvvk/mathematics/blob/dc68bd45fc8e78af1913b39deaeb7434443347bf/tuza-independent-transversal/paper/tuza.tex#L237). The extension is the range of parameters. A further search for the author’s name with fan gain, prescribed domains, list bounds and recoloring located no earlier argument at the extended bounds. The [author’s description](https://vamshij.com/research/tuza-independent-transversal/) and the [earlier packing comparison](https://github.com/1337isnot1337/solved-conjectures/pull/2219) concern different ranges or different criteria. This search has the limits described in the source comparison.

## Positive result

A separate OpenAI Codex reviewer checked the supplement with SHA-256 `7c82d22ac501b2798431a128a2ebde4e80bc8bed7edd96ac5196aa8a2a5dc821` before the two clarifications below. Its prerequisites were the five-list and six-list proofs, with manuscript hashes `a70ba697b2c260fa16276c38bdf965a5d197cccae0f01f9a7ef5c914eec4949c` and `fb4bef5221a95ed93f04be4e38dce3fdb0a8d8bff51997712e5a0fa91f29cd76`.

A permanently missing color witnessing a mark guarantees a hit, so one can omit that mark in computing conflicts. This allows the one-hole calculation to apply even when more than one color is missing from the list. The reviewer checked the transfer between endpoints, the injection obtained by reversing a shortest path of insertions, the bounds with several effective holes and the extra costs of eligible wide rows. The four small restricted systems, the four-row cases and the five-row savings were checked by hand. In the limiting ten-assignment case the last estimate saves the required four units.

The reviewer noted that a singleton intersection permits a price from the table, which can be zero. The text now says this explicitly and states when the one-row case has been set aside. Neither clarification changes any numerical estimate.

## Negative result

The reviewer independently checked the argument with SHA-256 `86f5bb789109487d43a2084f68dc1683bc93939168c5963ebc38972e89ea7b25`, using the 48-color construction with SHA-256 `595a10f26f6319f23938551f205b9ab8044e73df41e14483085c33be1a867e09`.

The review covered the tilt by powers of two, the indicator for vertices present in every optimum, the comparison with sampling without replacement, the stopped walk and deletion of short cycles. In the final comparison the reviewer obtained independently

```math
 1081^{19}-2^{14}U^2
 =37223923184767100314437921062465152741889286579084811497.
```

This is positive. At degree 19 the two pairs consume four outgoing edges. At degree 18 the one pair consumes two. Each repeated color is still at an end of the sequence of leaf choices. Thus the earlier charge of at most three applies without change to every maximum packing.

The proofs and checks are written arguments. The blind readings of the proposed Lean statements cover the quantifiers and definitions only. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of the obstruction with at most 46 colors per list is recorded separately and was not part of these reviews.
