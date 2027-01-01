# Lean proofs on graphs, illumination and permanents

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed six formalizations with Claude Sonnet 5.6. They cover parts of five results in the [formalization guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/formalization.md). The two illumination proofs concern the same result.

## Flows, repeated layers and online matching

- [Half-flow pairs](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tutte-five-flow-short-cycle-factors/FORMALIZATION.md). Lean checks when boundary values extend around a cycle and gives a compatibility test for pentagons and hexagons. For a finite family of pentagons and even cycles, the smoothing condition suffices for compatibility. [#3984](https://github.com/1337isnot1337/solved-conjectures/pull/3984)
- [Frankl’s conjecture on repeated layers](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/frankl-conditional-path-occupancy/FORMALIZATION.md). For each positive activity and each nonempty cross-section with a compatible two-coloured interface, one label has a uniform deficit below one half deep inside the strip. A sufficiently long strip contains an adjacent pair of rare vertices. [#3985](https://github.com/1337isnot1337/solved-conjectures/pull/3985)
- [Online matching with nested hidden sets](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-order-online-matching/FORMALIZATION.md). Fix a sequence of proper requests. With relabelling symmetry, unit weights and a common initial type bound, choosing a free neighbour of largest updated cap is optimal among deterministic policies that may use the full history. The numerical bounds on the competitive ratio use separate certificates. [#3986](https://github.com/1337isnot1337/solved-conjectures/pull/3986)

## Illuminating products of convex bodies

- [Illumination with a planar factor](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/illumination-smooth-planar-products/FORMALIZATION.md). For a convex body of positive dimension d times a planar body, every illumination has at least 2d + 3 directions for even d or 2d + 4 for odd d. When both bodies are smooth, these bounds are exact. [#3987](https://github.com/1337isnot1337/solved-conjectures/pull/3987)
- [Several planar factors](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/illumination-smooth-planar-products/FORMALIZATION.md). For smooth factors the illumination bounds agree when the base dimension is positive and even. In odd dimension with `r ≥ 2` planar factors, the upper and lower bounds differ by `2^(r−1)−1`. [#3989](https://github.com/1337isnot1337/solved-conjectures/pull/3989)

## The permanent of a signed matrix

- [The Hall obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/real-van-der-waerden-radius/FORMALIZATION.md). Consider real matrices of order at least three with row and column sums one. Lean gives the minimum squared Frobenius distance from the flat matrix to a matrix whose support has no perfect matching. A strictly closer matrix can already violate the permanent bound. The lower bound under an entry restriction remains a written proof. [#3990](https://github.com/1337isnot1337/solved-conjectures/pull/3990)
