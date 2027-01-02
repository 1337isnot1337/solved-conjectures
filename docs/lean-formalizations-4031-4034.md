# Density sumsets, path partitions, parity and bases

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed these four Lean formalizations with Claude Opus 5.6.

## Density sumsets

How much must two sets change to attain equality in the density bound for their sumset? The [stability proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ackelsberg-richter-density-stability/FORMALIZATION.md) preserves both densities. It gives a linear estimate for the size of the changes and proves the finite comparison. Both stability bounds assume John T. Griesmer’s compact-group theorem. See [#4031](https://github.com/1337isnot1337/solved-conjectures/pull/4031).

## Directed cographs

Fix a directed cograph, a natural number $`k`$ and any $`k`$-optimal path partition. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/berge-strong-directed-cographs/FORMALIZATION.md) constructs a partial proper coloring in which each path meets exactly as many colors as it has vertices, up to a maximum of $`k`$. The coloring can depend on the chosen partition. See [#4032](https://github.com/1337isnot1337/solved-conjectures/pull/4032).

## Prescribed parity

For every $`t`$, the [packing and covering theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chen-prescribed-parity-exact-one-marker/FORMALIZATION.md) gives a bound that depends only on $`t`$. Either paths of the prescribed parities connect $`t`$ distinct demand pairs with at most two paths through any vertex, or a set of at most that size meets every eligible path. Subdivided grids show why the theorem must allow two paths through a vertex. The formalization also treats cycles through exactly one marker and a signed version with shared terminals. See [#4033](https://github.com/1337isnot1337/solved-conjectures/pull/4033).

## Rota’s basis conjecture

The [common-reference results](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rota-basis-common-reference-distance/FORMALIZATION.md) give a decomposition when the total exchange distance to a fixed basis is at most the rank. A separate proof handles sparse dependencies. The online theorem places all but the last row before the last basis is known, under explicit sparsity bounds. The unrestricted conjecture remains open. See [#4034](https://github.com/1337isnot1337/solved-conjectures/pull/4034).

Return to the [formalization index](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/formalization.md).
