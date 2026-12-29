# Černý’s conjecture for swaps and directed three-cycles

**Partial result.** Suppose a complete deterministic automaton on $n$ states has a collection of letters each acting as a single transposition or three-cycle and fixing every other state. Join two states if some such letter moves both. If this graph is connected and the automaton has any nonbijective letter, it admits a reset word of length at most $`(n-1)^2`$. The alphabet may contain other letters. A three-cycle need only be available in one direction.

A reset word sends every initial state to the same final state. [Černý’s conjecture](https://arxiv.org/pdf/2508.15655#page=3) asks for this length bound whenever a reset word exists. The [general problem](https://github.com/1337isnot1337/solved-conjectures/issues/2484) remains open.

**Other hypotheses on the letters.** [Dave Goel, version 2](https://hexagonmath.org/pdf/2611.00635v2#page=1) obtains the Černý bound under a degree-one quasi-Eulerian condition and [Yinfeng Zhu](https://arxiv.org/abs/2607.19675v1) treats synchronizing automata with a letter having just one cycle in its functional graph. [David Ganz](https://hexagonmath.org/pdf/2612.10880v1#page=1) studies prescribed translations generating a cyclic group. The worst reset length among synchronizing completions is subquadratic along a sequence exactly when the directed diameter of the prescribed translations is sublinear. The argument here uses a connected graph of swaps and three-cycles present as individual letters.

## Routing a pair

Start with tokens on all states in the current image and let $r$ be the number of empty states. The [two-position theorem](TWO-POSITIONS.md) puts tokens on any prescribed pair in at most $2r$ permutation letters, provided at least two tokens remain. This cost is sharp on a path with adjacent swaps.

Choose a pair that the nonbijective letter identifies. Each time we fill these two positions and apply that letter, the image shrinks. Each value of $r$ is charged at most once. The total length is at most

```math
\sum_{r=0}^{n-2}(2r+1)=(n-1)^2.
```

[Ruszil](https://doi.org/10.1007/978-3-031-33264-7_17) proved synchronization and a quadratic length bound for automata with coinciding cycles. The [comparison](ROUTING-AUDIT.md#comparison-with-previous-results) explains how the number of empty states improves the bound for these short cycles. Arbitrary generating sets of a transitive permutation group are outside this theorem.

## Verification and credit

**Lean status:** full. [`CernyTwoPositions.lean`](../../lean/Conjectures/CernyTwoPositions.lean) proves the reset bound $`(n-1)^2`$ and the two-position theorem for every $`n`$, using only the standard axioms. See the [formalization scope](FORMALIZATION.md). The [written proof](TWO-POSITIONS.md) has a [second AI worker’s review](ROUTING-AUDIT.md) and an independent [finite check](check_two_positions.py) through five states. No external refereeing. The computation checks examples and is unnecessary for the proof.

OpenAI Codex developed the [original argument](https://github.com/1337isnot1337/solved-conjectures/commit/39c936d3f7ac3a449428b835dbf7a37a2fe3b9e9) and [reviewed version](https://github.com/1337isnot1337/solved-conjectures/commit/6f84fa769e4a0a6b799ddf4ab6e12012f490d766) for Cinna Davis’s project. If you use the result, please credit the authors and cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](TWO-POSITIONS.md).
