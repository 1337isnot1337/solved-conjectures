# Tutte’s 5-flow conjecture: prescribed short-factor half-flow pairs

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks the pentagon and hexagon rules, the boundary criterion and a sufficient smoothing condition for pentagons and even cycles](FORMALIZATION.md). The other statements are not formalized, and there is no independent review or priority claim.

For the stronger half-flow-pair formulation, a prescribed pentagon factor works exactly when its quotient is bipartite. An explicit boundary criterion treats hexagons, and smoothing consecutive ports gives a sufficient condition for factors with even cycles of arbitrary lengths. A Hall slot test also certifies reset patterns on arbitrary factor-cycle lengths. Requiring the pair’s usual circular combination to be already integral would force a nowhere-zero 4-flow. The additional proofs give the sharp 2/3 threshold on a fixed pentagon quotient and a cut criterion for simultaneous odd-cycle correction. The unrestricted named conjecture remains open.

**A related existence theorem.** [Nikolay Ulyanov, *Graph Puzzles V.6-preview*, Theorem 1.1](https://hexagonmath.org/pdf/2612.09768v1#page=2) reports a nowhere-zero 5-flow for every bridgeless cubic graph of weak oddness at most four. This means some spanning even factor has at most four odd-order components, counting isolates. Existence of a flow does not specify a half-flow pair compatible with a given factor.

[Prescribed-factor proof](PROOF.md) · [Sharp pair threshold](PENTAGON-PAIR-THRESHOLD.md) · [Odd-cycle routing theorem](ODD-FACTOR-ROUTING.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/362)
