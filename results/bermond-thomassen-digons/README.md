# Bermond–Thomassen conjecture

**Related work.** [Bang-Jensen, G. Wang and Y. Wang, Theorem 1.2](https://arxiv.org/pdf/2610.11517v1#page=2) obtained the earlier asymptotic threshold $`2k+C k^{3/4}\sqrt{\log k}`$ for all sufficiently large $`k`$. [Ai and Yi](https://arxiv.org/abs/2612.36586) report the full $`2k-1`$ threshold for $`k\ge10^{9000}`$. They also prove the sharp fractional cycle-packing bound $`\nu^*(D)\ge(d+1)/2`$ at minimum out-degree $`d\ge1`$. This improves the strict inequality in our [fractional note](STRICT-FRACTIONAL.md).

[Toru Tanaka’s Lean submission](https://data.palomar-registry.org/entries/PALOMAR-2026-12-18-000128-v1.json) and the [23 December paper](https://hexagonmath.org/pdf/2612.06692v1#page=1) give $`f(k)\le13k`$ for every $`k\ge1`$, with $`f(4)\le16`$ and $`f(5)\le22`$. Here $`f(k)`$ is the least minimum out-degree forcing $`k`$ vertex-disjoint directed cycles. These thresholds allow long cycles. This project controls cycle lengths near minimum order.

**Status:** Partial result.

**Lean status:** partial. [`BermondThomassenDigons.lean`](../../lean/Conjectures/BermondThomassenDigons.lean) proves the [main theorem](PROOF.md), its sharpness construction and the triangle-rescue range under their stated graph and parameter restrictions. It uses only the standard axioms. A separate [research module](https://github.com/1337isnot1337/solved-conjectures/blob/208d0bf9d53a0646fe021e3204fcd2ee4e784e59/research/bermond-thomassen-digons/ExtremalDigons.lean) gives both directions of the degree–order threshold for digons. See the [formalization scope](FORMALIZATION.md).

The exact minimum out-degree threshold gives a sharp digon-only conclusion when the order is near its minimum. A larger order range still gives the desired cycle packing using at most one directed triangle.

- [Proof](PROOF.md)
- [Exact degree–order digon threshold](DIGON-DEGREE-ORDER.md)
- [Tournament completion with a missing-pair matching charge](TOURNAMENT-COMPLETION.md)
- [Repairing completion arcs through a reservoir](BRIDGE-RESERVOIR.md)
- [Ordered completion and exact two-request repair](ORDERED-BRIDGE-REPAIR.md)
- [Private-gate suppression and independent-set expansion](PRIVATE-GATE-SUPPRESSION.md)
- [Strict sink-boundary condition](SINK-BOUNDARY.md)
- [Stable-return linkage criterion](STABLE-RETURN-LINKAGES.md)
- [Cycle-factor resilience](CYCLE-FACTOR-ROBUSTNESS.md)
- [Prescribed factor arcs](FACTOR-PINNING.md)
- [Deletion budgets and connectivity](DELETION-BUDGET.md)
- [Two-sided cuts](TWO-SIDED-CUT.md)
- [Paid private gates](PAID-GATES.md)
- [Arc-dominated boundaries](ARC-DOMINATED-BOUNDARY.md)
- [Multiple common predecessors](FOLDED-BOUNDARY.md)
- [Strict fractional packing bound](STRICT-FRACTIONAL.md)
- [Fractional repair costs](FRACTIONAL-REPAIR-COST.md)
- [Local fractional probability certificate](FRACTIONAL-LOCAL-CERTIFICATE.md)
- [Thin-support rounding](THIN-FRACTIONAL-ROUNDING.md)
- [Greedy deletion obstruction](GREEDY-DELETION-OBSTRUCTION.md)
- [Shared-port suppression](SHARED-PORT-SUPPRESSION.md)
- [Compatible repair pairs](COMPATIBLE-REPAIR-PAIRS.md)
- [Guarded repairs](GUARDED-REPAIRS.md)
- [Shared-port certificate complexity](SHARED-PORT-COMPLEXITY.md)
- [Rank-sensitive length-two repair cuts](LENGTH-TWO-REPAIR-FLOW.md)
- [Private-repair robustness complexity](PRIVATE-REPAIR-ROBUSTNESS-HARDNESS.md)
- [Independent-witness label hardness](INDEPENDENT-WITNESS-LABEL-HARDNESS.md)
- [Heterogeneous two-interface closure](HETEROGENEOUS-TWO-INTERFACE-CLOSURE.md)
- [Two-degree digon shell](TWO-DEGREE-DIGON-SHELL.md)
- [Exact joint-degree digon profile](JOINT-DEGREE-DIGON-PROFILE.md)
- [Matched hole covers](MATCHED-HOLE-COVER.md)
- [Component–block flow](COMPONENT-BLOCK-FLOW.md)
- [Tournament-remainder complexity](TOURNAMENT-REMAINDER-HARDNESS.md)
- [Digon-deletion domination](DIGON-DOMINATION.md)
- [Triangle-preserving completion](TRIANGLE-PRESERVING-CLOSURE.md)
- [Substitution closure](SUBSTITUTION-CLOSURE.md)
- [Packing-safe completion complexity](PACKING-SAFE-COMPLETION.md)
- [Cycle-packing profiles](CYCLE-PACKING-PROFILES.md)
- [Weighted-transversal substitution](WEIGHTED-TRANSVERSAL-SUBSTITUTION.md)
- [Weighted quotient avoidance](WEIGHTED-QUOTIENT-AVOIDANCE.md)
- [Pseudoforest rounding](PSEUDOFOREST-FRACTIONAL-ROUNDING.md)
- [Incidence treewidth two](INCIDENCE-TREEWIDTH-TWO.md)
- [Adaptive incidence packing](ADAPTIVE-INCIDENCE-PACKING.md)
- [Planar sparse incidence](PLANAR-SPARSE-INCIDENCE.md)
- [Closed-set contraction](CLOSED-SET-CONTRACTION.md)
- [Fractional return-path repair](FRACTIONAL-RETURN-PATH-REPAIR.md)
- [Paired conflict colors](PAIRED-CONFLICT-COLORS.md)
- [Balanced cycle blocks](BALANCED-CYCLE-BLOCKS.md)
- [Arbitrary quotient amplification](ARBITRARY-QUOTIENT-AMPLIFICATION.md)
- [Outgoing neighborhood types](OUTGOING-NEIGHBORHOOD-TYPES.md)
- [Promise recognition hardness](CYCLE-PROMISE-RECOGNITION-HARDNESS.md)
- [Arc rectangle amplification](ARC-RECTANGLE-AMPLIFICATION.md)
- [Feedback rectangles](FEEDBACK-RECTANGLES.md)
- [Minimal outgoing cores](MINIMAL-OUTGOING-CORES.md)
- [Local cycle-conflict transversals](LOCAL-CYCLE-CONFLICT-TRANSVERSALS.md)
- [Audit and prior art](AUDIT.md)

Direct written self-audit only; no independent mathematical review or priority claim. The main theorem is [proved in Lean](FORMALIZATION.md); the [degree–order extension](https://github.com/1337isnot1337/solved-conjectures/blob/208d0bf9d53a0646fe021e3204fcd2ee4e784e59/research/bermond-thomassen-digons/ENDPOINTS.md) has separate Lean sources on the research branch.
