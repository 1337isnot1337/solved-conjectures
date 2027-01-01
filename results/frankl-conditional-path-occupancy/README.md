# Frankl’s conjecture: conditional occupancy along induced paths

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks the repeated-layer strip theorem](FORMALIZATION.md). The [separate path proofs](https://github.com/1337isnot1337/solved-conjectures/blob/19cd50c37ece52c412f1e9433ed1701d2fc1e1e1/research/frankl-conditional-path-occupancy/PathFibres.lean#L189-L208) on the research branch cover the half and 16/37 bounds. The balanced refinement and explicit margins are outside the strip module. No independent review or priority claim.

For induced paths with internal degree two, a specified adjacent pair is rare in every exterior trace. A longer path gives a strict bound of 16/37, and weighted occupancy has a uniform interior limit. A separate bridge theorem treats every bipartite Cartesian cross-section and supplies a fixed rare edge for all feasible boundary conditions. Existing low-degree results already give unconditioned existence. No unrestricted resolution.

**Credit for the separate counterexample.** [Nelson Daniel Spence](https://github.com/Fieldnote-Echo/frankl-conjecture-audit/blob/e86880271babdeab1eae75e467431d94b08d6145/frankl-conjecture-audit.tex#L113-L209) gave the five-row obstruction to the heavy-column argument in June 2026. The [auxiliary note](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/frankl-conditional-path-occupancy/HEAVY-COLUMN-COUNTEREXAMPLE.md) lists the same rows in a different order. The obstruction concerns a matrix criterion used in a proposed proof of Frankl’s conjecture.

[Proof and audit](PROOF.md) · [Arbitrary repeated interfaces and effective margin](LAYER-INTERFACES.md) · [Cartesian strips](CARTESIAN-STRIPS.md) · [Balanced-strip refinement](BALANCED-STRIPS.md) · [Counterexample to the heavy-column step of a claimed proof](HEAVY-COLUMN-COUNTEREXAMPLE.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/530)
