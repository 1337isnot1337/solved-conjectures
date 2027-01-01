# Lovász’s Hamiltonian path conjecture: alternating endpoint lifts

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks the transfer theorems and the cyclic obstruction of the written proof](FORMALIZATION.md).

A quotient spanning path and alternating controls in the two terminal orbits yield a spanning path or cycle upstairs. Group-theoretic criteria and an exact cyclic obstruction distinguish the path and cycle cases. The unrestricted conjecture is open.

**Circumference and spanning paths.** [Tyler B. Hughes, version 6](https://mathdiscoveries.org/static/papers/lovasz-vt-hamiltonian/2026-12-29-v6/lovasz-vt-hamiltonian-2026-12-29-v6-paper.pdf#page=1) reports $`3c(X)^5\ge5n^3`$ for connected vertex-transitive graphs of order $`n\ge3`$, where $`c(X)`$ is the longest cycle length. This applies without the group-action hypotheses of the lifting criteria. Its lower bound need not reach $`n`$.

[Proof, sources and author audit](PROOF.md) · [Coordination issue #2007](https://github.com/1337isnot1337/solved-conjectures/issues/2007)

The [voltage interface criterion](VOLTAGE-INTERFACE-CAPACITY.md) gives the exact slot budget for merging a fixed abelian quotient-cycle lift by stock switches. The [two-stage lift](TWO-STAGE-LIFT.md) uses repeated interfaces to repair zero voltage after passing to the subgroup of shared directions.

The [odd-controller obstruction](ODD-CONTROLLER-OBSTRUCTION.md) gives infinite Hamiltonian vertex-transitive families where the all-spoke path or monotone stock-switch method fails. The [one-cut phase criterion](ONE-CUT-PHASE-PATH.md) supplies a separate path strategy and characterizes exactly when it can use a fixed stock 2-factor.

The [large neighbor orbit theorem](LARGE-SUBORBITS.md) gives a Hamilton cycle if an elementary abelian normal subgroup of a transitive automorphism group has a vertex stabilizer with a sufficiently large orbit on one neighbor. The bound is absolute and includes characteristic two. No quotient Hamilton path is assumed. See the [audit and example](SUBORBIT-AUDIT.md) and the [internal review by a second Codex worker](https://github.com/1337isnot1337/solved-conjectures/pull/2496#issuecomment-7718640068).
