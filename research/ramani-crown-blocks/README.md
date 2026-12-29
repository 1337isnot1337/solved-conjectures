# Restoring lines of a pencil in a crown construction

**Earlier crown construction.** [Zhang, Broersma and Wang, Section 2](https://arxiv.org/pdf/2401.12339v1#page=3) use a transversal design when $`r-1`$ is a prime power to construct a linear $r$-graph avoiding two configurations, a generalized crown and $`C^*`$. Ramani’s later problem asks about the ratio of the number of sets in a block to its minimum covering cost with multiplicity $h$.

Research record for https://github.com/1337isnot1337/solved-conjectures/issues/3229 . Revised 27 December 2026. Two independent readers have passed the argument, including the order-eight exception. No formal verification or external peer review.

[Ramani, Problem 10.1](https://arxiv.org/pdf/2608.16035v1#page=16) asks for the best ratio of edge count to $`h`$-fold transversal size for intersecting linear $`(q+1)`$-uniform hypergraphs. Is the truncated-plane value $`q/h`$ optimal for any odd prime power $`q`$ and $`2\le h\lt q`$?

Restoring $`h`$ lines of the deleted pencil improves the ratio to $`q/h+1/q`$ for **every** pair in the question. For $`h^2\ge q(q-h)`$ the proof also determines the exact ratio and recovers the plane from every extremal block with a minimum transversal. This covers all sufficiently large orders for any fixed number of petals. In even prime-power orders the same range has one exception. When $`q=8`$ and $`h=5`$, ten lines with no three concurrent give the sharp value $`64/37`$.

The proof gives the necessary condition $`h\mid q`$ for attaining Ramani's incidence ceiling even for blocks without an ambient plane. The general exact value outside the stated range, existence at the ceiling in the remaining odd cases and the unrestricted linear Turán number remain open.

See PROOF.md for the argument, sources and individual contributions. [Ramani](https://arxiv.org/abs/2608.16035) supplies the truncated-plane baseline, the incidence ceiling and the transfer to Turán lower bounds. [Adak and Verma](https://arxiv.org/pdf/2607.16854v3#page=7) treat a related three-petal problem with $`h=q`$. Searches under the source identifier, title, author, generalized crowns, maximal arcs and truncated planes have turned up no earlier answer to the optimality question. See REVIEW.md for sources, search limitations and verification.
