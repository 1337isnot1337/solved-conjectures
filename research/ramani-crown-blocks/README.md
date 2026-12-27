# Restoring lines of a pencil in a crown construction

Research candidate for https://github.com/1337isnot1337/solved-conjectures/issues/3229 . Written proof under independent review, 27 December 2026. No formal verification or external peer review.

[Ramani, Problem 10.1](https://arxiv.org/pdf/2608.16035v1#page=16) asks about the best ratio of edge count to $`h`$-fold transversal size for intersecting linear $`(q+1)`$-uniform hypergraphs. One explicit question is whether the value $`q/h`$ from a truncated plane is optimal in any odd prime-power order with $`2\le h\lt q`$.

The candidate answers this question in the negative throughout that range. Restoring $`h`$ lines improves the ratio to $`q/h+1/q`$. For $`q\ge(q-h)(q-h+2)`$ a degree count gives the matching upper bound. In that range the argument also recovers the projective plane from every extremal block and minimum transversal. It applies to all sufficiently large projective orders for each fixed number $`k\ge4`$ of petals.

The proof also gives the necessary condition $`h\mid q`$ to attain Ramani's incidence ceiling. The general exact value outside the stated range, existence at the ceiling in the remaining odd cases and the unrestricted linear Turán number remain open.

The argument and its sources are in PROOF.md. I checked the version of [Blocking Amalgamations, Maximal Arcs, and Generalized Crowns](https://arxiv.org/abs/2608.16035) submitted 17 August 2026. The paper supplies the truncated-plane baseline, the incidence ceiling and the transfer to Turán lower bounds. [Adak and Verma](https://arxiv.org/pdf/2607.16854v3#page=7) treat a related three-petal problem with $`h=q`$. Searches under the source identifier, title, author, generalized crowns, maximal arcs and truncated planes have turned up no earlier answer to the optimality question. More detailed prior-resolution checks are in progress.
