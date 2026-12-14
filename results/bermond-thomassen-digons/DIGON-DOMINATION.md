# A domination obstruction with credit for Gallai–Edmonds barrier vertices

**Status:** scoped sufficient criteria for a tournament remainder after maximum digon deletion, and consequently for Bermond–Thomassen at the conjectured out-degree floor. Direct written self-audit only; no independent review, formalization, priority claim, or full resolution.

For a digraph $`D`$, write $`J`$ for the digon graph, $`X,A,Z`$ for its [Gallai–Edmonds decomposition](https://epub.ub.uni-muenchen.de/8429/1/8429.pdf), and $`\mathcal C`$ for the components of $`J[X]`$. Here $`X`$ consists of vertices that some maximum matching leaves uncovered, $`A=N_J(X)\setminus X`$, and $`Z`$ contains the rest. For a subfamily $`I\subseteq\mathcal C`$, let $`X_I`$ be its union, $`N_A(I)`$ its adjacent barrier vertices by digon edges, and $`r(I)=|I|-|N_A(I)|`$. Let $`Q^\times`$ be the graph on $`X`$ of missing pairs between distinct components of $`J[X]`$. A missing pair means that neither arc direction occurs.

**Theorem.** If no maximum digon matching leaves a tournament, some nonempty $`I\subseteq\mathcal C`$ has $`r(I)\ge2`$ and $`Q^\times[X_I]`$ has a total dominating set of size at most $`2(r(I)-1)`$. Total domination requires every vertex, including each vertex in the set, to have a neighbor in that set. Moreover the set can be chosen to induce a union of stars with at least two vertices each, with exactly $`r(I)-1`$ leaves (distinguishing one leaf in a two-vertex star), on distinct components of $`I`$.

### Exact independent-transversal reduction

Gallai–Edmonds says the components in $`\mathcal C`$ are factor-critical, $`Z`$ has a perfect matching, and any maximum matching assigns every $`a\in A`$ to a different adjacent component. The assigned component is covered entirely; each unassigned component can retain any one specified vertex. This holds in reverse for any barrier assignment and any prescribed survivors on the unassigned components, by factor-criticality.

Build an auxiliary graph with one vertex class for each component. Its class contains an actual choice for each vertex of the component and one token choice for each adjacent $`a\in A`$. Edges between actual choices are just $`Q^\times`$. For each $`a`$, make all of its tokens a clique. There are no other edges. A maximum digon matching that leaves a tournament gives an independent transversal of these classes.

Conversely, given an independent transversal, take its token assignments as a partial matching from $`A`$ to components. No $`a`$ is used twice. There is some matching saturating $`A`$ by Gallai–Edmonds. Thus whenever the partial matching leaves a barrier vertex unmatched there is an augmenting path from an unmatched barrier vertex to an unmatched component. One way to see this is to start from an unmatched barrier vertex in the symmetric difference with the saturating matching; the other endpoint must be a component not matched by the partial matching. Flipping such paths enlarges the matching while preserving the set of previously matched components. The newly matched components lose their actual survivor choices. All other actual choices stay fixed, so remain independent in $`Q^\times`$. Iterate until the assignment saturates $`A`$; factor-criticality realizes it by a maximum matching. No digon survives that matching by maximality, and independence of the surviving choices excludes all missing pairs. This proves the equivalence.

### Extracting the projected obstruction

Apply the nonalgorithmic domination theorem and its constellation form in [Graf–Haxell, Theorem 2 and Definition 3](https://arxiv.org/html/1811.02687#S1). With no independent transversal, a nonempty subfamily $`I`$ has its induced auxiliary graph totally dominated by an induced constellation, a union of nontrivial stars with exactly $`|I|-1`$ leaves, each in a different class. Each token type $`a\in N_A(I)`$ is an isolated clique in that induced graph, where isolated refers to no edges from that clique to other token types or to actual choices. Its vertices must be dominated by tokens of its own type. At least two of its tokens must therefore lie in the constellation. At most two can lie there, because three would induce a triangle rather than a union of stars. The chosen two induce one sole edge, with exactly one of them counted as a leaf. After removing the $`|N_A(I)|`$ isolated token edges, the constellation on actual vertices still dominates the whole $`Q^\times[X_I]`$; it has exactly $`r(I)-1`$ leaves, and at most $`2(r(I)-1)`$ vertices. Because $`X_I`$ is nonempty, it must have at least one star and $`r(I)\ge2`$.

Missing pairs internal to a factor-critical component are irrelevant, as at most one vertex of that component survives. The conclusion is a necessary obstruction to the certificate, not sufficient to rule it out. Neither the nonalgorithmic dominance theorem nor this deduction is an algorithm for finding a transversal at its exact hypothesis.

### A polynomial sufficient test via a capacity surplus

Let $`d=\Delta(Q^\times)`$. If $`d=0`$, any maximum digon matching works. Otherwise failure implies
```math
|X_I|\le 2d(r(I)-1)
```
for some nonempty $`I`$, since each vertex in the dominating set has at most $`d`$ neighbors. Equivalently,
```math
\sum_{C\in I}(2d-|C|)-2d|N_A(I)|\ge 2d .
```
Build a bipartite flow where each component $`C`$ offers $`\max(0,2d-|C|)`$ units and each $`a\in A`$ can absorb $`2d`$ units, with an edge only for digon adjacency. Source-to-component arcs have capacity equal to the offer; component-to-barrier arcs have capacity above total offers; barrier-to-sink arcs have capacity $`2d`$. Maximum flow leaves a deficit equal to the maximum over $`I`$ of total offers in $`I`$ minus $`2d|N_A(I)|`$, by min cut. In the maximization a component with $`2d-|C|\le0`$ can be omitted without decreasing the objective, both with and without truncation. Thus if the unsent supply is at most $`2d-1`$, the obstruction is impossible and a tournament remainder exists. The computation tests a sufficient hypothesis; it does not by itself construct a digon matching that leaves a tournament. It allows small components, provided nearby barrier capacity absorbs enough of their shortfall.

The additive cutoff $`2d-1`$ cannot be raised uniformly for this scalar test. For any positive odd $`d`$, take two disjoint bidirected cliques of size $`d`$, with no arcs between them. Every maximum matching leaves one survivor per clique, and those two vertices are nonadjacent. Here $`A`$ is empty, $`Q^\times=K_{d,d}`$, and exactly $`2d`$ units cannot be sent. The sharpness example concerns the certificate alone and does not impose the Bermond–Thomassen degree floor.

For any input at minimum out-degree $`2k-1`$, if the test gives a tournament remainder and fewer than $`k`$ digons are selected, delete the selected digons and apply the [tournament theorem](https://doi.org/10.1002/jgt.21740) with the residual target $`k-\nu(J)`$. Adding back the digons completes the packing. Otherwise no such conclusion is drawn.

### Attribution and audit

The matching decomposition, Gallai–Edmonds, and the domination and constellation statements, Haxell/Graf–Haxell, are classical inputs. The additional deduction is the subtraction of one leaf and two vertices per adjacent barrier label, and the flow-computable sufficient condition in this digon model. A targeted primary-source search checked the standard independent-transversal and matching literature without verifying a prior identical projected criterion; priority remains uncertain. Checked the necessity of total (not closed) domination, the disjoint token types and their exact two-vertex contribution, and the alternating-path argument keeping all previously assigned components matched.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8d09520e23bcc9d80953f4192fe64fac388e1bfe/research/bermond-thomassen-digon-domination.md), blob `0006526961feaa6effd091e38a108271c534043d`.
