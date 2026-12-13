# Exact phase completion for disjoint BEC palette cycles

**Status:** Structural partial for prescribed BEC palettes. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution, or priority claim.

Here is a constructive positive counterpart to the [disjoint-triangle hardness result](https://github.com/1337isnot1337/solved-conjectures/blob/eef33593f8bffa95fd1e3d6157c706b2b748bd71/research/bec-palette-feasibility-triangle-hardness.md). Work in $`Q=\mathbb Z/4\mathbb Z`$; all constraints below are on oriented differences of vertex labels. Compress the internally disjoint paths first by summing their edge lists, and suppose each compressed list is Q, a parity coset, or Q with exactly one residue removed. Call the graph of the last kind of edges F and assume that F is simple and has maximum degree at most two. Orient each cycle of F consistently, negating the missing residue if reversing a list.

The decision problem is exactly a system of parity equations together with one signed not-all-equal clause per cycle satisfying the two tests below. In particular, if the affine equations are consistent and each affine component meets at most two positions among the clause-bearing cycles, the palettes can always be completed. This holds for even as well as odd cycles, and for arbitrary missing residues.

## Exact cycle test

Fix compatible coarse vertex parities. For a nonlinear edge with missing residue m, call it active if its endpoint parity difference equals m modulo two. If inactive it accepts both differences of the chosen parity; if active it forces the unique difference $`m+2`$ modulo four. Active edges in a path component can be filled successively from either label of the appropriate starting parity. The same holds for a cycle with at least one inactive edge, because the active edges then form paths and inactive edges impose no further restriction within the chosen parities. A wholly active cycle can be filled if and only if the sum of its forced differences is zero modulo four, by telescoping and successive propagation.

For a cycle with successive missing residues $`m_1,\dots,m_k`$ the two tests for a clause are:

1. The sum of the $`m_i`$ is even. Otherwise no choice of coarse states activates the whole cycle.
2. The sum of $`m_i+2`$ is nonzero modulo four. Otherwise even a wholly active cycle can be filled.

For a cycle that passes both tests, put a reference bit zero at its first vertex, and at each subsequent vertex put the sum modulo two of the preceding missing residues. The first test makes these reference bits consistent around the cycle. All cycle edges are active exactly when the coarse parity minus the reference bit is constant on the cycle. Therefore that list of corrected vertex bits must not be all equal.

Parity-coset edges form an independent system of binary difference equations. A traversal of their graph either detects inconsistency or writes the parity at each vertex as its component's free bit plus a fixed offset. After substituting in each cycle clause and combining fixed offsets, the clauses have signed literals in the free bits, with repeated variables allowed at different positions. This representation and the lift from any satisfying assignment are exact. Full-list edges impose no constraint, and the original subdivided paths can be filled separately from their endpoint labels.

## Two positions per affine component

The stated incidence bound means each free bit has at most two literal occurrences in this formula. Every cycle clause has at least three positions. The following pairing proof also works for arbitrary signs and repeat occurrences.

Use one vertex per literal occurrence, with its unknown bit representing its **literal value**. For each free variable with two occurrences join its vertices by an edge that requires their bits to have the difference dictated by their signs. Select one pair of positions per clause and add an edge requiring opposite bits at that pair. The two edge types are matchings, so their union, as a multigraph, has maximum degree two. Paths always admit assignments. A cycle is inconsistent exactly when its required differences sum to one modulo two.

For each inconsistent cycle, choose one clause edge $`ab`$ on the cycle and an unused third position c of that clause. Since c is not on that clause's selected edge, its total degree is at most one; it is not on any cycle. Replace $`ab`$ by $`ac`$. Deleting the old edge opens the inconsistent cycle into a path. Adding the new edge links an endpoint to another path or isolated vertex, so creates no cycle. Parallel edges pose no exception: deleting one edge from a two-edge cycle leaves a path of length one. Each replacement eliminates one inconsistent cycle and cannot create another. Propagate bits through the resulting graph. Every original clause has a selected opposite pair, and every pair of occurrences of the same variable has the correct signed relation. This completes the palette via the exact cycle test. The replacement can be performed in linear time on the compressed input: list the original inconsistent cycles once, do the local replacements (they do not touch any other remaining cycles), then traverse again.

## Nontrivial even-cycle case and scope

For an oriented square take successive missing residues 2, 0, 0, 0. Every edge would activate when all four vertex parities agree, but the forced differences sum to 2 modulo four. The square produces a genuine four-position clause despite being bipartite. A nonconstant phase choice lifts. This does not contradict the previous bipartite-support result, which has missing residue zero on every edge.

Each single-residue omission is realizable by translating one of the two half-lists for the omitted-zero path, while each parity coset is a product of three half-list parity cosets. The [exact-threshold type-board realization](https://github.com/1337isnot1337/solved-conjectures/blob/eef33593f8bffa95fd1e3d6157c706b2b748bd71/research/bec-palette-feasibility-triangle-hardness.md#realization-at-the-exact-bec-degree-product) uses a separate piece for each flexible incidence. For higher flexible valence use an even rigid cycle of at least that length, instead of length four; padding still gives the four equal type sizes. The per-original-piece degree estimates are unchanged. Within that clustered construction, or when the palette bridge hypotheses are separately verified, a completed phase assignment supplies a packing. This does not claim a characterization of unrestricted BEC packing.

## Audit and attribution

The audit checked the orientation of missing residues, both closure tests, repeated positions and signed offsets, the two-edge alternating-cycle case, and the distinction between bipartite support and gain consistency. [Porschen, Randerath and Speckenmeyer](https://link.springer.com/book/10.1007/b95238) previously gave linear-time algorithms for two-occurrence not-all-equal satisfiability; the pairing argument is included to make this restricted lifting proof self-contained, not as a priority claim for the Boolean result. [Darmann, Döcker and Dorn v4](https://arxiv.org/abs/2412.03395v4) give stronger bounded-occurrence hardness in the underlying Boolean problem. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) address packing itself in different asymptotic or bounded-degree regimes. No independent review or new unrestricted BEC conclusion.
