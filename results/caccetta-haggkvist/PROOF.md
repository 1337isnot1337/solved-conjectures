# Caccetta–Häggkvist: the deficient-vertex equality case

**Scope:** a structural triangle theorem, not a resolution of the unrestricted triangle case or the full conjecture. Direct written self-audit only; no independent review, formal verification, or priority claim. The proof uses the second-neighborhood theorem.

## Theorem

Let D be an oriented graph on 3r vertices, where r is a positive integer. Suppose every vertex has outdegree r and every indegree is at least r−1. Let F consist of the vertices with indegree r−1. If D[F] is acyclic, then D contains a directed triangle. No undirected triangle restriction is needed.

More generally, if such a D has no directed triangle, every probability witness for the reverse second-neighborhood inequality is supported on F. Its support induces a digraph with positive minimum indegree, and no vertex of D dominates the support, where domination means that all support vertices lie in its closed out-neighborhood.

## Proof

Assume no directed triangle, and write N-minus(x), N-plus(x), and N-minus-2(x) for the in-neighbors, out-neighbors, and exact second in-neighbors of x. All three sets and the singleton x are pairwise disjoint. In particular, a second in-neighbor that is also an out-neighbor would create a directed triangle.

The weighted consequence of [Seymour's second-neighborhood theorem](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026) gives a probability weight p with p(N-minus-2(x))≥p(N-minus(x)) simultaneously for every x. The quantifier follows directly from the ordinary theorem by positive integer blow-up, approximation of real weights, and finite minimax, as spelled out in the [preceding research note](https://github.com/1337isnot1337/solved-conjectures/blob/09f92c59926f6b5aa7658db8f54e4441cd1709c2/research/caccetta-haggkvist/README.md#proof). See also [Bourneuf–Charbit–Coulomb–Thomassé's alternative proof](https://arxiv.org/abs/2611.32872). Thus every x satisfies

> 2p(N-minus(x)) + p(N-plus(x)) + p(x) ≤ 1.

The sum of the left sides over all x is the p-weighted average of 2r+indegree(x)+1, which is at least 3r. Since there are 3r inequalities and their right sides are 1, all inequalities are equalities and p is supported on F. Also p(x)≤1/2 for every x: choose an out-neighbor of x, whose inequality contains 2p(x).

Let S be the positive support of p. Suppose a vertex u dominates S. Set U to be all vertices except u and its in-neighbors. In an oriented graph, all out-neighbors of u belong to U. Each support vertex other than u is an out-neighbor of u, so its outgoing arcs also end in U: an arc to u would be a digon, and an arc to an in-neighbor of u would complete a directed triangle. Accordingly every unit of p-weighted outgoing degree falls in U. Summing the local inequality over U, its incoming terms already contribute 2r, and the singleton terms contribute p(U)=1−p(u)≥1/2. But U has at most 3r−1−(r−1)=2r vertices. This contradicts the sum of the right sides.

If a vertex u is a source of D[S], its local equality reduces to p(u)+p(N-plus(u))=1. So it dominates S, which was just ruled out. Thus D[S] has no source, and must contain a directed cycle. Since S is a subset of F, acyclicity of D[F] gives the desired contradiction.

## Prior art and audit

The November primary preprint [Grzesik–Jaworska–Kuc](https://arxiv.org/abs/2611.22909) records the unrestricted conjecture as open; its results concern forcing exact cycle lengths. The [Xiang threshold audit](https://github.com/1337isnot1337/solved-conjectures/blob/09f92c59926f6b5aa7658db8f54e4441cd1709c2/research/caccetta-haggkvist/2026-12-11-xiang-audit.md) describes a separate flag-algebra result above the 1/3 threshold. The semidegree result in the September Seymour paper assumes indegree at least r, not r−1, and does not supply this structural equality argument. [Anna S. Lladó's connectivity route](https://doi.org/10.1016/j.ejc.2013.05.023) assumes strong connectivity constraints, not the deficient-set hypothesis here. Targeted source searches found no directly matching statement; priority is unverified. The direct audit checked simultaneous vs. single-vertex weights, pairwise disjointness, equality after summation, the singleton support case, and the double-count of weighted outgoing degree into a set of size at most 2r. No computations are needed.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/09f92c59926f6b5aa7658db8f54e4441cd1709c2/research/caccetta-haggkvist/deficient-vertex-equality.md), blob `4ee1444eebb3f6a5105d545c7634e28036cfd8cc`.
