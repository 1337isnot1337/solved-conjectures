# Caccetta–Häggkvist: the deficient-vertex equality case

**Scope:** a structural triangle theorem, not a resolution of the unrestricted triangle case or the full conjecture. Direct written self-audit only; no independent review or priority claim. The theorem is [formalized in Lean](FORMALIZATION.md) conditional on the second-neighborhood theorem. The proof uses the second-neighborhood theorem.

## Theorem

Let D be an oriented graph on 3r vertices, where r is a positive integer. Suppose every vertex has outdegree r and every indegree is at least r−1. Let F consist of the vertices with indegree r−1. If D[F] is acyclic, then D contains a directed triangle. No undirected triangle restriction is needed.

More generally, if such a D has no directed triangle, every probability witness for the reverse second-neighborhood inequality is supported on F. Its support induces a digraph with positive minimum indegree, and no vertex of D dominates the support, where domination means that all support vertices lie in its closed out-neighborhood.

## Proof

Assume no directed triangle, and write N-minus(x), N-plus(x), and N-minus-2(x) for the in-neighbors, out-neighbors, and exact second in-neighbors of x. All three sets and the singleton x are pairwise disjoint. In particular, a second in-neighbor that is also an out-neighbor would create a directed triangle.

The weighted consequence of [Seymour's second-neighborhood theorem](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026) gives a probability weight p with p(N-minus-2(x))≥p(N-minus(x)) simultaneously for every x. The quantifier follows directly from the ordinary theorem by positive integer blow-up, approximation of real weights, and finite minimax, as spelled out in the [preceding research note](https://github.com/1337isnot1337/solved-conjectures/blob/ee2e13a5b40e89dd588dcbd886f43eb6a90f6a84/research/caccetta-haggkvist/README.md#proof). See also [Bourneuf–Charbit–Coulomb–Thomassé's alternative proof](https://arxiv.org/abs/2611.32872). Thus every x satisfies

> 2p(N-minus(x)) + p(N-plus(x)) + p(x) ≤ 1.

The sum of the left sides over all x is the p-weighted average of 2r+indegree(x)+1, which is at least 3r. Since there are 3r inequalities and their right sides are 1, all inequalities are equalities and p is supported on F. Also p(x)≤1/2 for every x: choose an out-neighbor of x, whose inequality contains 2p(x).

Let S be the positive support of p. Suppose a vertex u dominates S. Set U to be all vertices except u and its in-neighbors. In an oriented graph, all out-neighbors of u belong to U. Each support vertex other than u is an out-neighbor of u, so its outgoing arcs also end in U: an arc to u would be a digon, and an arc to an in-neighbor of u would complete a directed triangle. Accordingly every unit of p-weighted outgoing degree falls in U. Summing the local inequality over U, its incoming terms already contribute 2r, and the singleton terms contribute p(U)=1−p(u)≥1/2. But U has at most 3r−1−(r−1)=2r vertices. This contradicts the sum of the right sides.

If a vertex u is a source of D[S], its local equality reduces to p(u)+p(N-plus(u))=1. So it dominates S, which was just ruled out. Thus D[S] has no source, and must contain a directed cycle. Since S is a subset of F, acyclicity of D[F] gives the desired contradiction.

## Extension beyond out-regular graphs

Let D be an oriented graph of order n and positive minimum outdegree. Suppose 2·outdegree(v)+indegree(v)≥n−1 at every vertex. Let F consist of the vertices attaining equality. Assume D[F] is acyclic and, on each arc between vertices of F, the outdegree of the tail is at most the outdegree of the head. Then D contains a directed triangle.

Indeed, assume no triangle and repeat the same weighted argument. The local inequalities are again equalities, and their sum again forces the support S to lie in F. Start at a vertex of S of minimum outdegree in S and follow incoming arcs of D[S] backwards until a source u is reached. Acyclicity guarantees termination. The monotonicity hypothesis means each predecessor has outdegree no greater than the vertex reached from it, so u has minimum outdegree in S; write it as d. Its local equality shows that u dominates S. As above all support out-neighbors belong to U, the vertices other than u and its in-neighbors. Because u is in F, U has size exactly 2d. Yet the sum of incoming terms on U is twice the p-weighted average outdegree on S, at least 2d, and p(U)=1−p(u)>0. This contradicts the local inequalities. For the outregular theorem all degree comparisons on F hold automatically.

## Prior art and audit

The November primary preprint [Grzesik–Jaworska–Kuc](https://arxiv.org/abs/2611.22909) records the unrestricted conjecture as open; its results concern forcing exact cycle lengths. The [Xiang threshold audit](https://github.com/1337isnot1337/solved-conjectures/blob/ee2e13a5b40e89dd588dcbd886f43eb6a90f6a84/research/caccetta-haggkvist/2026-12-11-xiang-audit.md) describes a separate flag-algebra result above the 1/3 threshold. The semidegree result in the September Seymour paper assumes indegree at least r, not r−1, and does not supply this structural equality argument. [Anna S. Lladó's connectivity route](https://doi.org/10.1016/j.ejc.2013.05.023) assumes strong connectivity constraints, not the deficient-set hypothesis here. Targeted source searches found no directly matching statement; priority is unverified. The direct audit checked simultaneous vs. single-vertex weights, pairwise disjointness, equality after summation, the singleton support case, and the double-count of weighted outgoing degree into a set of size at most 2r. No computations are needed.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/ee2e13a5b40e89dd588dcbd886f43eb6a90f6a84/research/caccetta-haggkvist/deficient-vertex-equality.md), blob `de04768efc839e6ab43ddf282650930d62431bdf`.
