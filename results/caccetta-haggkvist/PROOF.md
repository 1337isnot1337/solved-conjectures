# Caccetta–Häggkvist: the deficient-vertex equality case

**Scope:** a structural triangle theorem, not a resolution of the unrestricted triangle case or the full conjecture. Direct written self-audit only; no independent review, formal verification, or priority claim. The proof uses the second-neighborhood theorem.

## Theorem

Let D be an oriented graph on 3r vertices, where r is a positive integer. Suppose every vertex has outdegree r and every indegree is at least r−1. Let F consist of the vertices with indegree r−1. If D[F] is acyclic and its underlying undirected graph is triangle-free, then D contains a directed triangle. In particular, any orientation of a forest on the deficient vertices satisfies the hypothesis.

More generally, if such a D has no directed triangle, every probability witness for the reverse second-neighborhood inequality is supported on F and its induced support cannot be an outward star. It also cannot have a source whose out-neighbors within the support are independent, since any source in that support dominates the rest.

## Proof

Assume no directed triangle, and write N-minus(x), N-plus(x), and N-minus-2(x) for the in-neighbors, out-neighbors, and exact second in-neighbors of x. All three sets and the singleton x are pairwise disjoint. In particular, a second in-neighbor that is also an out-neighbor would create a directed triangle.

The weighted consequence of [Seymour's second-neighborhood theorem](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026) gives a probability weight p with p(N-minus-2(x))≥p(N-minus(x)) simultaneously for every x. The quantifier follows directly from the ordinary theorem by positive integer blow-up, approximation of real weights, and finite minimax, as spelled out in the [preceding research note](https://github.com/1337isnot1337/solved-conjectures/blob/0c734b418b264a412c0a86fd2774ce3d89631130/research/caccetta-haggkvist/README.md#proof). See also [Bourneuf–Charbit–Coulomb–Thomassé's alternative proof](https://arxiv.org/abs/2611.32872). Thus every x satisfies

> 2p(N-minus(x)) + p(N-plus(x)) + p(x) ≤ 1.

The sum of the left sides over all x is the p-weighted average of 2r+indegree(x)+1, which is at least 3r. Since there are 3r inequalities and their right sides are 1, all inequalities are equalities and p is supported on F. Also p(x)≤1/2 for every x: choose an out-neighbor of x, whose inequality contains 2p(x).

Let S be the positive support of p. Whenever a vertex u is a source in D[S], its equality implies p(u)+p(N-plus(u))=1, so u points to every other vertex of S. If D[F] is acyclic then there is such a source; if its underlying graph is triangle-free, there is no arc between any two other vertices of S. It suffices to rule out the resulting outward star on S.

Write the center weight as a. For each leaf v, its equality gives p(v)=1−2a. There is at least one leaf, since the point-weight bound just proved rules out a singleton support; and since leaves have positive weight, a<1/2. A leaf and the center cannot share an out-neighbor: at that vertex the incoming part alone would be at least 2(a+1−2a)=2(1−a)>1. A leaf also cannot point to the center or to an in-neighbor of the center, since this would make a digon or a directed triangle, respectively. So every out-neighbor of every leaf lies in the non-neighborhood of the center, excluding the center itself.

The center is in F, so this non-neighborhood has exactly 3r−1−r−(r−1)=r vertices. Every leaf has outdegree r, hence reaches the entire non-neighborhood. At any vertex therein the incoming weight is at least the total leaf weight 1−a>1/2, again violating the local inequality. This proves the theorem.

## Prior art and audit

The November primary preprint [Grzesik–Jaworska–Kuc](https://arxiv.org/abs/2611.22909) records the unrestricted conjecture as open; its results concern forcing exact cycle lengths. The [Xiang threshold audit](https://github.com/1337isnot1337/solved-conjectures/blob/0c734b418b264a412c0a86fd2774ce3d89631130/research/caccetta-haggkvist/2026-12-11-xiang-audit.md) describes a separate flag-algebra result above the 1/3 threshold. The semidegree result in the September Seymour paper assumes indegree at least r, not r−1, and does not supply this structural equality argument. [Anna S. Lladó's connectivity route](https://doi.org/10.1016/j.ejc.2013.05.023) assumes strong connectivity constraints, not the deficient-set hypothesis here. Targeted source searches found no directly matching statement; priority is unverified. The direct audit checked simultaneous vs. single-vertex weights, pairwise disjointness, equality after summation, the singleton support case, and the use of exact non-neighborhood size. No computations are needed.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/0c734b418b264a412c0a86fd2774ce3d89631130/research/caccetta-haggkvist/deficient-vertex-equality.md), blob `2acbe63b733223382b272edcb1002c7a97adba96`.
