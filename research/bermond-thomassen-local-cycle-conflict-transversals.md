# Local cycle-conflict transversals in a first counterexample

**Source update, 29 December 2026.** [Jiangdong Ai and Xiangjie Yi](https://arxiv.org/abs/2612.36586) report the degree threshold $`2k-1`$ for all $`k\ge10^{9000}`$, allowing cycles of any length. Their theorem leaves smaller values of $k$ to separate arguments.

**Status:** completed necessary conditions for a first counterexample to Bermond–Thomassen. Direct written self-audit only; no independent review, Lean formalization, or priority claim.

Let $`\mathcal H(D)`$ consist of the inclusion-minimal vertex sets that contain directed cycles. For any family of disjoint directed cycles $`\mathcal P`$, write $`W`$ for their union of vertices and let $`\mathcal H_W`$ consist of the sets in $`\mathcal H(D)`$ that meet $`W`$.

**Local transfer.** Suppose $`D`$ has minimum out-degree $`2k-1`$ or greater, $`\mathcal P`$ consists of $`b`$ disjoint cycles with $`1\le b<k`$, and some set $`Z`$ of at most $`2b`$ vertices hits $`\mathcal H_W`$. If the conjectured implication holds at target $`k-b`$, then $`D`$ packs $`k`$ disjoint directed cycles. This is also true without a global assumption at $`k-b`$ if the residual $`D-Z`$ is in an established hereditary or sufficient class at that target.

Indeed, $`D-Z`$ is nonempty because $`D`$ has at least $`2k`$ vertices, and its minimum out-degree is at least $`2k-1-|Z|\ge2(k-b)-1`$. Choose $`k-b`$ disjoint directed cycles there. Each contains a directed cycle on an inclusion-minimal vertex set of $`D`$: minimize among the subsets of its own vertex set that contain a cycle. Such a set avoids $`Z`$, so cannot meet $`W`$. Shrinking the selected cycles preserves their disjointness, and now they are disjoint from $`\mathcal P`$. Adjoin $`\mathcal P`$. It does not matter whether $`Z`$ intersects or even entirely deletes a reserved cycle, because the residual packing is used only to construct a packing in the original $`D`$.

**Consequence for a first failure.** In a graph failing the conjecture at the smallest possible target $`k`$, every nonempty family of $`b<k`$ disjoint directed cycles satisfies
```math
\tau(\mathcal H_W)\ge 2b+1 .
```
For a single minimal cycle set $`e`$, this entails more than $`|e|\ge3`$. Partition ground vertices of $`e`$ by their incidence patterns in the minimal-cycle family. A vertex appearing only in $`e`$ is private. If $`e`$ has at least one shared vertex, one representative of each distinct neighborhood among shared vertices hits every rival set that meets $`e`$, as well as $`e`$. If every vertex is private, any one vertex of $`e`$ hits the whole conflict family. Thus a first counterexample requires at least three distinct shared incidence classes on every minimal cycle. This rules out even one edge found by the local reduction in [incidence treewidth two](https://github.com/1337isnot1337/solved-conjectures/blob/58e7e35556d26b270f1fd86ad206cb23fdb7f79c/research/bermond-thomassen-incidence-treewidth-two.md), without requiring the overall incidence graph to be sparse.

## A projected separator formulation

Define $`\Gamma(J)`$ for a set of minimal cycles $`J`$ to be the union of their vertex sets, not the graph on cycle names. For any packing $`P\subseteq\mathcal H(D)`$, the local transfer needs only a transversal of its incidence neighborhood, namely all minimal sets meeting $`\Gamma(P)`$. One may cover that neighborhood using vertices outside $`\Gamma(P)`$ as well as inside it. Consequently a local separator is allowed to hit each competing minimal cycle at a different point, including points not on the reserved cycles. No hypothesis about how many out-neighbors an exterior vertex has in each reserved cycle is involved. The loss bound pertains only to the number of vertices in the transversal.

If a collection of candidate reserved packs is given with a discovered transversal of size at most twice its cardinality, the witness can be checked directly against a supplied minimal-cycle list. The statement does not claim one can list that family efficiently or that such a local transversal always exists. Classical induction after deleting a digon is the case in which both digon vertices are the transversal. The minimal-cycle shrinking argument is standard; the scoped contribution here is the local conflict-neighborhood transversal and the resulting stronger obstruction for arbitrary disjoint reserves. Targeted source searches did not verify a prior statement in the same form; priority remains uncertain.
