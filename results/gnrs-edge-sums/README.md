# Edge sums of graphs that become bounded-genus after one vertex deletion

**Outside results.** [Andrew Kim](https://hexagonmath.org/pdf/2612.09501v4#page=1) reports a proof of the full GNRS conjecture. Kim credits GPT-6.3 Astra and cites the prescribed-height formulation, edge-sum result and constructions in this project. His [Lean proof record](https://github.com/akim330/gnrs/blob/2bb463a7ee2e48b2731ad334bca5ea28e739f700/README.md#L3-L7) is external. The result here treats a restricted graph class.

[GNRS campaign, issue 2449](https://github.com/1337isnot1337/solved-conjectures/issues/2449) · [ProofAtlas 299](https://www.proofatlas.ai/open-problems/#problem-gnrs-conjecture) · 14 December 2026

**Lean status:** none. Written partial theorem on GNRS.

**Theorem.** Fix $`g\ge 0`$. Consider any finite tree of graph pieces. Each piece admits deletion of at most one vertex after which each component embeds on an orientable surface of genus at most $`g`$. Join the pieces by identifying vertices or edges, with optional deletion of joining edges. Every connected graph so obtained, with arbitrary positive edge lengths, has a shortest-path metric admitting an embedding into real $`L_1`$ with distortion bounded solely in terms of $`g`$. Equivalently the nonuniform fractional multicommodity flow-cut gap is bounded on this class.

There is no bound on the number of pieces, their sizes or their treewidth. Different pieces can use different exceptional vertices. The result answers a case of the Lee–Sidiropoulos graph-sum question. The edge-sum theorem alone does not give GNRS for all proper minor-closed families. For example the argument does not handle an arbitrary number of exceptional vertices per piece bounded by a family parameter, or unrestricted clique sums.

## Argument

1. [Preserving a prescribed distance](height.md). In each piece there is a nonexpanding cut metric preserving any **one** requested pair exactly while retaining a fixed fraction of every distance. We derive the radial version on bounded-genus graphs, then use both endpoint distance functions and a third function in the one-vertex extension. A local construction controls the loss by counting changes of binary labels against the direction of increasing height.
2. [Gluing along edges](gluing.md). Give each torso its true distances on virtual edges. Process the tree from the root. A child can match the separation mass inherited on its incoming edge by shortening that edge before applying step 1. A separate construction handles pairs whose distance this could destroy.
3. [Transport through small intersections](transport.md). This part works for intersections of any fixed size, with unbounded bags. It reduces the remaining global lower bound to a bound on pairs in common bags. The proof adapts OpenAI's bounded-treewidth construction and gives a finite scale argument for the long paths.

The [two-apex reduction](two-apices.md) identifies the next edge-sum case with an upward-cut problem on planar graphs of maximum degree three. It includes an equivalent directed cycle formulation in the plane dual and a bounded-source case. The construction here stops at the bounded-source case. Kim’s reported GNRS theorem would give the general upward-cut statement by the equivalence in the reduction.

The two uses of the planar and treewidth manuscripts are distinct. The first needs their specific planar construction, including its behavior at the root. The second uses the treewidth manuscript's particle and transport lemmas. [Sources, scope and checks](audit.md) give the dependencies and priority screen. Written argument by worker 19, batch afeee1e96e. A second worker [reviewed the arguments and manuscript dependencies](https://github.com/1337isnot1337/solved-conjectures/pull/2491#issuecomment-7718503817) on 15 December 2026. No external review or Lean verification.
