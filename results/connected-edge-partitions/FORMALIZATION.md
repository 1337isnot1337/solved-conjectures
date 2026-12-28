# Lean formalization: connected edge partitions

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3728) with Claude Opus 5.6.

The theorem of [PROOF.md](PROOF.md) is proved in Lean 4 with Mathlib, without hypotheses other than the bound on $`s`$. The fact that the Ellingham–Horton graph has no Hamiltonian cycle is also proved, by a computation that the Lean kernel checks.

## Main statements

The [main module](../../lean/Conjectures/ConnectedEdgePartitions.lean) contains the following theorems in the namespace `ConnectedEdgePartitions`.

- `exists_cubic_graph_without_partition`: for every $`s\ge53868`$ there is a finite simple graph that is cubic, 3-connected and 3-edge-connected, has exactly $`267s`$ edges and has no $`s`$-partition.
- `conjecture_false`: for every $`s\ge53868`$ it is false that every finite 3-edge-connected graph has an $`s`$-partition. `conjecture_false_all` is the negation of the conjecture as quoted, with the quantifier over all positive $`s`$ inside.
- `exists_cubic_graph_without_exact_partition`: the same graphs also have no partition into connected subgraphs with exactly $`s`$ edges each, although $`s`$ divides the number of edges.
- `hasSPartition_of_connected`: a connected graph with between $`1`$ and $`s`$ edges has an $`s`$-partition, as a check of the definition.
- `IsSPartition.exact`: if $`s\ge1`$ and a finite graph has $`ms`$ edges, then every $`s`$-partition of it has exactly $`m`$ parts, each with exactly $`s`$ edges.

**Lean excerpt**

```lean
theorem exists_cubic_graph_without_partition (s : ℕ) (hs : 53868 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ IsVertexConnected 3 G ∧ G.IsEdgeConnected 3 ∧
        G.edgeSet.ncard = 267 * s ∧ ¬ HasSPartition G s
```

## Definitions

- `HasSPartition G s` says that for some $`k`$ there are connected subgraphs $`P_0,\dots,P_{k-1}`$ of $`G`$ with pairwise disjoint edge sets that cover all edges. All but the last have exactly $`s`$ edges, and the last has between $`1`$ and $`s`$ edges. Subgraphs and their connectedness are those of Mathlib. The value $`k=0`$ is possible only for a graph without edges.
- `IsVertexConnected k G` says that $`G`$ has more than $`k`$ vertices and stays connected when fewer than $`k`$ vertices are removed.
- `IsEdgeConnected` and `IsRegularOfDegree` are Mathlib's definitions.

## Steps of the proof

- [Horton.lean](../../lean/Conjectures/ConnectedEdgePartitions/Horton.lean) treats the Ellingham–Horton graph. `no_hamiltonian` says that no set of edges has exactly two edges at each vertex other than one fixed vertex and at least one edge in every cut. The 54 vertices are divided into three pieces, and four decision trees, two for the first piece and one for each of the others, are checked with `decide +kernel`. The connection with Mathlib's `IsHamiltonian` is not stated, because the proof does not need it.
- [Skeleton.lean](../../lean/Conjectures/ConnectedEdgePartitions/Skeleton.lean) contains the cubic bipartite graph with 268 vertices as a table. `three_crossing` proves its 3-edge-connectivity by three edge-disjoint paths from every vertex to a root. `five_exceptions` is Lemma 2 for connected edge sets that meet every vertex of $`C`$, which is the case that the proof uses.
- [Blocks.lean](../../lean/Conjectures/ConnectedEdgePartitions/Blocks.lean) contains the counting argument of Section 4. `Setup.exists_near_cycle` constructs the subgraph $`F`$ and proves that at most four vertices have a degree other than two.
- [EdgeGraph.lean](../../lean/Conjectures/ConnectedEdgePartitions/EdgeGraph.lean) relates cuts to connectivity. `cut_of_projection` is a form of Lemma 1 for several substitutions at once. `isVertexConnected_three` proves that a cubic graph with more than three vertices in which every cut has at least three edges is 3-connected.
- [Graph.lean](../../lean/Conjectures/ConnectedEdgePartitions/Graph.lean) constructs $`G`$ and proves that it is cubic and that every cut has at least three edges.

## Differences from the written proof

- The table in Lean and the [supplementary program](https://github.com/1337isnot1337/solved-conjectures/blob/3843e91c7a3f83564d1595fae91ce896dfbb3f16/results/connected-edge-partitions/check.py#L171-L177) use different matchings to attach the five copies of the Ellingham–Horton graph with one vertex removed. The [substitution in the written proof](https://github.com/1337isnot1337/solved-conjectures/blob/3843e91c7a3f83564d1595fae91ce896dfbb3f16/results/connected-edge-partitions/PROOF.md#L19-L21) allows any perfect matching of the three neighbours on each side. Lean checks the connectivity and degree obstruction for its own table.
- The hubs are not made from Möbius ladders. Each hub is an ordinary ladder with one more vertex that is joined to both ends of the first rung. It also has $`h`$ edges when it has $`h/3`$ rungs, and the written proof allows any 3-connected cubic graph here.
- Connectedness is used in the form that a connected set of edges cannot be divided into two nonempty sets without a common vertex. This replaces the arguments with shortest paths and walks in Claims 1 and 2.

## Not covered

- The remarks in Section 5 are not formalized. This includes the statement that other skeletons also give examples.
- Lemma 1 for a single substitution and Lemma 2 for arbitrary connected subgraphs are not stated separately. Only the forms described above are proved.
- As in the written proof, nothing is said about $`5\le s\lt53868`$.

The proofs use no `sorry`, no `native_decide` and no axioms other than `propext`, `Classical.choice` and `Quot.sound`.
