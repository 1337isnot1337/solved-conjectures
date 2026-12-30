# Lean formalization of the graphs without a least planar universal graph

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3894) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The Lean development proves the theorem of the [written proof](PROOF.md), its Lemmas 1 to 8 and the claims in Section 6 about deleting one vertex or one edge. The question of whether some universal graph embeds in each of its own universal subgraphs remains outside the scope of the proof. One clause, the description of the faces in Lemma 3(1), is proved for rotation systems of genus zero instead of topological drawings, and the main theorem does not use it. No cited theorem is assumed as a hypothesis. All names below are in the namespace `LeastPlanarUniversal`, and the main module is [LeastPlanarUniversal.lean](../../lean/Conjectures/LeastPlanarUniversal.lean).

## Main theorems

* `exists_two_universal`: there are two universal graphs $`U`$ and $`V`$ such that no universal graph is contained in both.
* `no_least_universal`: no graph contains every planar graph and is a subgraph of every countable graph that contains every planar graph. This is the answer to the question of Huynh, Mohar, Šámal, Thomassen and Wood.
* `exists_partner`: let $`V`$ be a countable graph in which every three vertices have only finitely many common neighbours. Then there is a universal graph $`U`$ such that no universal graph is contained in both $`U`$ and $`V`$.
* `exists_two_graphs`: there are two graphs that contain every countable graph without $`K_5`$ and $`K_{3,3}`$ minors, such that no graph that contains all graphs $`G_w`$ is contained in both.
* `Universal.induce_compl` and `Universal.deleteEdges`: a universal graph without one vertex, or without one edge, is universal.

**Lean excerpt**

```lean
def Planar (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, IsPlanar (G.induce (s : Set V))

def Universal {α : Type*} (U : SimpleGraph α) : Prop :=
  ∀ (β : Type) [Countable β] (G : SimpleGraph β), Planar G → G ⊑ U

theorem exists_two_universal : ∃ U V : SimpleGraph ℕ, Universal U ∧ Universal V ∧
    ∀ {α : Type*} (W : SimpleGraph α), Universal W → ¬ (W ⊑ U ∧ W ⊑ V)

theorem no_least_universal : ¬ ∃ (α : Type*) (U₀ : SimpleGraph α), Universal U₀ ∧
    ∀ U : SimpleGraph ℕ, Universal U → U₀ ⊑ U
```

## What the definitions model

* `G ⊑ H` is Mathlib's `SimpleGraph.IsContained`: there is an injective map that sends edges to edges. The copy need not be induced.
* `IsPlanar` is the definition of the module [PlanarFanBlowups/Planar.lean](../../lean/Conjectures/PlanarFanBlowups/Planar.lean): a straight-line drawing in the plane without crossings. `Planar G` says that every finite induced subgraph of $`G`$ has such a drawing. For a finite graph this says that the graph itself has one (`planar_iff_of_finite`). By Fáry's theorem this is the usual planarity of finite graphs. A countable graph is planar if and only if all its finite subgraphs are planar, as the written proof also uses. These two facts justify the definition. They are not used in the Lean proof.
* `Universal U` quantifies over all finite and countably infinite planar graphs. The vertex types are in `Type`, and `Universal.isContained` extends this to all universes. The graphs `W` and `U₀` may have any vertex type.
* `MinorFree` says that there is no $`K_5`$ minor and no $`K_{3,3}`$ minor, with the minors of the module `KrillMinorClass`. The Lean proof shows that planar graphs have this property (`Planar.minorFree`).

The answer does not depend on the choice of the definition of planarity. The graphs in `exists_two_graphs` contain all countable graphs without the two minors. The graphs $`G_w`$, which cannot all be contained in a common subgraph, have a straight-line drawing of the whole infinite graph (`isPlanar_tube`). So the same two graphs work for every class of countable graphs between these two.

Other definitions of planarity in this collection were not chosen. The rotation systems in `ProductStructureSizeOfH` are for finite graphs. The definition in `AcyclicGenusUniversal` uses cellular embeddings, which are farther from a drawing in the plane.

## The steps of the proof

| Written proof | Lean |
| --- | --- |
| Section 1, strong sets | `Strong`, `strong_empty`, `inc_self_le` |
| Lemma 1 | `exists_strong`, `Strong.insert`, `Strong.of_le` |
| Lemma 2 | `exists_universal_fewCommon`, `capGraph_fewCommon`, `isContained_capGraph` |
| Lemma 3(1), planar | `planar_partialTube`, `isPlanar_tube`, `planar_wordGraph` |
| Lemma 3(1), number of edges | `card_edges_partialTube` |
| Lemma 3(1), 3-connected | `connected_partialTube_compl` |
| Lemma 3(1), faces (for rotation systems of genus zero) | `faces_partialTube` |
| Lemma 3(2) | `not_adj_opposite` |
| Lemma 3(3) | `connected_compl_triangle` |
| Lemma 3(4) | `later_vertices` |
| Lemma 4 | `take_eq_of_agree` |
| Lemma 5 | `split_word` |
| Chains and the graph $`U(g)`$ | `IsChain`, `Commit`, `chainGraph` |
| Lemma 6 | `isContained_chainGraph` |
| Lemma 7 | `inc_chainGraph_le`, `exists_chain` |
| Lemma 8 | `exists_committed_word`, `commitment` |
| Section 5, the theorem | `not_contained_in_both`, `exists_partner`, `exists_two_universal` |
| Section 6 | `no_least_universal`, `Universal.induce_compl`, `Universal.deleteEdges` |

The number `inc G X X` is twice the number of edges inside $`X`$, and `inc G X S` is the number of edges between disjoint sets $`X`$ and $`S`$. So the inequality $`e(X)+e(X,S)\le3\lvert X\rvert`$ appears in Lean as `inc G X X + 2 * inc G X S ≤ 6 * X.card`.

All tubes have natural numbers as vertices. The rim of the wheel is `0, 1, 2, 3`, the hub is `4`, and step number `k` adds the vertex `5 + k`. The graph $`J(v)`$ consists of the vertices smaller than `size v`, and `Emb (pos v) (size v) G φ` says that `φ` embeds $`J(v)`$ in $`G`$.

## Differences from the written proof

* The written proof argues with faces of drawings. The Lean proofs of Lemmas 4 and 5 use $`K_{3,3}`$ minors and edge counts instead. They do not use Lemma 3(1), Euler's formula, or Whitney's theorem.
* The bound on the number of edges is proved for graphs without a $`K_5`$ minor. That planar graphs have neither of the two minors is proved by counting crossings modulo two.
* The faces in Lemma 3(1) are stated for rotation systems of genus zero, the combinatorial form of a drawing in the sphere from the module `ProductStructureSizeOfH.Planar`. In every such system of a partial tube, one face is bounded by the rim, and all other faces are triangles. The statement for topological drawings and the translation between the two are not formalized. That a partial tube has a rotation system of genus zero is not proved in Lean either. Nothing else in the development uses this theorem.
* The vertices of $`V`$ are an inductive type instead of a union of stages. This $`V`$ has caps for every triple of vertices, and blocks are labelled by pairs of older vertices. The property in Lemma 2 is the same.
* A chain is a list of finite sets with edge sets, and restrictions are prefixes. Every prefix must satisfy the conditions.
* The measure argument at the end is replaced by the construction of one word that avoids the sets $`A_1,A_2,\dots`$ one after the other.

The third reading of the word "minimal" in Section 6, which the written proof leaves open, is not treated.
