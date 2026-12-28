# Lean formalization of the fixed-parameter edge deletion theorem

[Lean source](../../lean/Conjectures/ErdosVertexCriticalOrientations.lean) · [Written proof](README.md)

The theorem of the written proof for a fixed number of colours is formalized, including the statements for two colours and one colour. The [balanced estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/README.md#external-lean-proof-of-the-mission-goal) has a separate Lean proof. The [uniform estimates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/PATHS.md) still have a written proof only. Since that was written, an [external Lean proof](README.md#external-lean-proof-of-uniform-bounds) of uniform bounds for $`e-f_d(e,k)`$ has been added. It is not in the shared Lean package. Its statement does not include the bound for path hosts or the lower bound in terms of the order $`N`$ of the host.

## Definitions

Graphs are finite simple graphs in Mathlib's `SimpleGraph`.

* `Orientation G D` says that the relation `D` chooses exactly one direction for every edge of `G`.
* `Dicolorable D q` gives a colouring with $`q`$ colours and no monochromatic directed cycle.
* `HasDichromaticNumber G k` says that $`k`$ is the least number of colours sufficient for every orientation.
* `VertexCritical G k` adds that each vertex-deleted induced subgraph has a smaller value.
* `deletionCounts e k` is the set of numbers $`r`$ such that some $`e`$-edge graph vertex-critical at $`k`$ has a subgraph of value $`k`$ with $`e-r`$ edges. When the set is nonempty, its greatest element is $`f_d(e,k)`$.

As in the written proof, the retained subgraph must keep the value $`k`$. This reading of the printed question is discussed in [SOURCES.md](SOURCES.md). Under this reading, parts 2 and 3 below answer Erdős's question whether $`f_d(e,k)`$ remains bounded: it does not for fixed $`k\ge3`$ (since $`f_d(e,k)\ge e-C\sqrt e`$), and it is zero for $`k=2`$ and $`e\ge3`$.

## Main theorem

All names are in the namespace `ErdosVertexCriticalOrientations`.

**Lean excerpt**

```lean
theorem extremal_deletion :
    (∀ (k e r : ℕ), 2 ≤ k → r ∈ deletionCounts e k →
      ((k : ℝ) - 1) * Real.sqrt (2 * (e : ℝ)) ≤ (e : ℝ) - (r : ℝ)) ∧
    (∀ k : ℕ, 3 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ e₀ : ℕ,
      ∀ e : ℕ, e₀ ≤ e → ∃ f : ℕ, IsGreatest (deletionCounts e k) f ∧
        (e : ℝ) - (f : ℝ) ≤ C * Real.sqrt (e : ℝ)) ∧
    (∀ e : ℕ, 3 ≤ e → IsGreatest (deletionCounts e 2) 0) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), VertexCritical G 1 ↔ n = 1)
```

In words:

1. For $`k\ge2`$, every admissible simultaneous deletion leaves at least $`(k-1)\sqrt{2e}`$ edges.
2. For each fixed $`k\ge3`$ there are a constant $`C>0`$ and a threshold $`e_0`$, both allowed to depend on $`k`$, such that for every $`e\ge e_0`$ the maximum $`f_d(e,k)`$ exists and $`e-f_d(e,k)\le C\sqrt e`$.
3. For every $`e\ge3`$, $`f_d(e,2)=0`$.
4. A graph is vertex-critical at $`1`$ exactly when it has one vertex.

The first two parts give $`e-f_d(e,k)=\Theta_k(\sqrt e)`$ for fixed $`k\ge3`$. The four parts are also available as `retained_edges_lower`, `exists_sharp_deletion` (which gives an admissible deletion count rather than the maximum), `deletion_two` and `vertexCritical_one_iff`.

The statement and the definitions have the same text as the goal `extremal_deletion` of the mission `erdos-vertex-critical-orientations`, apart from the namespace.

## Structure of the proof

* `two_mul_le_degree` is the degree bound for a retained subgraph.
* `exists_multipartite_not_bound` is the counting argument of Mohar and Wu on a complete multipartite graph, with $`2r(q-1)`$ vertices per part and $`r=6q`$.
* `exists_gadget` gives the auxiliary graph.
* `exists_host` attaches a copy of it to every edge of an abstract base graph and checks every vertex deletion.
* `base_not_colorable`, `base_vertex` and `base_edge` supply the clique joined to an odd cycle.

Two steps differ in detail from the written proof. The auxiliary graph is chosen of smallest order among graphs with a proper $`q`$-colouring and an orientation that is not $`(q-1)`$-dicolourable, instead of as a smallest induced subgraph of the multipartite graph. For two colours, the formal proof shows that no edge can be deleted by counting edges: the retained graph has at least as many edges as vertices, and summing over the forests left by single vertex deletions shows that the host has no more.

## Checks

The module builds with the package's pinned toolchain and Mathlib. It uses no `sorry`, custom axiom or native computation, and `extremal_deletion` depends only on `propext`, `Classical.choice` and `Quot.sound`.
