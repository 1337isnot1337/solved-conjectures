# Lean formalization of edge transport in Conway's 99-graph problem

The [main Lean module](../../lean/Conjectures/ConwayNinetyNineTransport.lean) proves the theorem of [PROOF.md](PROOF.md), Sections 1–4, the ordered theorem of [DIRECTED.md](DIRECTED.md), Sections 1–2, and the commuting-matrix consequence. Each statement concerns **any** finite simple graph satisfying Mathlib's `G.IsSRGWith 99 14 1 2`. Whether such a graph exists is an open problem, and nothing here decides it. There are no other hypotheses, in particular no symmetry assumption.

## Statements

**Lean excerpt**

```lean
theorem edge_transport {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) :
    G.edgeFinset.card = 693 ∧ (edgeTransport G).Connected

theorem dart_transport {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) :
    Fintype.card G.Dart = 1386 ∧ (dartTransport G).Connected

theorem commuting_iff_mem_span {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) (M : Matrix V V ℝ) :
    ((∀ x y, x ≠ y → ¬ G.Adj x y → M x y = 0) ∧ M * G.adjMatrix ℝ = G.adjMatrix ℝ * M) ↔
      M ∈ Submodule.span ℝ {(1 : Matrix V V ℝ), G.adjMatrix ℝ}
```

All three names are in the namespace `ConwayNinetyNineTransport`.

1. `edge_transport`: there are 693 edges, and any edge can be reached from any other by repeatedly passing to the opposite edge of a four-cycle.
2. `dart_transport`: there are 1,386 ordered edges, and any one can be reached from any other by the move $`(x,y)\longleftrightarrow(w,z)`$ across a four-cycle $`xyzw`$. In particular every edge can be carried to its own reversal.
3. `commuting_iff_mem_span`: a real matrix is supported on the edges and diagonal and commutes with the adjacency matrix $`A`$ exactly when it is a linear combination of $`I`$ and $`A`$. The matrix need not be symmetric.

## Definitions

- `IsSquare G x y z w` says that $`x,y,z,w`$ is a four-cycle of the graph in this cyclic order: consecutive vertices are adjacent, $`x\ne z`$ and $`y\ne w`$.
- `edgeTransport G` is a simple graph on Mathlib's edge set `G.edgeSet`. Two edges are adjacent when they are the sides $`xy`$ and $`zw`$ of some four-cycle $`xyzw`$.
- `dartTransport G` is a simple graph on Mathlib's type `G.Dart` of ordered edges. The darts $`(x,y)`$ and $`(w,z)`$ are adjacent when $`xyzw`$ is a four-cycle.
- `Connected` is Mathlib's `SimpleGraph.Connected`, so it includes that there is at least one vertex and that every two vertices are joined by a walk.

## Proof route

The Lean proof follows the written argument, with matrix identities derived from

```math
A^2+A=12I+2J
```

in place of spectral decompositions.

- [Basic](../../lean/Conjectures/ConwayNinetyNineTransport/Basic.lean) has the triangle relation, commutation of the red Laplacian $`L`$ with $`A`$, and the Cauchy–Schwarz bound. Divisibility of the red edge count by seven comes from the nilpotent matrix $`(3I-A)L`$ over the field of seven elements, which has trace zero.
- [Levels](../../lean/Conjectures/ConwayNinetyNineTransport/Levels.lean) excludes two degree levels by the parity argument and reduces three levels to the exceptional pattern.
- [Exceptional](../../lean/Conjectures/ConwayNinetyNineTransport/Exceptional.lean) excludes that pattern. It uses the quadratic relation for the signed matrix on the 21 cells. The relation makes the signs multiply consistently on pairwise disjoint cells, and an odd sum of three signs would then have to vanish. This replaces the rank-six Gram matrix of the written proof.
- [Unordered](../../lean/Conjectures/ConwayNinetyNineTransport/Unordered.lean) proves connectivity of the edges.
- [Ordered](../../lean/Conjectures/ConwayNinetyNineTransport/Ordered.lean) proves that a parallel orientation would have cyclic triangles, then excludes it by counting three-step walks.
- The main module proves the matrix statement. For a skew-symmetric matrix, each entry on an ordered edge is the average of its twelve parallel entries. The maximum principle and ordered connectivity make the entries constant, hence zero. This replaces the sum of squares in the written proof.

The theorems contain no `sorry` and use no native computation. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Not covered

- The existence or nonexistence of a strongly regular graph with these parameters.
- The transport of the fourteen neighbors in Section 5 of [PROOF.md](PROOF.md), which uses Kovaľ's external exclusion theorem.
- The spans of the signed and alternating square vectors, with dimensions 595 and 594, in Section 4 of [DIRECTED.md](DIRECTED.md). In particular, the statement that the oriented square boundaries span the real cycle space is proved only in writing.
- The results on [covers](COVERS.md), [integral and odd-characteristic ranks](RANK.md), [fixed neighbour transport and holonomy](holonomy/README.md) and [binary incidence](binary-incidence/README.md).
