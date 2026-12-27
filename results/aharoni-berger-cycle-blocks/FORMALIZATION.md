# Lean formalization (partial): packing on disjoint even cycles

**Lean status:** partial. The [written theorem](PROOF.md) allows pseudoforest supports. Lean proves its local packing step and the theorem for the special case in which the support is a disjoint union of even cycles. As in the written theorem, each colour is assumed to have on every cycle a whole alternating pattern or nothing; arbitrary matchings on these cycles are not covered. The Aharoni–Berger conjecture is not proved.

Source: [AharoniBergerCyclePacking.lean](../../lean/Conjectures/AharoniBergerCyclePacking.lean), namespace `AharoniBergerCyclePacking`.

## Definitions

- The cycle of length $`2m`$ is `SimpleGraph.cycleGraph (2 * m)` on `Fin (2 * m)`.
- `edge b i`, for a pattern `b : Fin 2` and `i : Fin m`, joins vertex $`2i+b`$ to the next vertex modulo $`2m`$.
- `pattern_perfect`: every vertex lies on exactly one edge of each pattern. `edgeSet_eq_patterns`: the edges of the two patterns are exactly the edges of the cycle. For $`m\ge 2`$ different pairs `(b, i)` give different edges (`edge_injective`).
- `Apart e f` says that the edges `e` and `f` share no vertex.
- On several cycles, the vertex type is the disjoint union of the sets `Fin (2 * m j)`. The value `A c j : Option (Fin 2)` is the pattern that colour `c` offers on cycle `j`, or `none`. The finite set `matching m A c` consists of the edges of all offered patterns. `matching_apart` proves that this set is a matching.

## Local packing

On one cycle, any set of at most $`m-1`$ colours can be given pairwise vertex-disjoint edges, each colour in the pattern it asks for. Also $`m`$ or fewer colours asking for the same pattern can all be placed in it.

**Lean excerpt**

```lean
theorem local_packing {C : Type*} [Fintype C] {m : ℕ}
    (hC : Fintype.card C ≤ m - 1) (p : C → Fin 2) :
    ∃ q : C → Fin m, ∀ c d, c ≠ d → Apart (edge (p c) (q c)) (edge (p d) (q d))

theorem full_pattern {C : Type*} [Fintype C] {m : ℕ} (hC : Fintype.card C ≤ m)
    (b : Fin 2) :
    ∃ q : C → Fin m, ∀ c d, c ≠ d → Apart (edge b (q c)) (edge b (q d))
```

## Disjoint even cycles

Take finitely many cycles of lengths $`2m_j\ge 4`$ and $`n`$ colours. Each colour has on every cycle a whole alternating pattern or nothing. If each colour has at least $`n+1`$ edges, then one edge of each colour can be chosen so that the chosen edges are pairwise vertex-disjoint.

**Lean excerpt**

```lean
theorem rainbow_matching_of_card [Fintype J] [Fintype C] (hm : ∀ j, 2 ≤ m j)
    (hsize : ∀ c, Fintype.card C + 1 ≤ (matching m A c).card) :
    ∃ E : C → Sym2 (Vertex m), (∀ c, E c ∈ matching m A c) ∧
      ∀ c d, c ≠ d → Apart (E c) (E d)
```

The proof follows the written argument. While some cycle of length $`2m_j`$ offers one pattern to at least $`m_j`$ of the remaining colours, that pattern is filled with $`m_j`$ of them and the cycle is removed. Otherwise a counting bound gives Hall's condition for giving each cycle at most $`m_j-1`$ colours, and the local packing places them. The counting step (`sum_bound`) uses a shorter case split than the written proof.

## Not covered

- Forest parts of the support and trees attached to cycles, and hence the leaf deletion step.
- The polynomial-time algorithm.
- The other statements in this result directory: one-hole patterns, cactus pivot budgets, feedback-edge certificates, certificate recognition and the modular Hall reduction.
- The sharpness example showing that $`n+1`$ cannot be replaced by $`n`$.
