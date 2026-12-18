# Lean formalization of the square-factor case

The Lean module is [`InducedCyclesShortFactors`](../../lean/Conjectures/InducedCyclesShortFactors.lean). It proves the inequality of the [square-factor theorem](SQUARES.md) for every finite simple cubic graph with a spanning family of vertex-disjoint 4-cycles, chords allowed. It also proves that the bound is attained by the joined three-square examples at every order $12t$. The headline theorem for factors that contain triangles is **not** formalized, and neither is the converse half of the equality classification. This is therefore a partial formalization of the result.

## Definitions

* `InducesTwoRegular G S` says that every vertex of the finite set `S` has exactly two neighbours of `G` in `S`. The lemma `inducesTwoRegular_iff` proves that this is equivalent to Mathlib's `(G.induce (S : Set V)).IsRegularOfDegree 2`, that is, $`G[S]`$ is a disjoint union of cycles. The main statements use Mathlib's form.
* `IsSquareFactor G c`, for `c : ι → Fin 4 → V`, says that each `c i` runs around four edges of `G`, from `c i k` to `c i (k + 1)` with indices modulo 4, and that every vertex equals `c i k` for exactly one pair `(i, k)`. Hence the squares are 4-cycles whose vertex sets partition $V(G)$. Chords inside a square are neither required nor excluded.
* Cubic means Mathlib's `G.IsRegularOfDegree 3`, and $`|V(G)|`$ is `Fintype.card V`. The index type `ι` is arbitrary. Its finiteness is derived from the hypotheses, not assumed.

## Main theorem

**Lean excerpt**

```lean
theorem square_factor_induced_cycles_half {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3)
    (c : ι → Fin 4 → V) (hc : IsSquareFactor G c) :
    ∃ S : Finset V, (G.induce (S : Set V)).IsRegularOfDegree 2 ∧ Fintype.card V ≤ 2 * #S
```

In words, every finite simple cubic graph with a square factor satisfies $`c_{\rm ind}(G)\ge |V(G)|/2`$. No connectivity is assumed. The same statement with the predicate `InducesTwoRegular` is `square_factor_bound`.

The proof follows the selection rule of [SQUARES.md](SQUARES.md#selecting-the-cycles). It replaces the alternating Euler coloring there by two applications of Hall's theorem, `Finset.all_card_le_biUnion_card_iff_existsInjective'`, on the contracted structure. The vertex type is identified with pairs `(square, position)`, and the non-factor edges form a fixed-point-free involution `σ`.

1. `exists_tails` orients the matching edges so that every square contains exactly two tails. Any $k$ squares meet at least $2k$ matching edges.
2. Inside `abstract_selection`, every square picks one of its two tails, and the squares containing the corresponding heads are pairwise distinct. Any set of $k$ squares has $2k$ heads, and each square holds at most two heads. The chosen edges are red. Every square then has exactly two red ports, one red tail and one red head, together with one blue tail and one blue head.
3. Select all red ports. A square whose red ports are opposite also selects its blue tail. A blue edge never has both ends selected, because its head is neither red nor a blue tail. The local degree count inside one square is checked over all positions by `local_count`.

This gives at least $2$ selected vertices per square, hence at least $`|V(G)|/2`$.

## Sharpness

**Lean excerpt**

```lean
theorem joined_tight (m : ℕ) :
    (joinedGraph m).IsRegularOfDegree 3 ∧ IsSquareFactor (joinedGraph m) (joinedSquares m) ∧
      Fintype.card (Fin (m + 1) × Fin 12) = 12 * (m + 1) ∧
      (∃ S : Finset (Fin (m + 1) × Fin 12),
        ((joinedGraph m).induce (S : Set _)).IsRegularOfDegree 2 ∧ #S = 6 * (m + 1)) ∧
      ∀ S : Finset (Fin (m + 1) × Fin 12),
        ((joinedGraph m).induce (S : Set _)).IsRegularOfDegree 2 → #S ≤ 6 * (m + 1)
```

`joinedGraph m` consists of $t=m+1$ copies of the [three-square ring](RINGS.md) on twelve vertices, each with the interface matching edge `1 — 4` deleted. Vertex `4` of copy $i$ is joined to vertex `1` of copy $i+1$, cyclically. For $t=1$ this restores the deleted edge. These are the [joined three-square examples](TIGHT-FAMILY.md). `joined_connected` proves that each is connected. The upper bound $6t$ is proved copy by copy. For each copy, a kernel `decide` check (`blockCheck_all`) runs over all 4096 vertex subsets and all four possibilities for the two outside neighbours. The lower bound comes from the main theorem. The twelve-vertex case is also stated separately as `ring_tight`.

## Coverage

Formalized:

* the inequality $`c_{\rm ind}(G)\ge|V(G)|/2`$ for all finite simple cubic graphs with a square factor (`square_factor_induced_cycles_half`);
* equality for the connected joined examples at every order $12t$, $t\ge1$ (`joined_tight`, `joined_connected`), which is the sufficiency half of the square-factor equality classification.

Not formalized:

* the [mixed theorem](SHORT-FACTORS.md) for factors containing triangles. Its balanced coloring lemma, bridge induction and lifting rule have no Lean counterpart here;
* strict inequality for connected graphs whose factor contains a triangle;
* the necessity half of the equality classification, namely that every connected equality graph with a square factor is a joined example.

The five main theorems (`square_factor_bound`, `square_factor_induced_cycles_half`, `ring_tight`, `joined_tight`, `joined_connected`) depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, as reported by `#print axioms`; `joined_connected` uses only `propext` and `Quot.sound`. Their axiom closure covers every auxiliary lemma they use. There is no `sorry`, `native_decide` or custom axiom.

Check with:

```sh
cd lean && lake build Conjectures.InducedCyclesShortFactors
```
