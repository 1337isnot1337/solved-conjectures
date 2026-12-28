# Lean formalization of the rainbow rectangle classification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3377) with Claude Sonnet 5.6.

The target is the theorem of the [written proof](PROOF.md), which answers the question at the start of [Section 3 of Cho, Cummings, Defant and Sonneborn](https://arxiv.org/pdf/1412.3066v3#page=6). The [Lean source](../../lean/Conjectures/ChoRainbowRectangles.lean) proves it in the namespace `ChoRainbowRectangles`.

## Statements

| Lean name | Statement |
|---|---|
| `rainbow_forced_iff` | For every $`m\ge1`$, every proper edge-coloring of $`K_{m,2m}`$, with colors in an arbitrary type, contains a rainbow $`K_{2,m}`$ if and only if $`m\le3`$. |
| `hasRainbow_of_le_three` | For $`m=1,2,3`$, every proper edge-coloring of $`K_{m,2m}`$ contains a rainbow $`K_{2,m}`$. |
| `exists_avoiding_coloring` | For every $`m\ge4`$ there is a proper edge-coloring of $`K_{m,2m}`$ onto a set of $`2m`$ colors with no rainbow $`K_{2,m}`$. |
| `two_mul_le_colors` | For $`m\ge1`$, every proper edge-coloring of $`K_{m,2m}`$ has at least $`2m`$ colors available: $`2m`$ elements embed into the color type. The proof uses distinct colors on the edges at one vertex. |

**Lean excerpt**

```lean
theorem rainbow_forced_iff.{u} (m : ℕ) (hm : 1 ≤ m) :
    (∀ (α : Type u) (C : (host m).lineGraph.Coloring α), HasRainbow m C) ↔ m ≤ 3

theorem exists_avoiding_coloring (m : ℕ) (hm : 4 ≤ m) :
    ∃ C : (host m).lineGraph.Coloring (Fin (2 * m)), Surjective C ∧ ¬ HasRainbow m C

theorem two_mul_le_colors {α : Type*} {m : ℕ} (hm : 1 ≤ m) (C : (host m).lineGraph.Coloring α) :
    Nonempty (Fin (2 * m) ↪ α)
```

## What the definitions model

* `host m` is Mathlib's `completeBipartiteGraph (Fin m) (Fin (2 * m))`, and `rect m` is `completeBipartiteGraph (Fin 2) (Fin m)`.
* A proper edge-coloring is a vertex coloring of Mathlib's line graph of `host m`, so edges that share a vertex get different colors.
* `HasRainbow m C` says that there is a copy of `rect m` in `host m` (Mathlib's `SimpleGraph.Copy`) on whose edges `C` is injective. A copy may put the two-vertex side on either side of the host.
* `Latin` and `ArrayRainbow` are the array forms used in the written proof. `latin_toArray` and `exists_coloring_of_latin` relate proper colorings to arrays with distinct entries in each row and column. `hasRainbow_iff_arrayRainbow` proves for $`m\ge1`$ that a rainbow copy amounts to either two rows and $`m`$ columns or all rows and two columns with distinct entries. `not_columns_rainbow_iff` shows that, in an array with distinct entries in each column, two columns fail to qualify exactly when they share a symbol.

## The proof in Lean

* The construction is `arr p t σ`, with the rows, columns and symbols of the written proof. `arr_latin` and `arr_not_rainbow` prove it proper and avoiding for every odd $`p`$ and every $`t`$ with $`1\le t`$ and $`2t\le p`$, provided each permutation $`\sigma_s`$ has a fixed point and for each $`h`$ the values $`\sigma_s(h)`$ are distinct. `exists_avoiding_array` applies it with $`t=1`$ for even $`m\ge4`$, and with $`t=2`$ and the two written transpositions for odd $`m\ge7`$.
* The five-row array is `five`, copied from the written proof; `five_latin` and `five_not_rainbow` check it with kernel `decide`.
* Each pair of rows is excluded by `no_rows_rainbow`: a set of symbols of odd size that every column meets in both rows or in neither. This covers the parity argument for two rows of the same kind, the three-column triangle for a mixed pair, and a closed set of five symbols for each pair of rows of `five`. The written cycle structure is stated separately: `five_reserved_cycles` gives the permutation for the two reserved rows, and `five_mixed_five_cycles` gives two cycles of length five for each mixed pair.
* For $`m=2`$ the proof finds a column that shares no symbol with the first column. For $`m=3`$, `two_triangles` shows that two rows either have three columns with pairwise disjoint symbol pairs or have a pair graph made of two triangles. It argues through non-conflicting columns instead of the matching number of each component. The third-row argument follows the written one.

## Scope

The whole theorem of the written proof is formalized, including the minimum number of colors. The written remarks on earlier constructions (the ternary vector-space squares and the one-factorization examples) are attributions to other work and are not formalized. The [balanced complete-graph problem](https://www.erdosproblems.com/811) is a separate question. The Python script `check.py` is not part of the Lean proof.

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`; the module uses no `sorry` and no native computation.
