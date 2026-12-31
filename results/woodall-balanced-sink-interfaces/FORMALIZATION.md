# Lean formalization of the balanced single-sink interface theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3937) with Claude.

**Status: partial.** Lean proves Sections 1 to 3 of the [written proof](PROOF.md): capped pieces keep the directed-cut size, and disjoint dijoins of all pieces glue to disjoint dijoins of the whole digraph. The planarity statement and the example family are not formalized. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/WoodallSinkInterfaces.lean).

## Main statements

All names are in the namespace `WoodallSinkInterfaces`.

**Lean excerpt**

```lean
theorem piece_cut_card {i : I} {P : V → Prop} (hP : D.PieceShore i P) :
    ∃ Q : V → Prop, D.Shore Q ∧
      ∀ a, Leaves D.tail D.head (fun _ => True) Q a ↔
        Leaves D.tail D.capHead (D.PieceArc i) P a

theorem exists_disjoint_dijoins [Fintype I]
    (connected : ∀ S : V → Prop, (∃ v, S v) → (∀ a, S (D.tail a) ↔ S (D.head a)) → ∀ v, S v)
    (J : I → Fin k → A → Prop) (hJ : ∀ i, D.PiecePacking i (J i)) :
    ∃ J' : Fin k → A → Prop, (∀ j j' a, J' j a → J' j' a → j = j') ∧
      ∀ j S, D.Shore S → ∃ a, J' j a ∧ Leaves D.tail D.head (fun _ => True) S a
```

`D : Interface V A I k` is a digraph with a finite arc type `A`, so parallel arcs are allowed, with blocks indexed by `I` and the hypotheses of the written statement. `D.Shore S` says that `S` is a nonempty proper set of vertices with no entering arc. The capped piece of block `i` has the arcs whose tail lies in the block, with a crossing arc redirected to the sink. `D.PiecePacking i J` says that `J` is a family of `k` disjoint dijoins of that piece.

The first theorem says that each directed cut of a piece is, arc for arc, a directed cut of the whole digraph. So a lower bound on the size of directed cuts passes to the pieces.

## The written proof, step by step

| PROOF.md | Lean name |
|---|---|
| Section 1 | `piece_cut_card` |
| Section 2, the singleton-sink cut | `sink_colour` |
| Section 2, colouring the block multigraph | `exists_regular_coloring`, `exists_balanced_coloring` |
| Sections 2 and 3, permuting colours and checking cuts | `exists_disjoint_dijoins` |

The matching decomposition of a regular bipartite multigraph is proved here from Hall's theorem in Mathlib.

## What is not formalized

- Planarity of the capped pieces for connected blocks.
- The family of unbounded discrepancy.
