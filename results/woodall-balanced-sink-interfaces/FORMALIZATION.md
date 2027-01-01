# Lean formalization of the balanced single-sink interface theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3937) with Claude Sonnet 5.6.

**Status: partial.** Lean proves the cut and gluing results in Sections 1 to 3 of the [written proof](PROOF.md). Every directed cut of a capped piece lifts to a cut of the original digraph with the same arcs. If the original digraph is weakly connected and each capped piece has a packing of k disjoint dijoins, these packings combine to give k disjoint dijoins in the original digraph. These proofs use only `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/WoodallSinkInterfaces.lean).

## Main statements

The two main theorems and `sink_colour` are in `WoodallSinkInterfaces.Interface`. The two colouring theorems are in `WoodallSinkInterfaces`.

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

The interface `D : Interface V A I k` uses a finite type `A` of arc identities, so two arcs can have the same endpoints. Each block has a sink of indegree k. Every crossing arc enters the sink of its destination block. Each block sends as many crossing arcs as it receives, and that number is less than k.

The capped piece of block `i` keeps the arcs whose tails lie in that block. It redirects each outgoing crossing arc to the block’s own sink. `D.Shore S` means that `S` is a nonempty proper vertex set with no entering arc. A dijoin meets every directed cut. `D.PiecePacking i J` says that the k dijoins in `J` lie in piece `i` and are pairwise disjoint.

The gluing theorem assumes a finite set of blocks and weak connectivity of the original graph. It needs no lower bound on the size of the original cuts.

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
