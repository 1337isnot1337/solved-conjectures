# Lean formalization

[`HighDegreeCores.lean`](../../lean/Conjectures/HighDegreeCores.lean) checks the elementary embedding arguments of this result: the [leaf absorption](PROOF.md), the [non-edge relay](NONEDGE-RELAY.md) and the deletion inequality for a smallest counterexample. It is partial. The headline density theorem rests on published theorems which are not formalized, and the conjecture remains open.

## Definitions

`Embeds T G A U f` says that `f` sends the vertices of `A` injectively into `U` and keeps the edges of `T` among them. `Prunes T A B` says that `B` is obtained from `A` by deleting some leaves, each keeping its neighbour. `reservoir G A i` is the set `U_i` of the written proof, for the sequence of vertex sets `A`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `HighDegreeCores.absorb` | If the tree left after `r` rounds of pruning embeds in `U_r`, the whole tree embeds in the host. |
| `HighDegreeCores.contained_of_core` | One round: a core embedded among the vertices of degree at least `k` gives a copy of the `k`-edge tree. |
| `HighDegreeCores.relay` | The non-edge relay, for a core of any size `q`: the vertices of `S` need `q − 3` neighbours in `S`. |
| `HighDegreeCores.relay_three_leaves` | The written case of three leaves, with `k − 5` neighbours in `S`. |
| `HighDegreeCores.surplus` | In a median-degree host without the tree, all of whose smaller median-degree induced subgraphs contain it, `2 b(X) > h − l + \|X\|` for every nonempty set `X` of low vertices. |
| `HighDegreeCores.many_tight_neighbours` | Every low vertex `v` then has `2 n(v) > h − l + 1`, where `n(v)` counts its neighbours of degree exactly `k`. |

The hypotheses of `relay` name the path `w − a − x − b` and say that `x` has degree two, that `w` is not a leaf of the tree and that every other neighbour of `w` is one.

## Not formalized

- The [exact high-core boundary](HIGH-CORE-BOUNDARY.md), including the headline statement at average degree `k − 4`. It uses the Erdős–Sós theorem with its equality case, and the published path and diameter theorems.
- The density tests of Section 1 and the counting bounds of Section 2, which use Erdős–Sós.
- The two-round example, the path consequences of the relay and its remarks on regular cores.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for Loebl–Komlós–Sós. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the six theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3942) with Claude.
