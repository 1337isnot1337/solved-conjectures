# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3942) with Claude Sonnet 5.6.

**Status: partial.** [`HighDegreeCores.lean`](../../lean/Conjectures/HighDegreeCores.lean) checks [leaf absorption](PROOF.md), the [non-edge relay](NONEDGE-RELAY.md) and a deletion inequality for a minimal counterexample. The high-core density theorem relies on published results outside this formalization. The full conjecture remains open.

## Definitions

An `Embeds T G A U f` maps `A` injectively into `U` and sends each edge of `T` within `A` to an edge of `G`. Extra edges in `G` are allowed. For a tree with `k` edges, call a host vertex high if its degree is at least `k`.

`Prunes T A B` requires `B ⊆ A`. For every removed vertex `s`, some `p ∈ B` must have the property that any neighbour of `s` in `A` equals `p`. Thus a removed leaf keeps its parent. The condition also allows a removed vertex with no neighbours in `A` if `B` is nonempty.

The reservoir starts with all host vertices. At step `i + 1`, keep the vertices of the previous reservoir with at least `|A i| − 1` neighbours there, where `A i` is the set before that pruning step.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `HighDegreeCores.absorb` | If the tree left after `r` rounds of pruning embeds in `U_r`, the whole tree embeds in the host. |
| `HighDegreeCores.contained_of_core` | One round: a core embedded among the vertices of degree at least `k` gives a copy of the `k`-edge tree. |
| `HighDegreeCores.relay` | The non-edge relay, for a core of any size `q`: the vertices of `S` need `q − 3` neighbours in `S`. |
| `HighDegreeCores.relay_three_leaves` | The written case of three leaves, with `k − 5` neighbours in `S`. |
| `HighDegreeCores.surplus` | In a median-degree host without the tree, all of whose nonempty proper induced subgraphs with the same median property contain it, `2 b(X) > h − l + \|X\|` for every nonempty set `X` of low vertices. |
| `HighDegreeCores.many_tight_neighbours` | Every low vertex `v` then has `2 n(v) > h − l + 1`, where `n(v)` counts its neighbours of degree exactly `k`. |

Both relay statements assume a path `w − a − x − b` in the tree. Neither `w` nor `b` is a leaf. Every neighbour of `w` other than `a` is a leaf, and `x` has degree two. Write `q` for the number of non-leaves. The set `S` consists of high vertices. Some vertex outside `S` must be adjacent to two distinct nonadjacent members of `S`. That outside vertex need not be low. With three leaves, `q = k − 2`, so the internal degree threshold `q − 3` becomes `k − 5`.

For the last two statements, at least half the host vertices are high. The host omits the target tree, but every nonempty proper induced subgraph satisfying the same median condition contains it. Write `h` and `l` for the numbers of high and low vertices. For a set `X` of low vertices, `b(X)` counts the high vertices that fall below degree `k` after deleting `X`.

## Not formalized

- The [exact high-core boundary](HIGH-CORE-BOUNDARY.md), including the headline statement at average degree `k − 4`. It uses the Erdős–Sós theorem with its equality case, and the published path and diameter theorems.
- The density tests of Section 1 and the counting bounds of Section 2, which use Erdős–Sós.
- The two-round example, the path consequences of the relay and its remarks on regular cores.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for Loebl–Komlós–Sós. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the six theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
