# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3938) with Claude Sonnet 5.6.

**Status: partial.** [`GallaiBlowups.lean`](../../lean/Conjectures/GallaiBlowups.lean) checks parts of the [written proof](PROOF.md). Throughout, `m` is the positive fibre size. A cycle has length at least three. Every path partition of its blow-up needs at least `m + 1` paths. Lean proves that this many suffice when the cycle has even length or `m` is odd.

## Checked statements

A `PathPartition` of a graph is a family of nonempty simple paths using every edge exactly once, and `HasPaths G r` says there is one with `r` paths. `blowup G m` replaces each vertex with `m` independent vertices, labelled by `ZMod m`.

| Theorem | Statement |
| --- | --- |
| `GallaiBlowups.hasPaths_blowup` | For every `m ≥ 1`, a partition of `G` into `r` paths gives one of `blowup G m` into `m * r` paths. This is statement 1. |
| `GallaiBlowups.hasPaths_cycle` | The blow-up of a cycle has a partition into `m + 1` paths when the cycle length is even or `m` is odd. |
| `GallaiBlowups.lt_of_hasPaths_cycle` | Every partition of a blown-up cycle into `r` paths has `m < r`, for every cycle length of at least three and every positive fibre size. |
| `GallaiBlowups.hasPaths_of_paths_and_cycles` | If `p` paths and `q` cycles partition the edges of `G`, then `blowup G m` splits into `m (p + q) + q` paths, provided each cycle is even or `m` is odd. |

## Not formalized

- The exact cycle count for an odd cycle with even `m`, which uses the switched two-fibre factorization and the dilation in Section 2 of the proof. Statement 3 therefore carries the same restriction.
- Lovász’s path and cycle decomposition theorem and the corollaries in Section 4 that use it.

## Differences from the written proof

The fibres of size two use the labels `0, 1` of `ZMod 2` with `0` as the distinguished vertex. The upper bound for cycles uses only the Hamilton cycles with a clean first interface, built directly from shifts.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for path decompositions, path partitions and graph blow-ups. The search found neither these statements nor a definition in Mathlib of path partitions of edge sets. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the four theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
