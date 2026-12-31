# Lean formalization

[`FiveCoverBoundary.lean`](../../lean/Conjectures/FiveCoverBoundary.lean) checks the main theorem of the [ordinary boundary proof](PROOF.md): for every number `d ≥ 3` of ports there is a cubic network which extends exactly the zero-sum port labellings. It is partial, and it does not settle either conjecture.

## Definitions

A label is a five-bit word, and `IsPair` says that it is one of the ten words with two bits set. Addition of labels is exclusive or. A `Network ι` is a finite set of vertices with three half-edges each; `wire` sends a half-edge to the half-edge it is joined to or to a port in `ι`, each port is used once, and no half-edge is joined to its own vertex. Parallel edges are allowed. `N.Extends b` says that all half-edges can be labelled by pairs, equally at both ends of an edge and as `b` says at the ports, with sum zero at each vertex. Such labellings are the double covers by five even subgraphs.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `FiveCoverBoundary.extends_glue` | A boundary extends over two glued networks exactly when some labels of the glued wires extend it over both. |
| `FiveCoverBoundary.extends_four` | The six-vertex network extends a four-port labelling exactly when the four labels are pairs with sum zero. |
| `FiveCoverBoundary.extends_six` | The same for the triangle of four-port networks, with 18 vertices and six ports. |
| `FiveCoverBoundary.universal` | For every `d ≥ 3` there is a network with `d` ports and `19 d − 36` vertices which extends exactly the `d`-tuples of pairs with sum zero. |

## Not formalized

- Planarity and the cyclic order of the ports.
- The substitution of these networks at the vertices of a multigraph, and the preservation of bridgelessness. Lean proves the boundary statement for one network, and the gluing theorem.
- The [orientable boundary proof](ORIENTABLE-BOUNDARY.md) with signed roots.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for cycle double covers. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. The finite choices are checked by kernel `decide`. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3941) with Claude.
