# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3941) with Claude Sonnet 5.6.

**Status: partial.** [`FiveCoverBoundary.lean`](../../lean/Conjectures/FiveCoverBoundary.lean) checks the main theorem of the [ordinary boundary proof](PROOF.md). For every `d ≥ 3` there is a cubic network with `d` ports and `19d − 36` vertices. A port labelling extends exactly when each label is a pair and their sum is zero. Both unrestricted conjectures remain open.

## Definitions

A label is a five-bit word. `IsPair` selects the ten words with exactly two bits set. The two bits identify the cover members that use an edge. The sum is bitwise exclusive OR, so a zero sum at a vertex means that each member has even degree there.

A `Network ι` has finitely many vertices with three half-edges each. Each half-edge connects to a half-edge at a different vertex or to a port in `ι`. Every port occurs exactly once. Parallel edges are allowed. `N.Extends b` requires pair labels on all half-edges, equal labels at both ends of each internal edge, the prescribed labels `b` at the ports and zero sum at every vertex.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `FiveCoverBoundary.isPair_iff` | A word belongs to the list of allowed labels exactly when two of the five bits are set. |
| `FiveCoverBoundary.extends_glue` | A boundary extends over two glued networks exactly when some labels of the glued wires extend it over both. |
| `FiveCoverBoundary.extends_four` | The six-vertex network extends a four-port labelling exactly when the four labels are pairs with sum zero. |
| `FiveCoverBoundary.extends_six` | The same for the triangle of four-port networks, with 18 vertices and six ports. |
| `FiveCoverBoundary.universal` | For every `d ≥ 3` there is a network with `d` ports and `19 d − 36` vertices which extends exactly the `d`-tuples of pairs with sum zero. |

[`FiveCoverSigned.lean`](../../lean/Conjectures/FiveCoverSigned.lean) checks the four-port construction in the [orientable boundary proof](ORIENTABLE-BOUNDARY.md) for a palette of five colours. Labels there are roots `e_i - e_j` in `ℤ⁵`, opposite at the two ends of an edge, and `Signed N b` says that the outward port labels `b` extend.

| Theorem | Statement |
| --- | --- |
| `FiveCoverSigned.sum_ports` | The outward port labels of an extension add up to zero, on every network. |
| `FiveCoverSigned.signed_glue` | Gluing, with opposite signs on the two sides of each glued wire. |
| `FiveCoverSigned.signed_eight` | The eight-vertex network extends every zero-sum word of four roots except possibly `a, -a, -a, a`. |
| `FiveCoverSigned.signed_sixteen` | The sixteen-vertex network extends exactly the zero-sum words of four roots. |

## Not formalized

- Planarity and the cyclic order of the ports.
- The substitution of these networks at the vertices of a multigraph, and the preservation of bridgelessness. Lean proves the boundary statement for one network, and the gluing theorem.
- From the [orientable boundary proof](ORIENTABLE-BOUNDARY.md): the general construction for oriented ports and the extension to palettes with more than five colours.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for cycle double covers. No formalization of these statements was found. The two modules use Mathlib and new code only.

## Checks

The contributor reports builds with warnings as errors and stock-kernel replay of both modules with `scripts/verify_lean_target.py`. The axiom checks allow only `propext`, `Classical.choice` and `Quot.sound`. Kernel `decide` checks the finite choices. The mathematical statements have no independent human review.
