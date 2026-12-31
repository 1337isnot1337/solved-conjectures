# Lean formalization

[`ThreeFlowRoutings.lean`](../../lean/Conjectures/ThreeFlowRoutings.lean) checks part of the [written proof](PROOF.md). The status is partial and the conjecture remains open.

## Definitions

A finite multigraph is a map `ends` from edges to pairs of vertices. `div` is the divergence of an integer function on an edge set, `IsThreeFlow` is a nowhere-zero integer 3-flow (nonzero values of absolute value at most 2 with zero divergence), and `Routings` is two edge-disjoint systems of paths for one pairing of the odd vertices. A path from `p` to `q` is an edge set with a unit orientation of divergence `+1` at `p` and `-1` at `q`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `common_pairing` | Two such systems for the same pairing give a nowhere-zero 3-flow, with no condition on the other edges. |
| `aligned_iff` | For chosen terminal signs, the unused edges supply the third unit of divergence exactly when every cut bound holds. |
| `forest_load_two` | In a forest where each edge lies on at most two paths, the paths can be directed to cross shared edges in opposite directions. |
| `girth_bound` | If every nonempty even edge set has at least `g` edges, common routings need `g \|O\| ≤ 2 \|E\|`. |
| `orientation_iff`, `euler_orientation` | Orientations with prescribed divergence, including Euler orientations. |
| `threeFlow_of_modThree` | An orientation with divergences divisible by 3 gives an integer nowhere-zero 3-flow. |

The proof of `forest_load_two` differs from the written one: it takes an Euler orientation of the virtual edges together with the forest edges used once, instead of the midpoint argument.

## Not formalized

- Obtaining the two path systems from 4-edge-connectivity.
- The phase test under a cut-support promise, the elimination of common pairs when other pairs differ, forest transfer between components and the exact test with exceptional phases.
- The projective plane example.
- The [hardness of aligned completion](ALIGNED-COMPLETION-HARDNESS.md).

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/`, both permanent branches and upstream issues and pull requests. We found no Lean for these statements.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean formalization with Claude.
