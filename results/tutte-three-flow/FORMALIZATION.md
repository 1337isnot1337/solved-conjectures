# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3962) with Claude Sonnet 5.6.

[`ThreeFlowRoutings.lean`](../../lean/Conjectures/ThreeFlowRoutings.lean) checks part of the [written proof](PROOF.md). The status is partial and the conjecture remains open.

## Definitions

A finite multigraph is a map `ends` from edges to pairs of vertices. `div` is the divergence of an integer function on an edge set, `IsThreeFlow` is a nowhere-zero integer 3-flow (nonzero values of absolute value at most 2 with zero divergence), and `Routings` is two edge-disjoint systems of paths for one pairing of the odd vertices. A path from `p` to `q` is an edge set with a unit orientation of divergence `+1` at `p` and `-1` at `q`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `common_pairing` | Two mutually edge-disjoint systems of paths for the same pairing of the odd vertices give a nowhere-zero 3-flow. No condition is needed on the unused edges. |
| `aligned_iff` | For two routings of the same pairing, choose opposite signs at the ends of each pair. The unused edges supply the third unit of divergence exactly when every cut bound holds. |
| `forest_load_two` | In a forest where each edge lies on at most two paths, the paths can be directed to cross shared edges in opposite directions. |
| `girth_bound` | If every nonempty even edge set has at least `g` edges, common routings need `g \|O\| ≤ 2 \|E\|`. |
| `augment` | For a balanced target, the closed-set inequalities, the allowed-value conditions and a starting assignment with the prescribed congruences give an assignment with exactly the target divergence. |
| `orientation_iff`, `euler_orientation` | Orientations with prescribed divergence, including Euler orientations. |
| `threeFlow_of_modThree` | An orientation with divergences divisible by 3 gives an integer nowhere-zero 3-flow. |

For `forest_load_two`, Lean takes an Euler orientation of the virtual edges together with the forest edges used once. The written proof uses a midpoint argument.

## Not formalized

- The spanning-tree argument that 4-edge-connectivity guarantees two edge-disjoint path systems whose pairings of the odd vertices may differ.
- The phase test under a cut-support promise, the elimination of common pairs when other pairs differ, forest transfer between components and the exact test with exceptional phases.
- The incidence graph of the projective plane of order four. It is 5-edge-connected and has a 3-flow, but its girth rules out two edge-disjoint routings of any one pairing of the odd vertices.
- The [hardness of aligned completion](ALIGNED-COMPLETION-HARDNESS.md).

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/`, both permanent branches and upstream issues and pull requests. We found no Lean for these statements.

## Checks

The module builds with warnings as errors. The targeted check replays the module in the stock Lean kernel and permits only `propext`, `Classical.choice` and `Quot.sound`. A separate Lean check restated all 8 registered signatures and applied the submitted theorems to them. This checks the formal statements and leaves external refereeing of the written proof separate.
