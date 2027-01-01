# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3960) with Claude Sonnet 5.6.

[`EndpointLifts.lean`](../../lean/Conjectures/EndpointLifts.lean) checks the transfer results and cyclic criterion in the [written proof](PROOF.md). The other notes in this folder are not formalized, so the status is partial. The conjecture itself remains open.

## Definitions

- `Colours A`: two sets of right steps in a group `A`, each closed under inverses. Colour `true` is the written `L` and `false` is `R`.
- `Alt S c l`: consecutive entries of the list `l` differ by steps whose colours alternate, starting with `c`.
- `Cycle S δ H l`: `l` lists the set `H` without repetition, has even length, alternates, and closes with a step of colour `δ`.
- `SpanningPath A G k`: the group `A` acts on the graph `G` by automorphisms, the pairs `(a, i)` correspond to the vertices `a • v i`, and `v 0, …, v (k + 1)` is a path. The correspondence says that the action is free and the path meets each orbit once. Its `colours` are the two terminal colour sets.

## Checked statements

| Theorem | Written statement |
| --- | --- |
| `SpanningPath.hamiltonian_path`, `SpanningPath.hamiltonian_cycle` | Given a path through the orbit representatives, an alternating list of all group elements without repetition gives a Hamiltonian path. An alternating cycle on the group gives a Hamiltonian cycle. |
| `extend` | Colour-preserving subgroup extension. |
| `seed`, `involution_seed` | The two seeds: index two, and two different involutions. |
| `abelian_cycle`, `elementary_cycle` | The abelian and elementary abelian consequences. |
| `common_steps` | Common steps generating an abelian group give an alternating spanning path. |
| `one_involution` | One available involution. |
| `index_two`, `two_generators` | Index-two path transfer and its two-generator case. |
| `directed_path` | The directed Hamilton path in a finite abelian Cayley digraph (Holsztyński–Strube). |
| `matching` | With the given parity map on a cyclic group of even order at least four, an involution taking unit steps of either sign uses one sign on the even class and the opposite sign on the odd class. |
| `cyclic_criterion` | Let `M ≥ 4` be even and let `a` and `b` be natural numbers each coprime to `M`. On `ℤ/Mℤ`, the allowed `L` steps are exactly `±a` and the allowed `R` steps are exactly `±b`. This controller has an alternating spanning cycle if and only if `gcd(M, a + b) = 2` or `gcd(M, dist(a, b)) = 2`, where `dist` is the absolute difference. Failure rules out this controller cycle but leaves open whether the original graph has a Hamilton cycle. |

The path theorems for the group produce lists, which `SpanningPath.hamiltonian_path` turns into a Hamilton path of the graph.

## Not formalized

- The examples on `C_(2r)` times a cube, and the instance `a = 1`, `b = 5` of the cyclic obstruction.
- The [voltage interface criterion](VOLTAGE-INTERFACE-CAPACITY.md), the [two-stage lift](TWO-STAGE-LIFT.md), the [odd-controller obstruction](ODD-CONTROLLER-OBSTRUCTION.md), the [one-cut phase criterion](ONE-CUT-PHASE-PATH.md) and the [large neighbor orbit theorem](LARGE-SUBORBITS.md).

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package, `integrations/`, both permanent branches and upstream issues and pull requests. We found no Lean for these statements. Mathlib supplies Hamiltonian paths and cycles of graphs.

## Checks

The module builds with warnings as errors. The targeted check replays the module in the stock Lean kernel and permits only `propext`, `Classical.choice` and `Quot.sound`. A separate Lean check restated all 14 registered signatures and applied the submitted theorems to them. This checks the formal statements and leaves external refereeing of the written proof separate.
