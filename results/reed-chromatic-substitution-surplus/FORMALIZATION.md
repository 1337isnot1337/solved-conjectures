# Lean formalization

[`ReedSubstitution.lean`](../../lean/Conjectures/ReedSubstitution.lean) checks the colour reduction and the uniform replacement theorem of the [earlier substitution argument](PROOF.md). It is partial, and Reed's conjecture remains open. It does not check the theorem on sufficiently large substitutions in [the main result](modules.md).

## Definitions

`subst Q H` substitutes the graph `H i` for each vertex `i` of `Q`. `IsChromatic G k` says that `k` is the chromatic number of `G`. `Reed G` says that `G` can be coloured with `⌈(Δ + 1 + ω)/2⌉` colours, written `(Δ + ω + 2) / 2`.

## Checked statements

| Theorem | Statement |
| --- | --- |
| `ReedSubstitution.colorable_subst_iff` | `Q[H]` and the clique blow-up with sizes `χ(H i)` are colourable with the same numbers of colours. |
| `ReedSubstitution.two_mul_chromatic_le` | `2 χ ≤ n + ω` for a graph on `n` vertices. |
| `ReedSubstitution.maxDegree_subst`, `cliqueNum_subst` | `Δ(Q[H]) = Δ(H) + n Δ(Q)` with `n` the order of `H`, and `ω(Q[H]) = ω(Q) ω(H)`. |
| `ReedSubstitution.reed_subst` | If `ω(Q) ≤ Δ(Q)` and the clique blow-up of `Q` by `χ(H)` satisfies Reed's bound, then so does `Q[H]`. |
| `ReedSubstitution.reed_subst_of_connected` | The same for every connected quotient which is not complete. |

The module also proves the greedy bound `χ ≤ Δ + 1` and `ω ≤ Δ` for connected graphs which are not complete.

## Not formalized

- The bound for clique blow-ups of claw-free graphs, due to King and Reed, so the corollary for claw-free quotients is not derived.
- The polynomial-time colouring, complete joins, the local Reed comparison and minimal counterexamples.
- The [sufficiently large substitutions](modules.md), the [explicit cutoff](cutoff.md) and the finite-cone results.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for Reed's bound under graph substitution and for the greedy colouring bound. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3950) with Claude.
