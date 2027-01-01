# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3950) with Claude Sonnet 5.6.

**Status: partial.** [`ReedSubstitution.lean`](../../lean/Conjectures/ReedSubstitution.lean) checks colour reduction and uniform replacement in the [earlier substitution argument](PROOF.md). Reed’s conjecture remains open. The theorem on sufficiently large substitutions in [the main result](modules.md) remains outside Lean.

## Definitions

`subst Q H` substitutes the graph `H i` for each vertex `i` of `Q`. `IsChromatic G k` says that `k` is the chromatic number of `G`. `Reed G` says that `G` can be coloured with `⌈(Δ + 1 + ω)/2⌉` colours, written `(Δ + ω + 2) / 2`.

## Checked statements

Colour reduction allows different graphs at different vertices. It assumes each module has the indicated finite chromatic number. For the uniform statements, `Q[H]` replaces every vertex of a finite quotient `Q` by a copy of the same finite graph `H`. Its clique proxy replaces each vertex by a clique on `χ(H)` vertices.

| Theorem | Statement |
| --- | --- |
| `ReedSubstitution.colorable_subst_iff` | `Q[H]` and the clique blow-up with sizes `χ(H i)` are colourable with the same numbers of colours. |
| `ReedSubstitution.two_mul_chromatic_le` | `2 χ ≤ n + ω` for a graph on `n` vertices. |
| `ReedSubstitution.maxDegree_subst` | If both `Q` and `H` are nonempty and `n` is the order of `H`, then `Δ(Q[H]) = Δ(H) + n Δ(Q)`. |
| `ReedSubstitution.cliqueNum_subst` | `ω(Q[H]) = ω(Q) ω(H)`, including when either graph is empty. |
| `ReedSubstitution.reed_subst` | Suppose both `Q` and `H` are nonempty and `ω(Q) ≤ Δ(Q)`. If the clique proxy satisfies Reed’s bound, then so does `Q[H]`. |
| `ReedSubstitution.reed_subst_of_connected` | Suppose `H` is nonempty and `Q` is connected and noncomplete. If the clique proxy satisfies Reed’s bound, then so does `Q[H]`. |

The module also proves the greedy bound `χ ≤ Δ + 1` and `ω ≤ Δ` for connected graphs which are not complete.

## Not formalized

- The bound for clique blow-ups of claw-free graphs, due to King and Reed, so the corollary for claw-free quotients is not derived.
- The polynomial-time colouring, complete joins, the local Reed comparison and minimal counterexamples.
- The [sufficiently large substitutions](modules.md), the [explicit cutoff](cutoff.md) and the finite-cone results.

## Existing Lean search

On 31 December 2026 we searched the shared `lean` package and `integrations/` on `main` and `research`, and Mathlib at the pinned revision, for Reed's bound under graph substitution and for the greedy colouring bound. No formalization of these statements was found. The module uses Mathlib and new code only.

## Checks

The module builds with warnings as errors, and `scripts/verify_lean_target.py` passes on the theorems above: only `propext`, `Classical.choice` and `Quot.sound`, with stock-kernel replay. No independent review of the statements has been made.
