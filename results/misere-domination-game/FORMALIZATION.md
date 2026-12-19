# Lean formalization of the misère domination game on paths and cycles

The final statement is `MisereDominationGame.misere_domination_paths_and_cycles`. It proves, for every order, the winner classification stated in the [landing page](README.md) and in [the proof](PROOF.md):

- on the path of order $n \ge 1$ the second player wins exactly when $n = 1$, $n = 5$ or $n \equiv 2 \pmod 4$;
- on the cycle of order $n \ge 3$ the first player wins exactly when $n = 4$, $n = 8$, or $n \ge 13$ and $n \equiv 1 \pmod 4$.

**Lean excerpt**

```lean
theorem misere_domination_paths_and_cycles :
    (∀ n, 1 ≤ n → (¬ FirstPlayerWins (pathGraph n) ↔ (n = 1 ∨ n = 5 ∨ n % 4 = 2))) ∧
    (∀ n, 3 ≤ n → (FirstPlayerWins (cycleGraph n) ↔ (n = 4 ∨ n = 8 ∨ (13 ≤ n ∧ n % 4 = 1))))
```

The two halves are also available separately as `path_secondPlayerWins_iff` (equivalently `path_firstPlayerWins_iff`) and `cycle_firstPlayerWins_iff`. The graphs are Mathlib's `SimpleGraph.pathGraph n` and `SimpleGraph.cycleGraph n` on `Fin n`.

## The game model

The game is defined on any finite simple graph, independent of paths or cycles. A state is the `Finset` $U$ of still-undominated vertices. A move chooses a vertex $v$ whose closed neighbourhood $N[v]$ meets $U$, so the move dominates at least one new vertex, and leads to $U \setminus N[v]$. `MoverWins G U` is defined by well-founded recursion on the size of $U$: the player to move wins if no move is available (under the misère convention the player who made the last move loses), or if some legal move leads to a state where the opponent does not win. `FirstPlayerWins G` is `MoverWins G Finset.univ`. Already-played vertices are not tracked separately because a played vertex has its whole closed neighbourhood dominated and can never be legal again, which is the reduction used at the start of the written proof.

## What is proved along the way

- `HA` and `HB` (module `Positions`) prove an equivalent summary-coordinate form of the written proof's outcome rule for every finite multiset of heaps of octal game 0.337. Each heap contributes a summary (total size, number of virtual piles, total virtual weight and the largest shifted peak, stored as the maximum of $2c-t+4$); `isP` is the P-position criterion in these coordinates, and options are given by the Lean move relation `Opt`. No Lean theorem restates `isP` in the three-case wording of PROOF.md, and `HA`/`HB` reach the graph game only through `path_state`. `HA` says that no option of a P-position is P. `HB` says that every N-position with at least one token has a P option.
- `path_state` (module `Path`) is the game-tree reduction: for every undominated set of a path whose padded Boolean encoding is a union of bordered runs (the `Valid` predicate), `MoverWins (pathGraph n) U ↔ ¬ isP (summ (toPad U))`. This covers every position reachable after the first move on a path or a cycle.
- `cycle_first_move` uses rotation to show that all first moves on a cycle are equivalent. `cycle_path_agree` shows that, after the first move, cycle and path neighbourhoods agree on the remaining undominated vertices. The cycle position is therefore a single bordered run of length $n - 3$.
- `isP_single`, `path_no_endpoint`, `path_no_split` and `path_witness` (module `Arith`) do the final arithmetic over all $n$, not just a finite range.

## Coverage and scope

The module covers the complete path-and-cycle classification for every order. It does not formalize the periodicity disproof in [PERIODICITY.md](PERIODICITY.md), the exact misère quotient, or the follow-up results on sums of cycles. The heap formula is proved for arbitrary multisets of heaps in summary form, but its connection to the game is formalized only for path positions. The arbitrary-tree clause of the source question remains open and is not addressed. The case $n = 0$ is excluded, matching the written statement.

The proofs use no `sorry`, custom axioms or `native_decide`. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `misere_domination_paths_and_cycles` and `path_state`.

[Lean source (main file)](../../lean/Conjectures/MisereDominationGame.lean) · [supporting modules](../../lean/Conjectures/MisereDominationGame/)
