# Lean formalization of the losing-interval theorem

The module `Conjectures.ZhuColoringGame` formalizes the whole theorem of [the written proof](reversal.md), for every $k$ and $L$ with $6\le k\lt L$. The final statement is `ZhuColoringGame.zhu_reversal`. It says that some finite connected simple graph $G$ has $\chi(G)=\chi_g(G)=k$, and that Bob wins the vertex coloring game on $G$ with every palette size $\ell$ such that $k\lt\ell\le L$. Alice does not win with these palettes either.

**Lean excerpt**

```lean
theorem zhu_reversal (k L : ℕ) (hk : 6 ≤ k) (hkL : k < L) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V), G.Connected ∧ G.chromaticNumber = k ∧
      gameChromaticNumber G = k ∧ ∀ ℓ : ℕ, k < ℓ → ℓ ≤ L → BobWins G ℓ ∧ ¬ AliceWins G ℓ
```

The graph is explicit: `ZhuColoringGame.gr_reversal` proves the same properties for the graph `Gr k (L - 4)` of Section 5. The intermediate results are:

- `aliceWins_k`: Alice wins with $k$ colors (Sections 2 and 5).
- `chromaticNumber_Gr`: the chromatic number is $k$.
- `gameChromaticNumber_Gr`: the game chromatic number is $k$.
- `bobWins_Gr`: Bob wins with $n$ colors whenever $k+1\le n\le h+4$, where $h=L-4$ is the tree height (Sections 3, 4 and 5).

## What the definitions model

The game is defined in [`Game.lean`](../../lean/Conjectures/ZhuColoringGame/Game.lean).

- **Positions:** a position is a partial coloring `V → Option (Fin ℓ)`.
- **Moves:** a legal move colors a blank vertex with a color that none of its colored neighbours has.
- **Outcome:** the board starts empty and Alice moves first. Alice wins when every vertex is colored. Bob wins as soon as some blank vertex has no available color.
- **Strategies:** winning strategies are the inductive predicates `AliceWinsIn` and `BobWinsIn`. Their constructors mean the following:
  - a finished board for Alice, or a blocked board for Bob;
  - one good move by the player to move;
  - for the opponent, a good answer to every legal move.

  `AliceWins G ℓ` and `BobWins G ℓ` are these predicates on the whole vertex set, from the empty board, with Alice to move.
- **Game chromatic number:** `gameChromaticNumber G` is the least $\ell$ for which `AliceWins G ℓ` holds.
- **Chromatic number:** this is Mathlib's `SimpleGraph.chromaticNumber`.
- **Decidable equality:** the vertex type carries a decidable-equality instance because the board update uses `Function.update`. The game does not depend on which instance is used: `aliceWins_inst_indep`, `bobWins_inst_indep` and `gameChromaticNumber_inst_indep` prove this, because `DecidableEq V` is a subsingleton. The existential in `zhu_reversal` asserts properties of one explicit graph, `Gr k (L - 4)` on its derived instance, through `gr_reversal`.
- **Determinacy:** `bobWins_iff_not_aliceWins` is proved. Exactly one player has a winning strategy, so the inductive notion is not vacuous.

The construction is in [`Graph.lean`](../../lean/Conjectures/ZhuColoringGame/Graph.lean). It contains:

- three copies of the board $F$;
- in each copy, $2k$ complete binary trees of height $h$, whose leaves are the fourteen-vertex gadgets;
- the hub $z$;
- two cliques of order $k-1$.

Every strategy in the written proof is proved in Lean, with no hypotheses left over:

| Part of the written proof | Lean files |
| --- | --- |
| Alice's defenses of Sections 2.1 and 2.2 | [`Alice21.lean`](../../lean/Conjectures/ZhuColoringGame/Alice21.lean), [`Alice22.lean`](../../lean/Conjectures/ZhuColoringGame/Alice22.lean) |
| The opening analysis of Section 2.3 | [`AliceOpen.lean`](../../lean/Conjectures/ZhuColoringGame/AliceOpen.lean) |
| Section 5 for Alice | [`AliceMain.lean`](../../lean/Conjectures/ZhuColoringGame/AliceMain.lean) |
| Bob's control phase, Section 3.1 | [`BobCount.lean`](../../lean/Conjectures/ZhuColoringGame/BobCount.lean), [`BobND.lean`](../../lean/Conjectures/ZhuColoringGame/BobND.lean), [`BobCtrl.lean`](../../lean/Conjectures/ZhuColoringGame/BobCtrl.lean) |
| The choice of the unused color and the tree | [`BobEnd.lean`](../../lean/Conjectures/ZhuColoringGame/BobEnd.lean) |
| The descent, Section 3.2 | [`BobDesc.lean`](../../lean/Conjectures/ZhuColoringGame/BobDesc.lean) |
| The leaf attack, Section 4 | [`BobLeaf.lean`](../../lean/Conjectures/ZhuColoringGame/BobLeaf.lean) |
| Section 5 for Bob, including the case where Alice does not open at $z$ | [`BobMain.lean`](../../lean/Conjectures/ZhuColoringGame/BobMain.lean) |

The control-phase counting in [`BobCtrl.lean`](../../lean/Conjectures/ZhuColoringGame/BobCtrl.lean) is made exact with a potential. Write $K$ for the number of nonzero colors on the controls, $O$ for the number of touched non-controls and $C$ for the number of colored controls. The potential is

```math
2K+O+2d\le C+2r,
```

where $d$ records an Alice deviation on the controls and $r$ records Bob's possible new color under rule 1.

## Coverage

The theorem is fully covered: every $k\ge 6$ and every $L\gt k$, for unrestricted play on the stated graph.

The Lean statement does not cover the vertex count $90k\cdot 2^h+2k-7$ or the optional checks of [`check_reversal.py`](check_reversal.py). Neither is needed for the theorem.

## Verification

- `lake build Conjectures.ZhuColoringGame` succeeds under the pinned toolchain. Each file also compiles with `-DwarningAsError=true`, so the Lean elaborator reports no warnings. Lake still prints two non-fatal import notices: `Graph.lean` imports `Mathlib.Tactic.DeriveFintype` and `Mathlib.Data.List.GetD`, which are marked as designed for the module system. `-DwarningAsError=true` does not cover these notices.
- The module has no `sorry`, `admit`, custom axiom, `native_decide`, `implemented_by` or `extern`. The source imports only narrow Mathlib modules.
- `scripts/verify_lean.sh` audits `ZhuColoringGame.zhu_reversal` and `ZhuColoringGame.gr_reversal`. Both depend only on `propext`, `Classical.choice` and `Quot.sound`.

The written proof itself has still received no independent mathematical review. The Lean proof is a kernel-checked substitute for the theorem as stated, but it is not counted as a review.

[Lean source](../../lean/Conjectures/ZhuColoringGame.lean)
