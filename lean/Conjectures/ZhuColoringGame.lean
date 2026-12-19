import Conjectures.ZhuColoringGame.BobMain

/-!
# Arbitrarily long losing intervals in the vertex coloring game

Formalization of `results/zhu-coloring-game/reversal.md`: for `6 ≤ k < L` there is a finite
connected simple graph `G` with `χ(G) = χ_g(G) = k` on which Bob wins the vertex coloring game
with every palette size `ℓ`, `k < ℓ ≤ L`.

The game (`Conjectures/ZhuColoringGame/Game.lean`): the board starts empty and Alice moves
first; a move colors a blank vertex with a color of `Fin ℓ` absent from its colored neighbours;
Alice wins when every vertex is colored, Bob as soon as a blank vertex has no available color.
Winning strategies are the inductive predicates `AliceWinsIn` / `BobWinsIn`.  The graph is
`Gr k (L - 4)` (`Conjectures/ZhuColoringGame/Graph.lean`), the construction of Section 5.
-/

namespace ZhuColoringGame

/-- All properties of the explicit graph `Gr k (L - 4)`. -/
theorem gr_reversal (k L : ℕ) (hk : 6 ≤ k) (hkL : k < L) :
    (Gr k (L - 4)).Connected ∧ (Gr k (L - 4)).chromaticNumber = k ∧
      gameChromaticNumber (Gr k (L - 4)) = k ∧
      ∀ ℓ : ℕ, k < ℓ → ℓ ≤ L → BobWins (Gr k (L - 4)) ℓ ∧ ¬ AliceWins (Gr k (L - 4)) ℓ := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨gr_connected, chromaticNumber_Gr hk, gameChromaticNumber_Gr hk, fun ℓ h1 h2 => ?_⟩
  have hb : BobWins (Gr k (L - 4)) ℓ := bobWins_Gr hk h1 (by omega)
  exact ⟨hb, (bobWins_iff_not_aliceWins ℓ).mp hb⟩

/-- **Main theorem.** For `6 ≤ k < L` there is a finite connected simple graph `G` with
`χ(G) = χ_g(G) = k` on which Bob wins the coloring game with every palette size `ℓ`,
`k < ℓ ≤ L`.  (A decidable-equality instance on the vertex type is part of the data because
the board update `Function.update` uses it; the game does not depend on which instance.) -/
theorem zhu_reversal (k L : ℕ) (hk : 6 ≤ k) (hkL : k < L) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V), G.Connected ∧ G.chromaticNumber = k ∧
      gameChromaticNumber G = k ∧ ∀ ℓ : ℕ, k < ℓ → ℓ ≤ L → BobWins G ℓ ∧ ¬ AliceWins G ℓ :=
  ⟨Vx k (L - 4), inferInstance, inferInstance, Gr k (L - 4), gr_reversal k L hk hkL⟩

/-- The game does not depend on the decidable-equality instance on the vertex type. -/
theorem aliceWins_inst_indep {V : Type*} (G : SimpleGraph V) (i j : DecidableEq V) (n : ℕ) :
    @AliceWins V G i n ↔ @AliceWins V G j n := by
  rw [Subsingleton.elim i j]

theorem bobWins_inst_indep {V : Type*} (G : SimpleGraph V) (i j : DecidableEq V) (n : ℕ) :
    @BobWins V G i n ↔ @BobWins V G j n := by
  rw [Subsingleton.elim i j]

theorem gameChromaticNumber_inst_indep {V : Type*} (G : SimpleGraph V) (i j : DecidableEq V) :
    @gameChromaticNumber V G i = @gameChromaticNumber V G j := by
  rw [Subsingleton.elim i j]

end ZhuColoringGame

