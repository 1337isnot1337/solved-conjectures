-- Prove2Me statement interface only. The proof is linked in SUPPORT.md.
-- https://prove2.me/theorems/54a44cd6-c49a-5b87-8c4b-97722ea6ed43?view=graph (Apache-2.0).
import Definitions.Def_Prove2MeErdos23VegaTemplate

open Prove2MeErdos23VegaTemplate

theorem Prove2MeErdos23VegaTemplate.badMass_le_of_sparse_crown {V : Type*} [Fintype V] (G : SimpleGraph V)
    (label : V → Label) (rank : V → ℕ) (hrank : Function.Injective rank)
    (hG : ∀ u v, G.Adj u v ↔ (Forward (label u) (label v) (rank u) (rank v) ∨
      Forward (label v) (label u) (rank v) (rank u)))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v = 1)
    (he : badMass G w (fun _ => true) ≤ 19/100) :
    ∃ c : V → Bool, badMass G w c ≤ 1/25 := by sorry
