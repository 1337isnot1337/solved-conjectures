-- Prove2Me statement interface only. The proof is linked in SUPPORT.md.
-- https://prove2.me/theorems/b620fb8e-fc21-5a3f-a09f-116ae594962d?view=graph (Apache-2.0).
import Definitions.Def_Prove2MeErdos23VegaTemplate

open Prove2MeErdos23VegaTemplate

theorem Prove2MeErdos23VegaTemplate.badMass_le_of_dense_triangleFree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v = 1)
    (he : 19/100 ≤ badMass G w (fun _ => true)) :
    ∃ c : V → Bool, badMass G w c ≤ 1/25 := by sorry
