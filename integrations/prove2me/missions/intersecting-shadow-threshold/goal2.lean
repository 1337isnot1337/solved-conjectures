import Definitions.Def_Prove2MeIntersectingShadows

open Prove2MeIntersectingShadows

theorem Prove2MeIntersectingShadows.constant_degree (t j w : ℕ) (hj : 1 ≤ j) (hjt : j < t) :
    let k := t+w+1
    let C := (t+2*w+2).choose k
    let g := ratio t j w
    let K := bad (2*C*k) k t j g
    C ≤ K ∧ K < 2*C ∧ ∀ n : ℕ, 2*C*k ≤ n → bad n k t j g = K := by sorry
