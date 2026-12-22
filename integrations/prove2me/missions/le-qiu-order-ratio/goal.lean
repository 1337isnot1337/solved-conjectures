import Definitions.Def_Prove2MeCyclicOrders

open scoped Classical
open Filter Topology

open Prove2MeCyclicOrders

theorem Prove2MeCyclicOrders.maximizers (n : ℕ) (hn : 10 ≤ n) (A : Finset (ZMod n))
    (t h : ℕ) (ha : orders A t h)
    (hm : ∀ B : Finset (ZMod n), ∀ u v : ℕ, orders B u v → u*h ≤ t*v) :
    ∃ a b : ZMod n, a ≠ b ∧ A = {a,b} ∧ ∀ x : ZMod n, ∃ j : ℕ, j • (b-a) = x := by sorry
