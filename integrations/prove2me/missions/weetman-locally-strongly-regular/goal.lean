import Definitions.Def_Prove2MeWeetmanLocal

open scoped Classical

open Prove2MeWeetmanLocal

theorem Prove2MeWeetmanLocal.finite_of_local_mu_one {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (v k l : ℕ) (hl : 0 < l)
    (h : ∀ x, localParams (G.induce (G.neighborSet x)) v k l) :
    Finite V := by sorry
