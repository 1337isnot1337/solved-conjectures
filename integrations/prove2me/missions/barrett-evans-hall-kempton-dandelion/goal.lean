import Definitions.Def_Prove2MeDandelionConnectivity

open Prove2MeDandelionConnectivity

open scoped BigOperators

theorem Prove2MeDandelionConnectivity.sharp_connectivity_sum (n : ℕ) (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hC : Gᶜ.Connected) :
    connectivitySum (by omega : 2 ≤ n) (dandelion n) ≤ connectivitySum (by omega : 2 ≤ n) G ∧
    (connectivitySum (by omega : 2 ≤ n) G = connectivitySum (by omega : 2 ≤ n) (dandelion n) ↔
      GeneralizedDandelion G ∨ GeneralizedDandelion Gᶜ) := by sorry
