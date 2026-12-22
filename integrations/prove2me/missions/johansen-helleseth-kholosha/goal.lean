import Definitions.Def_Prove2MeGoldTraceSum

open scoped Classical

open Prove2MeGoldTraceSum

theorem Prove2MeGoldTraceSum.gcd_invariance (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (F : Type*) [Field F] [Fintype F] [CharP F 2] (hF : Fintype.card F = 2^n) :
    goldSum F n k = goldSum F n (Nat.gcd n k) := by sorry
