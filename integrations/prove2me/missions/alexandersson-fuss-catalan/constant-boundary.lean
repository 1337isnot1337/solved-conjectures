import Definitions.Def_Prove2MeAlexanderssonFussCatalanSimpleRoots

open Prove2MeAlexanderssonFussCatalanSimpleRoots

open scoped BigOperators

theorem Prove2MeAlexanderssonFussCatalanSimpleRoots.constant_boundary (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    enumerator m n n = Polynomial.C (((m*n+1).choose n : ℝ)/(m*n+1)) := by sorry
