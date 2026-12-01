import Definitions.Def_Prove2MeAlexanderssonFussCatalanSimpleRoots

open Prove2MeAlexanderssonFussCatalanSimpleRoots

open scoped BigOperators

theorem Prove2MeAlexanderssonFussCatalanSimpleRoots.simple_negative_roots (m n k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ c : ℝ, 0 < c ∧ ∃ r : Fin (min (k-1) (n-k-1)) → ℝ,
      StrictMono r ∧ (∀ i, r i < 0) ∧
      enumerator m n k=Polynomial.C c*Polynomial.X*(∏ i, (Polynomial.X-Polynomial.C (r i))) := by sorry
