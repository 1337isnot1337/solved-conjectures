import Definitions.Def_Prove2MeErdosHajnalSetMappingUpperBound

open Prove2MeErdosHajnalSetMappingUpperBound

open scoped BigOperators

theorem Prove2MeErdosHajnalSetMappingUpperBound.matching_sufficient_condition (n h q : ℕ) (h₂ : 2 ≤ h) (hn : h ≤ n) (hq : 2 ≤ q)
    (H : (n.choose (h-1) : ℝ)*(((n-h+1)*q).choose (h+1) : ℝ)*
      Real.exp (-((h+1 : ℕ) : ℝ)*((2^(h-1)-h : ℕ) : ℝ)/q) < 1) :
    ∃ f : Finset (Fin n) → Fin q, Covers f h := by sorry
