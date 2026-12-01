import Definitions.Def_Prove2MeRossiPermutohedron

open Prove2MeRossiPermutohedron

open scoped BigOperators

theorem Prove2MeRossiPermutohedron.positive_root_distribution (n : ℕ) (_hn : 3 ≤ n) :
    (characteristic n).natDegree=n ∧
    (∀ t : ℝ, (characteristic n).IsRoot t → 0 < t) ∧
    {t : ℝ | (characteristic n).IsRoot t}.ncard=n ∧
    {t : ℝ | (characteristic n).IsRoot t ∧ 0<t ∧ t<1}.ncard=n-2 ∧
    (characteristic n).IsRoot 1 ∧
    {t : ℝ | (characteristic n).IsRoot t ∧ 1<t}.ncard=1 := by sorry
