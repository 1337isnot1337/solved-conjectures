import Conjectures.EightCycleSparseRange

/-! Combining the path bound and examples at the same integer
order and edge count, uniformly throughout any fixed density window. -/

namespace EightCycle
open Finset Filter
open scoped Classical
noncomputable section

theorem sparse_of_boundary (ex : Boundary.Examples)
    {c C α : ℝ} (hc : 0 < c) (hC : 0 < C)
    (ha : 0 < α) (ht : α ≤ 1/3) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      c*n*(n:ℝ)^α ≤ m → (m:ℝ) ≤ C*n*(n:ℝ)^α →
      Forces n m (a*(1+((m:ℝ)/n)^4/n)) ∧
      ∃ h : ℕ, Quad.AtMost n m h ∧ (h:ℝ) ≤ b*(1+((m:ℝ)/n)^4/n) := by
  obtain ⟨a,pa,low⟩ := sparse_lower_cubic (le_max_left (1:ℝ) (C^3))
  obtain ⟨b,pb,upper⟩ := sparse_range ex hc hC ha ht
  refine ⟨a,b,pa,pb,?_⟩
  filter_upwards [upper,eventually_ge_atTop 1] with n cap hn
  intro m lo hi
  have pos : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) lo
  exact ⟨low n m (by exact_mod_cast pos)
    (cubic_range hC ht (by exact_mod_cast hn) hi),cap m lo hi⟩

end
end EightCycle
