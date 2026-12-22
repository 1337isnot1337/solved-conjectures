import Conjectures.EightCyclePlaneBounds
import Conjectures.EightCycleQuadSupply

/-! At and below the fourth-root threshold the obstruction is bounded
by a constant. Everywhere below the cube-root threshold we obtain the
upper estimate at the scale 1+d⁴/n. -/

namespace EightCycle.Quad
open Finset Filter
open scoped Classical
noncomputable section

variable {C α c : ℝ}

theorem fourth_root (hC : 0 < C) (ha : 0 < α) (ht : α ≤ 1/4) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m:ℝ) ≤ C*n*(n:ℝ)^α → ∃ h : ℕ, AtMost n m h ∧ (h:ℝ) ≤ K := by
  have pos := zero_lt_one.trans_le (Plane.factor_ge C)
  refine ⟨(6*Plane.factor C)^4,by positivity,?_⟩
  filter_upwards [Plane.choose hC ha (by linarith)] with n hn
  obtain ⟨k,j,p⟩ := hn
  intro m hm
  exact ⟨_,sparse_constant p.live p.fits p.space (p.edges m hm),Plane.fixed_cap p ht⟩

theorem sparse_upper (hc : 0 < c) (hC : 0 < C) (ha : 0 < α) (ht : α < 1/3) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      c*n*(n:ℝ)^α ≤ m → (m:ℝ) ≤ C*n*(n:ℝ)^α →
      ∃ h : ℕ, AtMost n m h ∧ (h:ℝ) ≤ K*(1+((m:ℝ)/n)^4/n) := by
  rcases le_or_gt α (1/4) with small|big
  · obtain ⟨K,hk,base⟩ := fourth_root hC ha small
    refine ⟨K,hk,?_⟩
    filter_upwards [base] with n hn
    intro m _ hm
    obtain ⟨h,a,b⟩ := hn m hm
    exact ⟨h,a,b.trans (le_mul_of_one_le_right hk.le
      (le_add_of_nonneg_right (by positivity)))⟩
  obtain ⟨K,hk,bound⟩ := Plane.growing_cap hc hC big ht
  refine ⟨K,hk,?_⟩
  filter_upwards [Plane.choose hC ha ht] with n hn
  obtain ⟨k,j,p⟩ := hn
  intro m low high
  exact ⟨_,sparse_thin p.live p.fits p.space (p.edges m high),bound p low⟩

end
end EightCycle.Quad
