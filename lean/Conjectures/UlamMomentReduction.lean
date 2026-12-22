import Conjectures.UlamMomentReduce

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

/-- Uniformly in the intermediate density window, the link size,
degree and codegree hypotheses give the costs used to sum the patterns. -/
theorem reduction (hk : 4 ≤ k) (hK : K+1=k) :
    ∀ᶠ n : ℕ in atTop, ∀ {m r : ℕ} {A : Link n} {R : Fin K → Fin n → Link n},
      0 < m → Window k n m → (r:ℝ) ≤ 20*log n → Regime k m A R →
      ∃ u₀ v₀ u v γ β, Budget A R r u₀ v₀ u v γ β ∧
        let ρ := (A.card:ℝ)/(s m)^2
        let U := (n:ℝ)^(2*K)*u₀*∏ i, u i
        let V := (n:ℝ)^K*v₀*∏ i, v i
        let W := U*γ
        0 ≤ U ∧ U ≤ (1000000:ℝ)^K/(ρ*μ k n m) ∧
        0 ≤ V ∧ V ≤ (n:ℝ)^(-a k/3) ∧ 0 ≤ W ∧ W ≤ (n:ℝ)^(-a k/3) ∧
        β*(n:ℝ)^(a k/5) ≤ 1 ∧ ∀ i, c/4*(n:ℝ)^(1-b k) ≤ (rows (R i)).card := by
  filter_upwards [eventually_units hk] with n q
  intro m r A R hm win hr h
  have z := q hm win hr
  obtain ⟨j,budget⟩ := h.budget z hK
  have bp := z.bp
  have sp := z.sp
  have dp := h.density_pos z
  have lp := z.lp
  have np := z.np
  have pu : 0 ≤ (∏ _i : Fin K, 1000000/(B n m)^2) :=
    prod_nonneg fun _ _ => by positivity
  have pv : 0 ≤ ∏ i, colCost k n m j i :=
    prod_nonneg fun _ _ => by unfold colCost; positivity
  refine ⟨_,_,_,_,_,_,budget,by positivity,(z.row_formula hK A).le,
    by positivity,h.single_decay z hK j,by positivity,h.double_decay z hK,?_,h.row_bound z⟩
  rw [← rpow_add np,neg_add_cancel,rpow_zero]

end
end Ulam.Moment
