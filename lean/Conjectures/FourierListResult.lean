import Conjectures.FourierListAverage
import Conjectures.FourierListEstimate

namespace FourierDim
open Real Finset Filter
noncomputable section

theorem K_bound {Y : Type} [Fintype Y] [DecidableEq Y] {q : ℕ} (hq : 0 < q)
    {Q : Y → ℝ} (h : ∀ x, 0 ≤ Q x) (hs : ∑ y, Q y = 1) :
    KL (fun w => ∑ y, Q y * K q y w) (fun _ => (Fintype.card (Fin q → Y) : ℝ)⁻¹) ≤
    ∑ y, Q y * log (1 + (Fintype.card Y : ℝ)*Q y/q) := by
  simp only [KL,Hidden.density_eq,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum]
  rcases (h y).eq_or_lt with he | hp
  · simp only [← he,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (Hidden.average_log hq h hs y hp) hp.le

theorem hidden_list (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {q : ℕ},
      Fintype.card Y = n → 0 < q → (n:ℝ)^(0.495:ℝ) ≤ q → ∀ (P Q : Y → ℝ),
      (∀ y, 0 ≤ P y) → ∑ y, P y = 1 → (∀ y, 0 ≤ Q y) → ∑ y, Q y = 1 →
      (∀ y, 0 < Q y → 0 < P y) → (∀ y, P y ≤ C * (n:ℝ)^(-0.506:ℝ)) →
      KL (fun w => ∑ y, Q y * K q y w) (fun _ => (Fintype.card (Fin q → Y) : ℝ)⁻¹) ≤
        (n:ℝ)^(-0.00025:ℝ) + (1-0.0000625)*KL Q P := by
  filter_upwards [Hidden.eventually_scale C] with n h Y f d q eq hq qlo P Q hp ps hx hs hsupp cap
  subst n
  exact (K_bound hq hx hs).trans
    (h.estimate (by exact_mod_cast hq) qlo hp ps hx hs hsupp cap)

end
end FourierDim
