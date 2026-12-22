import Conjectures.FourierListDensity
import Conjectures.FourierListLog

namespace FourierDim.Hidden
open Real Finset
noncomputable section

variable {Y : Type} [Fintype Y] [DecidableEq Y] {q : ℕ}

theorem average (hq : 0 < q) {Q : Y → ℝ} (h : ∀ x, 0 ≤ Q x)
    (hs : ∑ y, Q y = 1) (y : Y) :
    ∑ w, K q y w * density Q w ≤ 1 + (Fintype.card Y:ℝ)*Q y/q := by
  let : Nonempty Y := ⟨y⟩
  have hn : 0 < (Fintype.card (Fin q → Y) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α:=Fin q → Y)
  rw [K_apply q y (density Q)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
      (fun w _ => density_update y w i h))) (by positivity)) ?_
  simp only [sum_add_distrib,density_sum hq hs,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin]
  field_simp
  exact le_of_eq (by ring)

theorem average_log (hq : 0 < q) {Q : Y → ℝ} (h : ∀ x, 0 ≤ Q x)
    (hs : ∑ y, Q y = 1) (y : Y) (hy : 0 < Q y) :
    ∑ w, K q y w * log (density Q w) ≤ log (1 + (Fintype.card Y:ℝ)*Q y/q) := by
  let B := 1 + (Fintype.card Y:ℝ)*Q y/q
  have hb : 0 < B := by unfold B; positivity
  have le (w : Fin q → Y) : K q y w * log (density Q w) ≤
      K q y w * (log B + density Q w * B⁻¹ - 1) := by
    rcases (K_nonneg q y w).eq_or_lt with zz|hp
    · simp only [← zz,zero_mul,le_refl]
    rw [← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (log_tangent (density_pos h hp hy) hb) hp.le
  refine (sum_le_sum (s:=univ) (fun w _ => le w)).trans ?_
  have u : (∑ w, K q y w * density Q w) * B⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hb,one_mul]
    exact average hq h hs y
  simp only [mul_sub,mul_add,mul_one,← mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,K_sum hq,one_mul]
  change log B + _ - _ ≤ log B
  linarith only [u]

end
end FourierDim.Hidden
