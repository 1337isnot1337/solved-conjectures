import Conjectures.CompoundTraceLower

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

theorem ratios {x y D : ℝ} (h : 0 < D) (hx : D⁻¹ ≤ x ∧ x ≤ D)
    (hy : D⁻¹ ≤ y ∧ y ≤ D) :
    (D^2)⁻¹ ≤ x / y ∧ x / y ≤ D^2 := by
  have hp := (inv_pos.mpr h).trans_le hx.1
  rw [div_eq_mul_inv,sq,mul_inv]
  exact ⟨mul_le_mul hx.1 ((inv_le_inv₀ h ((inv_pos.mpr h).trans_le hy.1)).mpr hy.2)
    (inv_pos.mpr h).le hp.le,mul_le_mul hx.2 (by
      rw [inv_le_comm₀ ((inv_pos.mpr h).trans_le hy.1) h]
      exact hy.1) (by exact (inv_pos.mpr ((inv_pos.mpr h).trans_le hy.1)).le) h.le⟩

def Supports (E : I → I → ℝ) (k : Degree I) (s : ℝ) :=
  ∀ j : Degree I, s ^ j.val * rho E j ≤ s ^ k.val * rho E k

theorem supporting (h : Binary E b) (hk : 0 < rho E k) (hk0 : 0 < k.val) :
    ∃ s, (budget (Fintype.card I) b ^ 2)⁻¹ ≤ s ∧
      s ≤ budget (Fintype.card I) b ^ 2 ∧ Supports E k s := by
  let p := k.val-1
  have hp : p+1 = k.val := Nat.sub_add_cancel hk0
  let a := pad (rho E)
  have he : a (p+1) = rho E k := by
    unfold a
    rw [hp,pad_val]
  have h1 : 0 < a (p+1) := he.symm ▸ hk
  have hr := ratios (budget_pos _ _) (h.padded_root hk p (by omega))
    (h.padded_root hk (p+1) hp.le)
  let s := a p / a (p+1)
  refine ⟨s,hr.1,hr.2,?_⟩
  intro j
  have hs : 0 < s := (inv_pos.mpr (pow_pos (budget_pos _ _) 2)).trans_le hr.1
  have h' := supports (padded (log_roots h.nn) (rho_nn E)) hs h1
    (div_mul_cancel₀ _ h1.ne') j.val
  rw [hp,pad_val,pad_val] at h'
  exact h'

theorem peak_upper (E : I → I → ℝ) {s D : ℝ} (hs : 0 < s)
    (h : ∀ j : Degree I, s ^ j.val * rho E j ≤ D) : peak (stretch E s) ≤ D := by
  unfold peak
  exact sup'_le _ _ fun j _ => by rw [scale_rho E j hs]; exact h j

theorem peak_lower (E : I → I → ℝ) (k : Degree I) {s : ℝ} (hs : 0 < s) :
    s ^ k.val * rho E k ≤ peak (stretch E s) :=
  (scale_rho E k hs).symm.le.trans (rho_le _ _)

theorem Supports.eq {s : ℝ} (hs : 0 < s) (h : Supports E k s) :
    peak (stretch E s) = s ^ k.val * rho E k :=
  le_antisymm (peak_upper E hs h) (peak_lower E k hs)

end
end CompoundTrace
