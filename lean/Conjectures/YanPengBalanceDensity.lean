import Conjectures.YanPengBalanceProportions
import Conjectures.YanPengCoreDegree

namespace YanPengSparsePerfection.Turan
open Finset

variable {V : Type} [DecidableEq V] {q r : ℕ} {P : Graph V} {W : Finset V}
  {ζ : ℝ}

theorem degree_volume (hr : 1 ≤ r) (hu : IsUniform r P) (hon : On P W)
    (hd : MinDegree P W (((r:ℝ)*level r q - ζ)*(W.card:ℝ)^(r-1))) :
    ((r:ℝ)*level r q - ζ)*(W.card:ℝ)^r ≤ (P.card:ℝ)*r := by
  calc
    _ = ∑ _ ∈ W, ((r:ℝ)*level r q - ζ)*(W.card:ℝ)^(r-1) := by
      rw [sum_const,nsmul_eq_mul]
      conv_lhs => rhs; rw [show r = r-1+1 by omega,pow_succ]
      ring
    _ ≤ ∑ x ∈ W, (degree P x : ℝ) := sum_le_sum hd
    _ = _ := by rw [← Nat.cast_sum,sum_degree hu hon,Nat.cast_mul]

theorem proportions_lower (hr : 1 ≤ r) (c : V → Fin q) (hn : 0 < W.card)
    (hon : On P W) (hu : IsUniform r P) (cross : Crossing c P)
    (hd : MinDegree P W (((r:ℝ)*level r q - ζ)*(W.card:ℝ)^(r-1))) :
    (r:ℝ) * dval r q - r.factorial * ζ ≤
      (r:ℝ) * lagPoly r (complete r q) (proportions c W) := by
  have a : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have b : 0 < (W.card : ℝ)^r := by positivity
  have h := degree_volume hr hu hon hd
  have h₁ : (P.card : ℝ) ≤ (completeParts r c W).card := by
    exact_mod_cast card_le_card (sub_completeParts hu hon cross)
  have h₂ : (r:ℝ)*level r q - ζ ≤ (completeParts r c W).card * (r:ℝ) / (W.card:ℝ)^r :=
    (le_div_iff₀ b).mpr (h.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  have eq : (r.factorial:ℝ) * level r q = dval r q := by
    rw [level,mul_div_cancel₀ _ a.ne']
  rw [proportions_poly]
  have h₃ := mul_le_mul_of_nonneg_left h₂ a.le
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃,congrArg (fun z => (r:ℝ)*z) eq]

end YanPengSparsePerfection.Turan
