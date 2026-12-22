import Conjectures.FastJLRestricted

/-! Simultaneous squared norm bounds for all sparse vectors. -/
namespace FastJL
open Real
open scoped Classical
noncomputable section

def RIP (K : ℝ) : Prop :=
  ∀ d s : ℕ, 1 ≤ s → s ≤ d → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ (k : ℕ) (F : Draw d k), 1 ≤ k ∧
      (k:ℝ) ≤ K * min (d:ℝ) (s * log (exp 1*d/s) / δ^2) ∧
      F.cost (K*d*log (2*k)) ∧
      5/6 ≤ avg (fun a => hit (∀ x, Sparse s x → Preserves δ x (F.map a x)))

theorem close_rip {K : ℝ} (hK : 1 ≤ K) (h : SmallFailure K) : RIP (384*K) := by
  intro d s hs hd δ hδ hδ'
  have hs₀ : 0 < s := hs
  have hd₀ : 0 < d := hs₀.trans_le hd
  have h₀ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hl := log_nonneg (show 1 ≤ (d:ℝ)/s from
    (one_le_div (by positivity)).mpr (by exact_mod_cast hd))
  have hb : 1 ≤ 3 * budget d s := by unfold budget; nlinarith
  obtain ⟨k,F,hk,h₁,h₂,h₃⟩ :=
    h d hd₀ (3*budget d s) (δ/4) hb (by positivity) (by linarith)
  refine ⟨k,F,hk,h₁.trans ?_,fun a => (h₂ a).mono ?_,Draw.restricted h₃ hs hd hδ⟩
  · rw [mul_comm (384:ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 384)]
    refine le_min ((min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) d]))
      ((min_le_right _ _).trans ?_)
    rw [mul_div_assoc (exp 1),log_mul (exp_pos _).ne' (by positivity),log_exp,budget]
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg s) hl]
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (log_nonneg (by linarith))

end
end FastJL
