import Conjectures.PathPairSize

/-! Uniform lower bound on the maximum degree over all even orders. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open Real

theorem log_large (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ log n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop M)

theorem scale_large : ∀ᶠ n : ℕ in atTop, 1 ≤ log n ∧ 1 ≤ log (log n) ∧ 0 < D n := by
  filter_upwards [log_large 1,log_large (exp 1)] with n h₁ h₂
  have one := log_le_log (exp_pos _) h₂
  rw [log_exp] at one
  exact ⟨h₁,one,div_pos (by linarith) (by linarith)⟩

theorem lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ G : SimpleGraph (Fin n), PathPairable G →
      (1-ε)*D n ≤ G.maxDegree := by
  filter_upwards [scale_large,log_large (log 8/ε),eventually_ge_atTop 32] with n hn slack big
  intro even G pair
  have ev : Even (Fintype.card (Fin n)) := by simpa using even
  have two : 2 ≤ G.maxDegree := by
    by_contra! small
    have := size_bound ev pair (le_refl 2) small.le
    rw [Fintype.card_fin] at this
    omega
  have cost := log_size ev pair two le_rfl
  rw [Fintype.card_fin] at cost
  obtain ⟨h₁,h₂,_⟩ := hn
  have saved : log 8 ≤ ε*log n := (div_le_iff₀' hε).mp slack
  rw [D,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < log (log n))]
  rcases le_total (G.maxDegree:ℝ) (log n) with low|high
  · have lt : 0 < (G.maxDegree:ℝ) := by positivity
    linarith only [cost,saved,mul_le_mul_of_nonneg_left (log_le_log lt low) lt.le]
  · have hd := le_mul_of_one_le_right (Nat.cast_nonneg G.maxDegree) h₂
    linarith only [hd,high,mul_nonneg hε.le (zero_le_one.trans h₁)]

end
end PathPair
