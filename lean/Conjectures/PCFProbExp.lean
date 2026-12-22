import Conjectures.PCFProb

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]

theorem group_uni : groupLaw (A:=V) (uni (S:=S)) = uni := by
  funext ω
  simp [groupLaw,uni]

theorem avg_exp [Nonempty S] {c : V → ℝ} {f : (V → S) → ℝ} {t : ℝ}
    (h : Changes c f) (ht : 0 ≤ t) (hd : ∀ a, t*c a ≤ 1) :
    avg (fun ω => exp (t*f ω)) ≤ exp (t*avg f + t^2*∑ a, (c a)^2) := by
  simpa only [group_uni, avg] using group_mgf uni_nonneg uni_sum h ht hd

theorem prob_markov (f : S → ℝ) (hf : ∀ s, 0 ≤ f s) {b : ℝ} (E : S → Prop)
    (h : ∀ s, E s → b ≤ f s) : b * prob E ≤ avg f := by
  unfold prob
  rw [← avg_mul]
  apply avg_mono
  intro s
  by_cases e : E s
  · simpa only [e,ite_true,mul_one] using h s e
  · simpa only [e,ite_false,mul_zero] using hf s

theorem prob_exp {f : S → ℝ} {t b d : ℝ} (ht : 0 ≤ t)
    (h : avg (fun s => exp (t * f s)) ≤ exp (t * avg f + d)) :
    prob (fun s => avg f + b < f s) ≤ exp (d - t * b) := by
  apply le_of_mul_le_mul_left _ (exp_pos (t*(avg f + b)))
  rw [← exp_add, show t*(avg f+b) + (d - t*b) = t*avg f+d by ring]
  refine le_trans (prob_markov _ (fun s => (exp_pos _).le) _ ?_) h
  intro s e
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt e) ht)

end
end PCF
