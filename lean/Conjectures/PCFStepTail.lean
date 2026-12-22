import Conjectures.PCFSurviveBoth

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}



def failsStep (N : V → Finset V) (A : V → Finset C) (f : V → Option C) (σ : V → Fin R)
    (T : Finset V) (ε : ℝ) (r : ℕ) (ω : Tape V C) :=
  ∃ i < r, ¬ stepOK N A f σ T (ε/R) i ω

theorem failsStep_tail (N : V → Finset V) (A : V → Finset C) (f : V → Option C)
    (σ : V → Fin R) (T : Finset V) (z : Scale a α ε R q m r J) :
    prob (failsStep N A f σ T ε r) ≤ R*exp (-((ε/(100*R))^2/16)*T.card) := by
  have p := z.pos
  have hr : (1:ℝ) ≤ R := by exact_mod_cast z.rpos
  have r' : (0:ℝ) < R := by linarith
  have le : ε/R ≤ 1 := div_le_one_of_le₀ (by linarith [z.small,z.alpha_max]) r'.le
  let E (i : ℕ) (ω : Tape V C) := ¬ stepOK N A f σ T (ε/R) i ω
  have h (ω : Tape V C) (b : failsStep N A f σ T ε r ω) :
      ∃ i ∈ range r, E i ω := by
    obtain ⟨i,h,e⟩ := b
    exact ⟨i,mem_range.mpr h,e⟩
  refine ((prob_mono h).trans (prob_exists _ E)).trans
    ((sum_le_sum (fun i _ => step_tail N A f σ T (by positivity) le i)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  refine mul_le_mul (Nat.cast_le.mpr z.rR) (exp_le_exp.mpr ?_)
    (exp_pos _).le (Nat.cast_nonneg _)
  have e : ε/(100*R) ≤ ε/R :=
    div_le_div_of_nonneg_left p.le r' (by linarith)
  exact mul_le_mul_of_nonneg_right (neg_le_neg
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2) (by norm_num)))
      (Nat.cast_nonneg _)

end
end PCF
