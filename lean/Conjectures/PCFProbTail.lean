import Conjectures.PCFProbExp
import Conjectures.PCFProbSplit

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [Nonempty W]
  {δ : ℝ}

theorem prob_upper (f : (V → W) → ℝ) (S : Finset V)
    (hf : Changes (fun x => if x ∈ S then 2 else 0) f)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (n : ℕ) (hn : S.card ≤ n) :
    prob (fun ω => avg f + δ*n < f ω) ≤ exp (-(δ^2/16)*n) := by
  have ht : 0 ≤ δ/8 := by positivity
  refine (prob_exp (b:=δ*n) ht (avg_exp hf ht ?_)).trans (exp_le_exp.mpr ?_)
  · intro x
    split <;> linarith
  · have e : (∑ x : V, (if x ∈ S then (2:ℝ) else 0)^2) = (S.card:ℝ)*4 := by
      norm_num [ite_pow]
    rw [e]
    have h : (S.card:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg δ)]

theorem prob_lower (f : (V → W) → ℝ) (S : Finset V)
    (hf : Changes (fun x => if x ∈ S then 2 else 0) f)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (n : ℕ) (hn : S.card ≤ n) :
    prob (fun ω => f ω < avg f - δ*n) ≤ exp (-(δ^2/16)*n) := by
  have hg : Changes (fun x => if x ∈ S then 2 else 0) (fun ω => -f ω) := by
    intro x u v h
    rw [neg_sub_neg]
    exact hf x v u fun i hi => (h i hi).symm
  refine (prob_mono ?_).trans (prob_upper _ S hg hδ hδ' n hn)
  intro ω h
  rw [avg_neg]
  linarith

end
end PCF
