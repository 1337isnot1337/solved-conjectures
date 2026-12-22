import Conjectures.PCFMask

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype W] {P : V → W → Finset C} {Q J : ℕ}

theorem Mask.cross (p : Mask P Q J) (x y : V) (u : W) :
    prob (fun w => ∃ c ∈ P x u, c ∈ P y w) ≤ J^2 / (Q:ℝ) := by
  refine (prob_exists (P x u) (fun c w => c ∈ P y w)).trans ?_
  refine (sum_le_sum (fun c _ => p.atom y c)).trans ?_
  rw [sum_const,nsmul_eq_mul,sq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast p.size x u) (by positivity)) (by positivity)

variable [Fintype V] [DecidableEq V] [Nonempty W]

theorem Mask.two (p : Mask P Q J) (a b c d : V) (u : V → W) (h : b ≠ d) :
    prob (fun v : V → W =>
      (∃ z ∈ P a (u a), z ∈ P b (v b)) ∧
      (∃ z ∈ P c (u c), z ∈ P d (v d))) ≤ (J^2 / (Q:ℝ))^2 := by
  have r (i j : V) : Reads {j} (fun v : V → W => ∃ z ∈ P i (u i), z ∈ P j (v j)) := by
    intro v v' e
    dsimp only
    rw [e j (mem_singleton_self _)]
  rw [prob_indep (r a b) (r c d) (by simp [h]),sq (J^2 / (Q:ℝ))]
  have e (i j : V) :
      prob (fun v : V → W => ∃ z ∈ P i (u i), z ∈ P j (v j)) ≤ J^2 / (Q:ℝ) := by
    rw [prob_coord j (fun w => ∃ z ∈ P i (u i), z ∈ P j w)]
    exact p.cross i j (u i)
  exact mul_le_mul (e a b) (e c d) (prob_nonneg _) (by positivity)

theorem Mask.rare (p : Mask P Q J) (t : Witness V) (h : Distinct t) :
    prob (hit P t) ≤ (J^2 / (Q:ℝ))^2 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := t
  obtain ⟨hba,hbc,hda,hdc,hbd⟩ : b ≠ a ∧ b ≠ c ∧ d ≠ a ∧ d ≠ c ∧ b ≠ d := h
  rw [← prob_mix {b,d},prob_bind]
  refine le_trans (avg_mono ?_) (avg_const _).le
  intro u
  simpa [hit,mix,Ne.symm hba,Ne.symm hbc,Ne.symm hda,Ne.symm hdc] using p.two a b c d u hbd

end
end PCF
