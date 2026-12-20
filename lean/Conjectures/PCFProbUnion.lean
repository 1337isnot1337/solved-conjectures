import Conjectures.PCFProb

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {S T : Type} [Fintype S] [Fintype T]

theorem prob_or (E F : S → Prop) :
    prob (fun s => E s ∨ F s) ≤ prob E + prob F := by
  unfold prob
  rw [← avg_add]
  apply avg_mono
  intro s
  by_cases h : E s <;> by_cases k : F s <;> simp [h,k]

theorem prob_exists {ι : Type} (U : Finset ι) (E : ι → S → Prop) :
    prob (fun s => ∃ i ∈ U, E i s) ≤ ∑ i ∈ U, prob (E i) := by
  unfold prob
  rw [← avg_sum]
  apply avg_mono
  intro s
  dsimp only
  split
  · next h =>
    obtain ⟨i,hi,e⟩ := h
    apply le_trans _ (single_le_sum (f:=fun j => if E j s then (1:ℝ) else 0)
      (fun j _ => by split <;> norm_num) hi)
    simp [e]
  · exact sum_nonneg fun j _ => by split <;> norm_num

theorem prob_condition [Nonempty S] [Nonempty T] (E : S × T → Prop) (B : S → Prop)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s, ¬ B s → prob (fun t => E (s,t)) ≤ b) :
    prob E ≤ prob B + b := by
  rw [prob_bind]
  calc
    _ ≤ avg (fun s => (if B s then 1 else 0) + b) := by
      apply avg_mono
      intro s
      by_cases e : B s
      · simp only [e, ite_true]
        exact (prob_le_one _).trans (le_add_of_nonneg_right hb)
      · simpa only [e, ite_false, zero_add] using h s e
    _ = _ := by rw [avg_add, avg_const]; rfl

theorem prob_equiv (e : S ≃ T) (E : T → Prop) :
    prob (fun s => E (e s)) = prob E := avg_equiv e (fun t => if E t then 1 else 0)

end
end PCF
