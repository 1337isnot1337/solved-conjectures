import Conjectures.PCFErasePack

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {I V W : Type}

def packed (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (b : ℝ) (ω : V → W) : Prop :=
  ∃ F ∈ pack U S E ω, b < F.card

variable [Fintype V] [Fintype W] [Nonempty W] [DecidableEq V]

theorem packed_rare (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (loc : ∀ i ∈ U, Reads (S i) (E i)) {a b : ℝ} (ha : 0 ≤ a)
    (rare : ∀ i ∈ U, prob (E i) ≤ a) (budget : U.card*a ≤ b*log 2/2) :
    prob (packed U S E b) ≤ exp (-(b*log 2/2)) := by
  apply le_of_mul_le_mul_left _ (exp_pos (b * log 2))
  rw [← exp_add,show b*log 2 + -(b*log 2/2) = b*log 2/2 by ring]
  refine le_trans (prob_markov (fun ω => ((pack U S E ω).card:ℝ))
    (fun _ => Nat.cast_nonneg _) _ ?_) ((pack_avg U S E loc ha rare).trans
      (exp_le_exp.mpr budget))
  rintro ω ⟨F,hF,large⟩
  calc
    _ ≤ exp (F.card * log 2) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right large.le
      (log_nonneg (by norm_num)))
    _ = (2:ℝ)^F.card := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := by exact_mod_cast pack_size hF

omit [Fintype V] [Fintype W] [Nonempty W] [DecidableEq V] in
theorem packed_local (U : Finset I) (S : I → Finset V) (E : I → (V → W) → Prop)
    (loc : ∀ i ∈ U, Reads (S i) (E i)) {L : Finset V} (sub : ∀ i ∈ U, S i ⊆ L)
    (b : ℝ) : Reads L (packed U S E b) := by
  intro u v eq
  have h : pack U S E u = pack U S E v := by
    refine filter_congr fun F hF => ?_
    apply and_congr Iff.rfl
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    have m := mem_powerset.mp hF hi
    exact loc i m u v fun x hx => eq _ (sub i m hx)
  unfold packed
  rw [h]

end
end PCF
