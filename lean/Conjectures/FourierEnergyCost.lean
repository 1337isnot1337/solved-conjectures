import Conjectures.FourierEnergyCover

/-! Sum the hit probabilities over exceptional centers and charge them
to the expected number of frequencies identified by the sample. -/

namespace FourierDim.Energy
open Finset Circuits ABSS
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G] [Fintype G]
variable {S T : Finset G} {A p : ℝ}

theorem Gain.expected_cost (h : Gain S A) (pos : 0 ≤ A) (sub : T ⊆ S)
    (lp : 0 ≤ p) (up : p ≤ 1) :
    ∑ a ∈ T, chance (draw p) (seen S a) ≤ 2*A*(S.card*p) := by
  have charge := avg_mono (draw_nn lp up) (h.seen_bound pos sub)
  have eq (ω : G → Bool) : ((T.filter fun a => seen S a ω).card:ℝ) =
      ∑ a ∈ T, if seen S a ω then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [eq,avg_sum (draw p) T (fun a ω => if seen S a ω then (1:ℝ) else 0),
    avg_mul,sample_mean] at charge
  simpa only [chance_eq] using charge

theorem Gain.rare (h : Gain S A) (pos : 0 ≤ A) (sub : T ⊆ S)
    (lp : 0 ≤ p) (up : p ≤ 1) (often : ∀ a ∈ T, 1/2 ≤ chance (draw p) (seen S a)) :
    (T.card:ℝ) ≤ 4*A*(S.card*p) := by
  have m := (sum_le_sum often).trans (h.expected_cost pos sub lp up)
  rw [sum_const,nsmul_eq_mul] at m
  linarith only [m]

end
end FourierDim.Energy
