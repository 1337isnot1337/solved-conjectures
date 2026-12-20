import Conjectures.UlamConcentratedLabels
import Conjectures.UlamConcentratedCharge

/-! Averaging over source and target edges. Each retained edge has a
unique image, so the double sum counts it once. -/

namespace Ulam.Embed
open Finset Filter
open scoped Classical
noncomputable section

open Function Real PCF
variable {V : Type} [DecidableEq V] {Q R : System V}
  {H U e f : Finset V} {l : Finset V → Finset V} {N : ℝ}

variable {g : V → V}

theorem kept_count (Q R : System V) (l : Finset V → Finset V) (g : V → V) :
    (∑ e ∈ Q, ∑ f ∈ R, if safe (Q.biUnion id) e f R l g then (1:ℝ) else 0)
      = (kept Q R l g).card := by
  let U := Q.biUnion id
  have eq (e : Finset V) : (∑ f ∈ R, if safe U e f R l g then (1:ℝ) else 0) =
      if ∃ f ∈ R, safe U e f R l g then 1 else 0 := by
    split
    · next a =>
      obtain ⟨f,hf,hit⟩ := a
      rw [sum_eq_single_of_mem f hf]
      · exact ite_eq_left hit
      intro b _ ne
      exact ite_eq_right (fun a => ne (a.1.symm.trans hit.1))
    · next a =>
      exact sum_eq_zero fun f hf => ite_eq_right (fun hit => a ⟨f,hf,hit⟩)
  exact (sum_congr rfl (fun e _ => eq e)).trans (by rw [sum_boole]; rfl)

variable [Fintype V] [nv : Nonempty V] [Nonempty ↥H]

include nv in
theorem best_count (Q R : System V) (l : Finset V → Finset V) (c : ℝ)
    (large : ∀ e ∈ Q, ∀ f ∈ R, c ≤ prob (fun ω : V → Coin H =>
      safe (Q.biUnion id) e f R l (place ω))) :
    ∃ ω : V → Coin H, Q.card*(R.card*c) ≤ (kept Q R l (place ω)).card := by
  let size := fun ω : V → Coin H => ((kept Q R l (place ω)).card:ℝ)
  obtain ⟨ω,_,maxi⟩ := exists_max_image univ size univ_nonempty
  have cap : avg size ≤ size ω := (avg_mono (fun v => maxi v (mem_univ _))).trans_eq
    (avg_const _)
  have lower := sum_le_sum (s:=Q) (fun e he => sum_le_sum (s:=R) (large e he))
  simp only [sum_const,nsmul_eq_mul,prob,← avg_sum] at lower
  refine ⟨ω,lower.trans (le_trans (avg_mono ?_) cap)⟩
  intro v
  exact (kept_count Q R l (place v)).le

end
end Ulam.Embed
