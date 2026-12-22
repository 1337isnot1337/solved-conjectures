import Conjectures.JointWordTraceCharge

/-! Use the larger of two sample sizes for a linear combination.
This keeps the comparison cost inside the stationary class. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

variable {F G : SlotTest ℕ (ZMod m)}

theorem represented_pair (h : Represented k 1 F) (g : Represented n 1 G) (a b : ℝ) :
    Represented (max k n) (|a| + |b|) (combine a b F G) := by
  obtain ⟨U,hU,hu⟩ := h.enlarge (le_max_left k n)
  obtain ⟨V,hV,hv⟩ := g.enlarge (le_max_right k n)
  refine ⟨fun w => a * U w + b * V w,?_,?_⟩
  · intro w
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hU _))
      (mul_le_of_le_one_right (abs_nonneg _) (hV _))
  intro z hz
  rw [combine,hu _ hz,hv _ hz]
  exact (weight_linear (sample_weight hz (max k n))
    (A := fun r => U (recordDraw z r)) (fun _ => hU _)
    (B := fun r => V (recordDraw z r)) (fun _ => hV _) a b).symm

theorem penalty_pair (M : ℝ) (k n L : ℕ) :
    Represented (max n (L+1)) (|2 * M| + |4 * M * n|) (penalty (m := m) M k n L) :=
  represented_pair ⟨fewTest k n,fun _ => ticket_abs _,fun _ _ => rfl⟩
    ⟨missTest L,fun _ => ticket_abs _,fun _ _ => rfl⟩ _ _

theorem penalty_regular [NeZero m] (M : ℝ) (k n L : ℕ) :
    RegularSlot (penalty (m := m) M k n L) (|2 * M| + |4 * M * n|) := by
  have h := draw_regular (P := ℕ) (m := m) (H := fewTest k n) zero_le_one (fun _ => ticket_abs _)
  have g := draw_regular (P := ℕ) (m := m) (H := missTest L) zero_le_one (fun _ => ticket_abs _)
  simpa only [mul_one,penalty] using h.combine g (2 * M) (4 * M * n)

end
end FerayNonpower.Joint
