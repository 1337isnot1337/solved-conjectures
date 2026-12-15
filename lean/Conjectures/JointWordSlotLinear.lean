import Conjectures.JointWordSampleRounds

/-! Linearity on the mass-one states suffices for all the comparisons
below. No integrability assertion is needed on arbitrary arrays. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m] {M L C : ℝ}
    {F G : SlotTest ℕ (ZMod m)} {z : SlotState ℕ (ZMod m)}

def combine (a b : ℝ) (F G : SlotTest ℕ (ZMod m)) : SlotTest ℕ (ZMod m) :=
  fun z => a * F z + b * G z

omit [NeZero m] in
theorem RegularSlot.combine (h : RegularSlot F M) (g : RegularSlot G L) (a b : ℝ) :
    RegularSlot (Joint.combine a b F G) (|a| * M + |b| * L) := by
  refine ⟨(measurable_const.mul h.1).add (measurable_const.mul g.1),
    add_nonneg (mul_nonneg (abs_nonneg _) h.2.1) (mul_nonneg (abs_nonneg _) g.2.1),?_⟩
  intro t ht
  unfold Joint.combine
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.2.2 t ht) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (g.2.2 t ht) (abs_nonneg _))

theorem kernel_combine (h : RegularSlot F M) (g : RegularSlot G L) (a b : ℝ) (hz : GoodMass z.1) :
    slotKernel insertFront (combine a b F G) z =
      a * slotKernel insertFront F z + b * slotKernel insertFront G z := by
  have h₁ := ((h.admissible insertFront z hz).2.hasSum.mul_left a)
  have h₂ := ((g.admissible insertFront z hz).2.hasSum.mul_left b)
  apply HasSum.tsum_eq
  refine (h₁.add h₂).congr_fun fun p => ?_
  have he : afterPlay insertFront p (combine a b F G) z =
      fun u => a * afterPlay insertFront p F z u + b * afterPlay insertFront p G z u := by
    funext u
    simp only [afterPlay,combine,mean_add,mean_smul]
  simp only [slotTerm,he,integral_add ((h.after insertFront p z hz).1.const_mul a)
    ((g.after insertFront p z hz).1.const_mul b),integral_const_mul]
  ring

theorem power_combine (h : RegularSlot F M) (g : RegularSlot G L) (a b : ℝ) (n : ℕ)
    (hz : GoodMass z.1) :
    ((slotKernel insertFront)^[n] (combine a b F G)) z =
      a * ((slotKernel insertFront)^[n] F) z + b * ((slotKernel insertFront)^[n] G) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    refine Eq.trans ?_ (kernel_combine (h.iterate insertFront n) (g.iterate insertFront n) a b hz)
    exact slot_congr insertFront (fun _ ht => ih ht) hz


end
end FerayNonpower.Joint
