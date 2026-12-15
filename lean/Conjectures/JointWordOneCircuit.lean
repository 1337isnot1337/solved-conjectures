import Conjectures.JointWordSignedRewards

/-! A product with all but one observation equal to one supplies
stationarity on a single circuit for every represented test. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

variable {μ : ProbabilityMeasure (Arrays J m)} {r : J → ℕ}
    {k : ℕ} {M : ℝ} {F : SlotTest ℕ (ZMod m)}

theorem kernel_one {z : SlotState ℕ (ZMod m)} (hz : GoodMass z.1) :
    slotKernel insertFront (fun _ => 1) z = 1 := by
  simp only [slotKernel,slotTerm,afterPlay,mean_const,integral_const,probReal_univ,
    one_smul,mul_one]
  exact (prob_pairs hz).tsum_eq

theorem iterate_one {z : SlotState ℕ (ZMod m)} (hz : GoodMass z.1) (n : ℕ) :
    ((slotKernel insertFront)^[n] (fun _ => 1)) z = 1 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (slot_congr insertFront (fun _ h => ih h) hz).trans (kernel_one hz)

omit [NeZero m] in
theorem draw_one {z : SlotState ℕ (ZMod m)} (hz : GoodMass z.1) (k : ℕ) :
    draw (k := k) (fun _ => 1) z = 1 := by
  simp only [draw,contribution,mul_one]
  exact (chance_total hz k).tsum_eq

theorem SampleStationary.single (h : SampleStationary μ r) (hp : StickProjection μ)
    (j : J) (hF : Represented k M F) (hM : 1 ≤ M) (n : ℕ) :
    (∫ z, ((slotKernel insertFront)^[n * r j] F) (arrayAt j z) ∂(μ : Measure (Arrays J m))) =
      ∫ z, F (arrayAt j z) ∂(μ : Measure (Arrays J m)) := by
  obtain ⟨H,hH,he⟩ := hF
  let A := fun i : J => if i = j then H else (fun _ => (1 : ℝ))
  have ha (i : J) (w) : |A i w| ≤ M := by
    unfold A
    split
    · exact hH _
    rwa [abs_one]
  have reduce (t : J → ℕ) :
      (∫ z, arrayDraw t A z ∂(μ : Measure (Arrays J m))) =
      ∫ z, ((slotKernel insertFront)^[t j] F) (arrayAt j z) ∂(μ : Measure (Arrays J m)) := by
    apply integral_congr_ae
    filter_upwards [hp.complete] with z hz
    unfold arrayDraw
    rw [prod_eq_single_of_mem j (mem_univ j)]
    · rw [show A j = H from ite_eq_left rfl]
      exact (slot_power_congr insertFront he _ (hz j)).symm
    intro i _ hi
    rw [show A i = fun _ => 1 from ite_eq_right hi]
    exact (slot_power_congr insertFront (fun _ hv => draw_one hv k) _ (hz i)).trans
      (iterate_one (hz i) _)
  exact (reduce (fun i => n * r i)).symm.trans
    ((h.rounds hp hM ha n).symm.trans (reduce (fun _ => 0)))


end
end FerayNonpower.Joint
