import Conjectures.JointWordKernelDraw

/-! A test representable by a bounded observation on a finite sample
retains this property through any number of moves. Extra probes can
be ignored to match the sample sizes on different circuits. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P : Type} {k m : ℕ} [NeZero m] {M : ℝ}
    {H : Reading (Fin k) m → ℝ} {z : SlotState P (ZMod m)}

def Represented (k : ℕ) (M : ℝ) (F : SlotTest P (ZMod m)) :=
  ∃ H : Reading (Fin k) m → ℝ, (∀ r, |H r| ≤ M) ∧ ∀ z, GoodMass z.1 → F z = draw H z

variable {F G : SlotTest P (ZMod m)} (e : Option P ≃ P)

theorem slot_congr (he : ∀ z, GoodMass z.1 → F z = G z) (hz : GoodMass z.1) :
    slotKernel e F z = slotKernel e G z := by
  refine tsum_congr fun p => ?_
  unfold slotTerm
  apply congrArg (z.1 p.1 * z.1 p.2 * ·)
  apply integral_congr_ae
  filter_upwards [unit_interval] with u hu
  exact congrArg uniformMean (funext fun a => he _
    (good_play e p z hz (Set.Ico_subset_Icc_self hu) a))

theorem slot_power_congr (he : ∀ z, GoodMass z.1 → F z = G z) (r : ℕ) (hz : GoodMass z.1) :
    ((slotKernel e)^[r] F) z = ((slotKernel e)^[r] G) z := by
  induction r generalizing z with
  | zero => exact he z hz
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact slot_congr e (fun _ h => ih h) hz

omit [NeZero m] in
theorem Represented.pad (h : Represented k M F) : Represented (k+1) M F := by
  obtain ⟨A,hA,ha⟩ := h
  let B := fun w : Reading (Fin (k+1)) m =>
    A (fun i j => w.1 i.succ j.succ,fun i => w.2 i.succ)
  refine ⟨B,fun _ => hA _,?_⟩
  intro t ht
  rw [ha t ht]
  change draw A t = sampleMean t.1 (fun r => B (recordDraw t r))
  rw [take_first ht (M := M) (fun _ => hA _)]
  have he (i : P) (r : Fin k → P) :
      B (recordDraw t (Fin.cons i r)) = A (recordDraw t r) := by
    simp only [B,recordDraw,Fin.cons_succ,Function.comp_def]
  trans weightMean t.1 (fun _ => draw A t)
  · rw [weightMean,tsum_mul_right,ht.2.tsum_eq,one_mul]
  refine congrArg (weightMean t.1) (funext fun i => ?_)
  exact congrArg (sampleMean (k := k) t.1) (funext fun r => (he i r).symm)

omit [NeZero m] in
theorem Represented.enlarge (h : Represented k M F) {l : ℕ} (hl : k ≤ l) : Represented l M F := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih.pad

theorem Represented.step [Countable P] (h : Represented k M F) (hM : 0 ≤ M) :
    Represented (k+2) M (slotKernel e F) := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨pullSample A,fun a => (fraction_integral hA a).2,
    fun _ hz => (slot_congr e ha hz).trans (kernel_draw e hz hM hA)⟩

theorem Represented.power [Countable P] (h : Represented k M F) (hM : 0 ≤ M) (n : ℕ) :
    Represented (k + n * 2) M ((slotKernel e)^[n] F) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,← add_assoc]
    exact ih.step e hM


end
end FerayNonpower.Joint
