import Conjectures.JointWordFocus

/-! Integrate the absolute estimate. It is enough that the lower
bound hold at each time, even when the sign changes with the state. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

variable {μ : ProbabilityMeasure (Arrays J m)} {r : J → ℕ}
    {k l : ℕ} {M L C : ℝ} {H : J → Reading (Fin k) m → ℝ}
    {G : SlotTest ℕ (ZMod m)}

theorem bounded_averages {X : Type} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {Q : ℕ → X → ℝ} {b : X → ℝ} {D A T : ℝ}
    (hi : ∀ n, Integrable (Q n) ν) (hb : Integrable b ν) (ht : 0 ≤ T)
    (hu : ∀ n : ℕ, ∀ᵐ z ∂ν, (∑ i ∈ range n, Q i z) ≤ (n : ℝ) * b z + C)
    (hl : ∀ n, A ≤ T * ((∫ z, Q n z ∂ν) + D)) :
    A ≤ T * ((∫ z, b z ∂ν) + D) := by
  by_contra! hh
  have hp := sub_pos.mpr hh
  obtain ⟨n,hn⟩ := exists_nat_gt (T * C / (A - T * ((∫ z, b z ∂ν) + D)))
  have hq (i) (_ : i ∈ range n) := hi i
  have he := integral_mono_ae (integrable_finsetSum _ hq)
    ((hb.const_mul (n : ℝ)).add (integrable_const C)) (hu n)
  simp only [integral_finsetSum _ hq,Pi.add_apply,
    integral_add (hb.const_mul (n : ℝ)) (integrable_const C),
    integral_const_mul,integral_const,probReal_univ,one_smul] at he
  have hf := sum_le_sum (s := range n) (fun i _ => hl i)
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hf
  linarith only [hf,mul_le_mul_of_nonneg_left he ht,(div_lt_iff₀ hp).mp hn]

theorem SampleStationary.focus_bound (h : SampleStationary μ r) (hp : StickProjection μ)
    {j : J} (hr : 0 < r j) (i : ℕ) (hM : 1 ≤ M) (hH : ∀ j a, |H j a| ≤ M)
    (g : RegularSlot G L) (hL : 1 ≤ L) (hg : Represented l L G)
    {b : ℝ → ℝ} (hb : Integrable (fun z => b ((arrayAt j z).1 i)) (μ : Measure (Arrays J m)))
    (hc : 0 ≤ C)
    (hu : ∀ {A : Type} [Fintype A] [Nonempty A] (T : Trace ℕ A (ZMod m)),
      |T.eval (draw (H j))| - T.eval G ≤ b T.seed + C * meanGain T.x T.S) :
    |∫ z, arrayDraw (fun _ => 0) H z ∂(μ : Measure (Arrays J m))| ≤
      M ^ Fintype.card J * ((∫ z, b ((arrayAt j z).1 i) ∂(μ : Measure (Arrays J m))) +
        ∫ z, G (arrayAt j z) ∂(μ : Measure (Arrays J m))) := by
  let ν := (μ : Measure (Arrays J m))
  let U := fun (n : ℕ) (z : Arrays J m) =>
    |((slotKernel insertFront)^[n * r j] (draw (H j))) (arrayAt j z)|
  let V := fun (n : ℕ) (z : Arrays J m) => ((slotKernel insertFront)^[n * r j] G) (arrayAt j z)
  have h₀ := zero_le_one.trans hM
  have hm := pow_nonneg h₀ (Fintype.card J)
  have hf := draw_regular (P := ℕ) h₀ (hH j)
  have hi (n) : Integrable (U n) ν := (slot_integrable hp hf j _).abs
  have hv (n) : Integrable (V n) ν := slot_integrable hp g j _
  refine bounded_averages (Q := fun n z => U n z - V n z) (C := C)
    (fun n => (hi n).sub (hv n)) hb hm ?_ ?_
  · intro n
    filter_upwards [hp.complete] with z hz
    exact absolute_budget hf g hc hu hr n (hz j) i
  intro n
  have he : (∫ z, V n z ∂ν) = ∫ z, G (arrayAt j z) ∂ν := h.single hp j hg hL n
  have hl := h.rounds hp hM hH n
  rw [hl,integral_sub (hi n) (hv n),he,sub_add_cancel]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (array_integrable hp _ h₀ hH).abs ((hi n).const_mul _)
  filter_upwards [hp.complete] with z hz
  exact array_focus _ hM hH hz j


end
end FerayNonpower.Joint
