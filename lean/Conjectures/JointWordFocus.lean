import Conjectures.JointWordOneCircuit

/-! Bound a product by keeping the distinguished coordinate and
bounding all others. They may evolve during the same round. -/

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

theorem array_focus (r : J → ℕ) (hM : 1 ≤ M) (hH : ∀ j a, |H j a| ≤ M)
    {z : Arrays J m} (hz : CompleteArray z) (j : J) :
    |arrayDraw r H z| ≤ M ^ Fintype.card J *
      |((slotKernel insertFront)^[r j] (draw (H j))) (arrayAt j z)| := by
  rw [arrayDraw,Finset.abs_prod,← prod_erase_mul _ _ (mem_univ j)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  refine le_trans ?_ (pow_le_pow_right₀ hM (card_le_univ (univ.erase j)))
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
    (draw_regular_steps r (zero_le_one.trans hM) hH i).2.2 _ (hz i)

theorem slot_integrable (hp : StickProjection μ)
    (h : RegularSlot G L) (j : J) (n : ℕ) :
    Integrable (fun z => ((slotKernel insertFront)^[n] G) (arrayAt j z))
      (μ : Measure (Arrays J m)) := by
  have hg := h.iterate insertFront n
  apply Integrable.of_bound (hg.1.comp (array_measurable j)).aestronglyMeasurable L
  filter_upwards [hp.complete] with z hz
  rw [Real.norm_eq_abs]
  exact hg.2.2 _ (hz j)

theorem array_integrable (hp : StickProjection μ)
    (r : J → ℕ) (hM : 0 ≤ M) (hH : ∀ j a, |H j a| ≤ M) :
    Integrable (arrayDraw r H) (μ : Measure (Arrays J m)) := by
  apply Integrable.of_bound (arrayDraw_measurable r hM hH).aestronglyMeasurable (M ^ Fintype.card J)
  filter_upwards [hp.complete] with z hz
  rw [Real.norm_eq_abs]
  exact arrayDraw_bound r hM hH hz


end
end FerayNonpower.Joint
