import Conjectures.JointWordCostLimits

/-! The expectations of the two costs vanish in separate limits.
First increase the additional sample, then the number of probes
from which the tested subsample was taken. -/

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

def slotAverage (μ : ProbabilityMeasure (Arrays J m)) (j : J) (F : SlotTest ℕ (ZMod m)) :=
  ∫ z, F (arrayAt j z) ∂(μ : Measure (Arrays J m))

omit [NeZero m] in
theorem slotAverage_zero (hp : StickProjection μ) (j : J) {F : ℕ → SlotTest ℕ (ZMod m)}
    (h : ∀ n, RegularSlot (F n) 1)
    (ht : ∀ z, GoodMass z.1 → (∀ i, 0 < z.1 i) → Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => slotAverage μ j (F n)) atTop (𝓝 0) := by
  unfold slotAverage
  rw [← integral_zero (Arrays J m) ℝ (μ := (μ : Measure (Arrays J m)))]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => ((h n).1.comp (array_measurable j)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [hp.complete] with z hz
    rw [Real.norm_eq_abs]
    exact (h n).2.2 _ (hz j)
  filter_upwards [hp.complete,ae_all_iff.mpr (hp.positive j)] with z hz ha
  exact ht _ (hz j) ha

theorem average_few (hp : StickProjection μ) (j : J) (k : ℕ) :
    Tendsto (fun n => slotAverage μ j (draw (fewTest k n))) atTop (𝓝 0) :=
  slotAverage_zero hp j (fun _ => draw_regular zero_le_one (fun _ => ticket_abs _))
    (fun z hz ha => few_limit k hz ha z.2)

theorem average_miss (hp : StickProjection μ) (j : J) :
    Tendsto (fun n => slotAverage μ j (draw (missTest n))) atTop (𝓝 0) := by
  refine slotAverage_zero hp j (fun _ => draw_regular zero_le_one (fun _ => ticket_abs _)) ?_
  rintro ⟨x,v⟩ hx -
  simp only [draw_miss _ hx]
  exact rare_limit hx

omit [NeZero m] in
theorem average_seed (hp : StickProjection μ) (j : J) (hM : 0 ≤ M) :
    Tendsto (fun n => ∫ z, smallCost M (cutoff n) ((arrayAt j z).1 0)
      ∂(μ : Measure (Arrays J m))) atTop (𝓝 0) := by
  have hm := (measurable_pi_apply 0).comp (measurable_fst.comp (array_measurable (m := m) j))
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by change n ≤ 2*n; omega) tendsto_id
  exact (small_limit hm (hp.positive j 0) hM).comp ht

end
end FerayNonpower.Joint
