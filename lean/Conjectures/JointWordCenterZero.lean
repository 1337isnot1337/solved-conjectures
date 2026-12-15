import Conjectures.JointWordExpectedCost

/-! In any subsequential limit, centering one observation against
independent uniform residues annihilates the entire product. -/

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

def arrayMoment (μ : ProbabilityMeasure (Arrays J m)) (H : J → Reading (Fin k) m → ℝ) :=
  ∫ z, arrayDraw (fun _ => 0) H z ∂(μ : Measure (Arrays J m))

theorem average_penalty (hp : StickProjection μ) (j : J) (M : ℝ) (k n L : ℕ) :
    slotAverage μ j (penalty M k n L) =
      2 * M * slotAverage μ j (draw (fewTest k n)) +
      4 * M * n * slotAverage μ j (draw (missTest L)) := by
  have h := slot_integrable hp (draw_regular (H := fewTest k n) zero_le_one
    (fun _ => ticket_abs _)) j 0
  have g := slot_integrable hp (draw_regular (H := missTest L) zero_le_one
    (fun _ => ticket_abs _)) j 0
  simp only [Function.iterate_zero_apply] at h g
  unfold slotAverage penalty combine
  rw [integral_add (h.const_mul _) (g.const_mul _),integral_const_mul,integral_const_mul]

variable {B : Reading (Fin k) m → ℝ} {j : J}

theorem SampleLimit.charged (h : SampleLimit μ) (hM : 1 ≤ M)
    (hH : ∀ i w, |H i w| ≤ M) (hb : ∀ w, |B w| ≤ M) (hj : H j = contrast B)
    {n : ℕ} (hn : k ≤ n) (d : ℕ) :
    |arrayMoment μ H| ≤ M ^ Fintype.card J *
      ((∫ z, smallCost M (cutoff d) ((arrayAt j z).1 0) ∂(μ : Measure (Arrays J m))) +
        (2 * M * slotAverage μ j (draw (fewTest k n)) +
        4 * M * n * slotAverage μ j (draw (missTest d)))) := by
  obtain ⟨r,hr,hs⟩ := h.active j
  have h₀ := zero_le_one.trans hM
  have hm := (measurable_pi_apply 0).comp (measurable_fst.comp (array_measurable (m := m) j))
  have hl : 1 ≤ |2 * M| + |4 * M * n| :=
    (show 1 ≤ 2 * M by linarith only [hM]).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  rw [← average_penalty h.projection]
  refine hs.focus_bound h.projection hr 0 hM hH (penalty_regular M k n d) hl
    (penalty_pair M k n d) (small_integrable hm h₀ _) (gainRate_nonneg h₀ d) ?_
  intro A _ _ T
  rw [hj]
  exact trace_charge T hb h₀ hn d

theorem SampleLimit.center_zero (h : SampleLimit μ) (hM : 1 ≤ M)
    (hH : ∀ i w, |H i w| ≤ M) (hb : ∀ w, |B w| ≤ M) (hj : H j = contrast B) :
    arrayMoment μ H = 0 := by
  apply abs_nonpos_iff.mp
  have ha := ((average_few h.projection j k).const_mul (2*M)).const_mul (M ^ Fintype.card J)
  rw [mul_zero,mul_zero] at ha
  apply ge_of_tendsto ha
  filter_upwards [eventually_ge_atTop k] with n hn
  have hu := (average_miss h.projection j).const_mul (4 * M * n)
  have ht := ((average_seed h.projection j (zero_le_one.trans hM)).add
    (hu.const_add (2 * M * slotAverage μ j (draw (fewTest k n))))).const_mul (M ^ Fintype.card J)
  rw [mul_zero,add_zero,zero_add] at ht
  exact ge_of_tendsto' ht (h.charged hM hH hb hj hn)

end
end FerayNonpower.Joint
