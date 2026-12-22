import Conjectures.JointWordArrayAverage

/-! Every marked subsequential law of the roots satisfies exact
stationarity on all products of marked sample tests. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

def SampleStationary (μ : ProbabilityMeasure (Arrays J m)) (r : J → ℕ) :=
  ∀ (k : ℕ) (H : J → Reading (Fin k) m → ℝ) (M : ℝ), 1 ≤ M →
    (∀ j a, |H j a| ≤ M) →
    (∫ z, arrayDraw (fun _ => 0) H z ∂(μ : Measure (Arrays J m))) =
      ∫ z, arrayDraw r H z ∂(μ : Measure (Arrays J m))

namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop} {e : J ↪ I}
    {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Arrays J m)}

theorem Roots.array_stationary (h : c.Roots len) (he : Robust E)
    (hs : ∀ j, s.base (e j) = e j) (hφ : Tendsto φ atTop atTop)
    (hw : Tendsto (arrayLaw ht len e E m ∘ φ) atTop (𝓝 μ))
    (b : {a // target a = true}) : SampleStationary μ (h.times b ∘ e) := by
  intro k H M hM hH
  let G := Function.extend e H (fun _ _ => (0 : ℝ))
  have eq (j : J) : G (e j) = H j := e.injective.extend_apply _ _ _
  have hb (i a) : |G i a| ≤ M := by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [eq]
      exact hH j a
    simpa [G,Function.extend,hi] using zero_le_one.trans hM
  have ht' : ∀ i ∈ univ.map e, s.base i = i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact hs j
  have ha := h.marked_stationary ht b he (univ.map e) ht' G hM hb
  unfold markedFresh at ha
  simp only [Finset.prod_map,eq] at ha
  have hp := h.array_projection ht he hs hφ hw
  have hl := array_average ht hp hφ hw (fun _ => 0) (zero_le_one.trans hM) hH
  have hr := array_average ht hp hφ hw (h.times b ∘ e) (zero_le_one.trans hM) hH
  exact sub_eq_zero.mp (tendsto_nhds_unique (hl.sub hr) (ha.comp hφ))

end Circuits

end
end FerayNonpower.Joint
