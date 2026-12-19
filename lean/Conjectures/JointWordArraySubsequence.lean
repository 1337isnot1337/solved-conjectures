import Conjectures.JointWordArrayStationary

/-! From any sequence of degrees tending to infinity, extract a marked
limit with the required unmarked projection and with a stationary
update that moves each specified circuit a positive number of times. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

structure SampleLimit (μ : ProbabilityMeasure (Arrays J m)) : Prop where
  projection : StickProjection μ
  active : ∀ j, ∃ r : J → ℕ, 0 < r j ∧ SampleStationary μ r

namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop} {e : J ↪ I}
    {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Arrays J m)}

theorem Roots.marked_subsequence (h : c.Roots len) (he : Robust E)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (m : ℕ) [NeZero m] (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ν : ProbabilityMeasure (Arrays J m),
      Tendsto (arrayLaw ht len e E m ∘ (d ∘ ψ)) atTop (𝓝 ν) ∧
      SampleLimit ν ∧ ∀ b : {a // target a = true}, SampleStationary ν (h.times b ∘ e) := by
  obtain ⟨ν,ψ,hψ,hw⟩ := arrays_subseq (arrayLaw ht len e E m ∘ d)
  have hφ := hd.comp hψ.tendsto_atTop
  have hp := h.array_projection ht he hs hφ hw
  have hu := h.array_stationary ht he hs hφ hw
  refine ⟨ψ,hψ,ν,hw,⟨hp,?_⟩,hu⟩
  intro j
  have : NeZero (len (e j)) := ⟨(h.pos _).ne'⟩
  obtain ⟨b,hb⟩ := positive_steps ht (e j) (len (e j))
  exact ⟨h.times b ∘ e,hb,hu b⟩

end Circuits

end
end FerayNonpower.Joint
