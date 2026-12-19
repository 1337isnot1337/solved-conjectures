import Conjectures.JointWordArrayDraw

/-! Pass every fixed product of marked sample tests through a
subsequence of the actual input tuples, with any fixed number of
independent moves on each selected root. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop} {e : J ↪ I}
    {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Arrays J m)}

variable {k : ℕ} {M : ℝ} {H : J → Reading (Fin k) m → ℝ}

def wordAverage (len : I → ℕ) (e : J ↪ I) (E : (N : ℕ) → Inputs target N → Prop)
    (r : J → ℕ) (H : J → Reading (Fin k) m → ℝ) (N : ℕ) :=
  biased (E N) fun g => wordDraw r H (fun j => walk ht g (e j) (len (e j)))

omit [Fintype I] in
theorem array_average (hp : StickProjection μ) (hφ : Tendsto φ atTop atTop)
    (hw : Tendsto (arrayLaw ht len e E m ∘ φ) atTop (𝓝 μ))
    (r : J → ℕ) (hM : 0 ≤ M) (hH : ∀ j a, |H j a| ≤ M) :
    Tendsto (wordAverage ht len e E r H ∘ φ) atTop
      (𝓝 (∫ z, arrayDraw r H z ∂(μ : Measure (Arrays J m)))) := by
  let x := fun n (w : Copies (E (φ n))) =>
    signedArray ht len e m (φ n) (sampleOf (E (φ n)) w)
  let W := fun n (w : Copies (E (φ n))) (j : J) =>
    walk ht (sampleOf (E (φ n)) w) (e j) (len (e j))
  let y := fun n (w : Copies (E (φ n))) => wordDraw r H (W n w)
  have hx : Tendsto (fun n => finiteLaw (x n)) atTop (𝓝 μ) := hw
  refine follows_expectation (y := y) hx (arrayDraw_measurable r hM hH)
    ?_ (pow_nonneg hM _) (fun n w => wordDraw_bound r hH (W n w))
    (hp.complete.mono (fun _ hz => arrayDraw_bound r hM hH hz))
  filter_upwards [hp.complete] with z hz
  intro d hd w hw'
  refine wordDraw_limit r hM hH (hφ.comp hd) (fun n => W (d n) (w n)) ?_
  exact array_match hw' hz (fun _ => signed_complete _ _ _ _ _ _)

end Circuits

end
end FerayNonpower.Joint
