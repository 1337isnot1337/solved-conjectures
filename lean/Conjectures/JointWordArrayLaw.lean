import Conjectures.JointWordStickProjection

/-! A marked subsequence of the finite signed words retains the entire
unmarked law, including under a bounded change of weights from a
robust event on short cycles. -/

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

def signedArray (len : I → ℕ) (e : J ↪ I) (m N : ℕ) (a : Inputs target N) : Arrays J m :=
  (unitFamily (signedRanks ht len e N a),
    fun j => (tagged m N (walk ht a (e j) (len (e j)))).2)

def arrayLaw (len : I → ℕ) (e : J ↪ I) (E : (N : ℕ) → Inputs target N → Prop)
    (m N : ℕ) : ProbabilityMeasure (Arrays J m) :=
  finiteLaw fun w : Copies (E N) => signedArray ht len e m N (sampleOf (E N) w)

omit [Fintype I] [Fintype A] [Fintype J] [NeZero m] in
theorem signed_complete (len : I → ℕ) (e : J ↪ I) (m N : ℕ) (a : Inputs target N) :
    CompleteArray (signedArray ht len e m N a) := by
  intro j
  have hh := permutation_mass (walk ht a (e j) (len (e j)))
  exact ⟨hh.1,hh.2.2⟩

theorem Roots.array_projection (h : c.Roots len) (he : Robust E) (hs : ∀ j, s.base (e j) = e j)
    (hφ : Tendsto φ atTop atTop) (hw : Tendsto (arrayLaw ht len e E m ∘ φ) atTop (𝓝 μ)) :
    StickProjection μ := by
  have ha := ((ProbabilityMeasure.continuous_map
    (continuous_fst (X := J → CompactRanks) (Y := J → ℕ → ZMod m))).tendsto μ).comp hw
  have hb := ((ProbabilityMeasure.continuous_map
    (inducing_unitFamily (J := J)).continuous).tendsto _).comp
      ((h.biased_joint ht he e hs).comp hφ)
  refine tendsto_nhds_unique ha (hb.congr fun n => ?_)
  simp only [Function.comp_apply,biasedFamily,arrayLaw]
  rw [finite_projection _ inducing_unitFamily.continuous.measurable,
    finite_projection _ measurable_fst]
  rfl

end Circuits

end
end FerayNonpower.Joint
