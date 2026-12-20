import Conjectures.JointWordOutputNorm

/-! Recover the actual covariance, with the finite-degree mean.
No lower bound on the event probability is required. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]

theorem event_bound {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    |uniformMean fun x => ticket (E x)| ≤ 1 := mean_bound fun _ => ticket_abs _

namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop} {e : J ↪ I} {Y : Outputs J K m}

def outputCov (Y : Outputs J K m) (len : I → ℕ) (e : J ↪ I) (F : (K → UnitRanks) → ℝ)
    (N : ℕ) (B : Inputs target N → Prop) :=
  uniformMean (fun g => ticket (B g) * F (onWords ht Y len e N g)) -
    uniformMean (fun g => ticket (B g)) * uniformMean (fun g => F (onWords ht Y len e N g))

theorem Roots.output_separate (h : c.Roots len) (he : Robust E)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j) (hy : Determines Y)
    {F : (K → UnitRanks) → ℝ} (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) (hc : SumContinuous F) :
    Tendsto (fun N => outputCov ht Y len e F N (E N)) atTop (𝓝 0) := by
  let r := ∫ t, F (Y.ideal t) ∂independentRoots J m
  let f := fun N g => F (onWords ht Y len e N g)
  let p := fun N => uniformMean fun g => ticket (E N g)
  have hu := h.output_l1 ht e hs hy hb hc
  have ht' := remove_bias E f hu (h.output_biased ht he e hs hy hb hc)
  have hd : Tendsto (fun N => p N * (uniformMean (f N) - r)) atTop (𝓝 0) := by
    have hl := hu.sub_const r
    change Tendsto (fun N => uniformMean (f N) - r) atTop (𝓝 (r-r)) at hl
    rw [sub_self] at hl
    refine squeeze_zero_norm (a := fun N => ‖uniformMean (f N) - r‖) ?_ (by simpa using hl.norm)
    intro N
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_eq_abs]
      exact event_bound (E N))
  have hh := ht'.sub hd
  rw [sub_zero] at hh
  refine hh.congr fun N => ?_
  change (_ - p N * r) - p N * (uniformMean (f N) - r) = _
  rw [mul_sub,sub_sub_sub_cancel_right]
  rfl

end Circuits

end
end FerayNonpower.Joint
