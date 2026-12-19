import Conjectures.JointWordFreshSame

/-! Specialize the joint convergence result to one root, a centered
test and an arbitrary number of probes. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J]  {m : ℕ} [NeZero m]
variable {d n k N : ℕ}

namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a)

theorem Roots.one_centered (h : c.Roots len) (hi : s.base i = i)
    {H : Reading (Fin k) m → ℝ} (hH : ∀ w, |H w| ≤ 1) :
    Tendsto (fun N => uniformMean fun g : Inputs target N =>
      draw (contrast H) (tagged m N (walk ht g i (len i)))) atTop (𝓝 0) := by
  let e : Unit ↪ I := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  have hn : ∀ w, |contrast H w| ≤ 2 := by simpa only [mul_one] using contrast_bound hH
  have hl := h.samples ht e (fun _ => hi) (by norm_num : (1:ℝ) ≤ 2)
    (H := fun _ => contrast H) (fun _ => hn)
  unfold jointSample at hl
  simp only [Fintype.prod_unique,fresh_contrast,sample_slots,onTagged] at hl
  exact hl

end Circuits

end
end FerayNonpower.Joint
