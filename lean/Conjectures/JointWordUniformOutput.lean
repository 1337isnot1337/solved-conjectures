import Conjectures.JointWordOutputCovariance

/-! Uniformity over all events on a fixed finite short profile.
Choose an offending event separately for each degree where one exists. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]

namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop} {e : J ↪ I} {Y : Outputs J K m}

theorem Roots.uniform_output_short {R : Type} [Fintype R] (h : c.Roots len)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j) (hy : Determines Y)
    (a : R → I) (ha : ∀ i, s.base (a i) = a i)
    (d : R → ℕ) (hd : ∀ i, 0 < d i) (D : ℕ)
    {F : (K → UnitRanks) → ℝ} (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) (hc : SumContinuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ B : (R → Fin (D+1) → ℕ) → Prop,
      |outputCov ht Y len e F N (fun g => B (shortBins ht len a d D g))| < ε := by
  let P := fun (N : ℕ) (B : (R → Fin (D+1) → ℕ) → Prop) =>
    |outputCov ht Y len e F N (fun g => B (shortBins ht len a d D g))| < ε
  have witness (N) : ∃ B, P N B → ∀ A, P N A := by
    by_cases hN : ∀ A, P N A
    · exact ⟨fun _ => False,fun _ => hN⟩
    obtain ⟨A,hA⟩ := not_forall.mp hN
    exact ⟨A,fun b => (hA b).elim⟩
  choose B hB using witness
  have he := h.robust_short ht a ha d hd D B
  have hu := h.output_separate ht he e hs hy hb hc
  filter_upwards [(Metric.tendsto_nhds.mp hu ε hε)] with N hn
  rw [Real.dist_eq,sub_zero] at hn
  exact hB N hn

end Circuits

end
end FerayNonpower.Joint
