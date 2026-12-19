import Conjectures.JointWordPowerOutputs

/-! Joint convergence of the ranked lengths of the chosen powers
in the sum norm, and separation from all events on their short counts.
The generator permutations are shared across all words. -/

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

def powerRanks (len : I → ℕ) (e : J ↪ I) (a : K → J) (d : K → ℕ)
    (N : ℕ) (g : Inputs target N) : K → UnitRanks :=
  fun i => ⟨rankedCycles N ((walk ht g (e (a i)) (len (e (a i)))) ^ d i),permutation_mass _⟩

variable {d : K → ℕ} {F : (K → UnitRanks) → ℝ}

omit [Fintype I] [Fintype A] [Fintype K] [Fintype J] in
theorem power_actual (len : I → ℕ) (e : J ↪ I) (a : K → J) (hd : ∀ i, 0 < d i) (N g) :
    onWords ht (powerOutputs m a hd) len e N g = powerRanks ht len e a d N g := rfl

omit [Fintype K] [Fintype J] in
theorem power_ideal (a : K → J) (hd : ∀ i, 0 < d i) (t : J → MarkedRoot m) :
    (powerOutputs m a hd).ideal t = fun i => subdivide (hd i) (t (a i)) := rfl

theorem Roots.powers_l1 (h : c.Roots len) (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (a : K → J) (hd : ∀ i, 0 < d i) (hm : ∀ i, d i ∣ m)
    (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) (hc : SumContinuous F) :
    Tendsto (fun N => uniformMean fun g => F (powerRanks ht len e a d N g)) atTop
      (𝓝 (∫ t, F (fun i => subdivide (hd i) (t (a i))) ∂independentRoots J m)) := by
  have hu := h.output_l1 ht e hs (powers_determine a hd hm) hb hc
  simpa only [power_actual,power_ideal] using hu

theorem Roots.powers_short (h : c.Roots len) (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (a : K → J) (hd : ∀ i, 0 < d i) (hm : ∀ i, d i ∣ m) (D : ℕ)
    (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) (hc : SumContinuous F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ B : (K → Fin (D+1) → ℕ) → Prop,
      |(uniformMean fun g => ticket (B (shortBins ht len (e ∘ a) d D g)) *
        F (powerRanks ht len e a d N g)) -
      (uniformMean fun g : Inputs target N => ticket (B (shortBins ht len (e ∘ a) d D g))) *
        (uniformMean fun g => F (powerRanks ht len e a d N g))| < ε := by
  have hu := h.uniform_output_short ht e hs (powers_determine a hd hm) (e ∘ a)
    (fun i => hs (a i)) d hd D hb hc hε
  simpa only [outputCov,power_actual] using hu

end Circuits

end
end FerayNonpower.Joint
