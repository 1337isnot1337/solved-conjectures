import Conjectures.JointWordOutputLimit

/-! The conclusion holds for bounded tests continuous in the sum
norm. The distance sums over all entries of all output lists. -/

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

def SumContinuous (F : (K → UnitRanks) → ℝ) :=
  ∀ (u : ℕ → K → UnitRanks) (x : K → UnitRanks),
    Tendsto (fun k => familyDistance (u k) x) atTop (𝓝 0) →
      Tendsto (fun k => F (u k)) atTop (𝓝 (F x))

variable {F : (K → UnitRanks) → ℝ}

theorem Roots.output_biased (h : c.Roots len) (he : Robust E)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j) (hy : Determines Y)
    (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) (hc : SumContinuous F) :
    Tendsto (fun N => biased (E N) fun g => F (onWords ht Y len e N g)) atTop
      (𝓝 (∫ t, F (Y.ideal t) ∂independentRoots J m)) := by
  have hf : Continuous F := continuous_iff_seqContinuous.mpr fun {u x} hu =>
    hc u x (familyDistance_limit hu)
  obtain ⟨C,hC⟩ := hb
  let G := BoundedContinuousFunction.ofNormedAddCommGroup F hf C (fun x => by
    rw [Real.norm_eq_abs]; exact hC x)
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.output_limit ht he e hs hy) G
  rw [idealLaw,ProbabilityMeasure.toMeasure_map,integral_map
    Y.measurable.aemeasurable G.continuous.aestronglyMeasurable] at hu
  refine hu.congr fun N => ?_
  rw [outputLaw,finiteLaw_mean]
  rfl

theorem Roots.output_l1 (h : c.Roots len)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j) (hy : Determines Y)
    (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) (hc : SumContinuous F) :
    Tendsto (fun N => uniformMean fun g => F (onWords ht Y len e N g)) atTop
      (𝓝 (∫ t, F (Y.ideal t) ∂independentRoots J m)) := by
  have he : Robust (target := target) (fun _ _ => False) := by
    intro a
    simp only [variation,switchMean,sub_self,abs_zero,mean_const]
    exact tendsto_const_nhds
  refine (h.output_biased ht he e hs hy hb hc).congr fun N => ?_
  have heq := scaled_biased (fun _ => False) (fun g => F (onWords ht Y len e N g))
  unfold scaleOf boost at heq
  simp only [show ticket False = 0 by simp [ticket],add_zero,mean_const,one_mul] at heq
  exact heq

end Circuits

end
end FerayNonpower.Joint
