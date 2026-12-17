import Conjectures.JointWordSampleProduct

/-! Every subsequence of degrees has a further subsequence on which
the joint marked sample has the same limit. This applies after adding
one copy of every input in a robust event. -/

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

theorem Roots.biased_samples (h : c.Roots len) (he : Robust E)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j) (hM : 1 ≤ M) (hH : ∀ j w, |H j w| ≤ M) :
    Tendsto (wordAverage ht len e E (fun _ => 0) H) atTop (𝓝 (∏ j, freshMean (H j))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose d hd hdist using hbad
  have hd' : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  obtain ⟨ψ,hψ,ν,hw,hν,_⟩ := h.marked_subsequence ht he e hs m d hd'
  have hu := array_average ht hν.projection (hd'.comp hψ.tendsto_atTop) hw
    (fun _ => 0) (zero_le_one.trans hM) hH
  rw [← hν.factor hM hH] at hdist
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hu ε hε).exists
  exact (hdist (ψ n)).not_gt hn

def jointSample (len : I → ℕ) (e : J ↪ I) (H : J → Reading (Fin k) m → ℝ)
    (N : ℕ) (g : Inputs target N) :=
  ∏ j, markedSample (H j) (walk ht g (e j) (len (e j)))

theorem Roots.samples (h : c.Roots len) (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (hM : 1 ≤ M) (hH : ∀ j w, |H j w| ≤ M) :
    Tendsto (fun N => uniformMean (jointSample ht len e H N)) atTop
      (𝓝 (∏ j, freshMean (H j))) := by
  have he : Robust (target := target) (fun _ _ => False) := by
    intro a
    simp only [variation,switchMean,sub_self,abs_zero,mean_const]
    exact tendsto_const_nhds
  refine (h.biased_samples ht he e hs hM hH).congr' (Eventually.of_forall fun N => ?_)
  have heq := scaled_biased (fun _ => False) (jointSample ht len e H N)
  unfold scaleOf boost at heq
  simp only [show ticket False = 0 by simp [ticket],add_zero,mean_const,one_mul] at heq
  exact heq

end Circuits

end
end FerayNonpower.Joint
