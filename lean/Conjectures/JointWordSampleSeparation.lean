import Conjectures.JointWordSampleLimit

/-! A finite marked sample is asymptotically independent of events
on short cycle profiles. The events may change with the degree and
may involve several powers of the same root. -/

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

def sampleGap (len : I → ℕ) (e : J ↪ I) (E : (N : ℕ) → Inputs target N → Prop)
    (H : J → Reading (Fin k) m → ℝ) (N : ℕ) :=
  uniformMean (fun g => ticket (E N g) * jointSample ht len e H N g) -
    uniformMean (fun g => ticket (E N g)) * (∏ j, freshMean (H j))

theorem Roots.sample_separation (h : c.Roots len) (he : Robust E)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j) (hM : 1 ≤ M) (hH : ∀ j w, |H j w| ≤ M) :
    Tendsto (sampleGap ht len e E H) atTop (𝓝 0) :=
  remove_bias E (jointSample ht len e H)
    (h.samples ht e hs hM hH) (h.biased_samples ht he e hs hM hH)

theorem Roots.sample_short {K : Type} [Fintype K] (h : c.Roots len)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (a : K → I) (ha : ∀ i, s.base (a i) = a i)
    (d : K → ℕ) (hd : ∀ i, 0 < d i) (D : ℕ) (B : ℕ → (K → Fin (D+1) → ℕ) → Prop)
    (hM : 1 ≤ M) (hH : ∀ j w, |H j w| ≤ M) :
    Tendsto (sampleGap ht len e (fun N g => B N (shortBins ht len a d D g)) H)
      atTop (𝓝 0) :=
  h.sample_separation ht (h.robust_short ht a ha d hd D B) e hs hM hH

end Circuits

end
end FerayNonpower.Joint
