import Conjectures.JointWordBiasedJoint

/-! Asymptotic independence of the ranked unmarked roots from any event
in the short profiles, even when several powers share a root. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] [∀ N, Nonempty (Ω N)]

theorem remove_bias (E : (N : ℕ) → Ω N → Prop) (f : (N : ℕ) → Ω N → ℝ) {r : ℝ}
    (h : Tendsto (fun N => uniformMean (f N)) atTop (𝓝 r))
    (he : Tendsto (fun N => biased (E N) (f N)) atTop (𝓝 r)) :
    Tendsto (fun N => uniformMean (fun x => ticket (E N x) * f N x) -
      uniformMean (fun x => ticket (E N x)) * r) atTop (𝓝 0) := by
  simp only [bias_identity]
  have hb : Tendsto (fun N => scaleOf (E N) * (biased (E N) (f N) - r)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp he) _ (half_pos hε)] with N hN
    rw [Real.dist_eq] at hN
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (zero_le_one.trans (scale_range (E N)).1)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (scale_range _).2 (abs_nonneg _))
      (by linarith only [hN])
  simpa only [sub_self,sub_zero] using hb.sub (h.sub_const r)

namespace Circuits

variable {I A J K : Type*} [Fintype I] [Fintype A] [Fintype J] [Fintype K]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop}

def gapAt (len : I → ℕ) (e : J ↪ I) (E : (N : ℕ) → Inputs target N → Prop)
    (F : (J → UnitRanks) → ℝ) (N : ℕ) :=
  uniformMean (fun g => ticket (E N g) * F (signedRanks ht len e N g)) -
    uniformMean (fun g => ticket (E N g)) *
      (∫ x, F x ∂Measure.pi (fun _ : J => (stickUnitLaw : Measure UnitRanks)))

theorem Roots.separate (h : c.Roots len) (he : Robust E)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (F : (J → UnitRanks) → ℝ) (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C)
    (hc : ∀ (u : ℕ → J → UnitRanks) (x : J → UnitRanks),
      Tendsto (fun k => familyDistance (u k) x) atTop (𝓝 0) →
        Tendsto (fun k => F (u k)) atTop (𝓝 (F x))) :
    Tendsto (gapAt ht len e E F) atTop (𝓝 0) :=
  remove_bias E (fun N g => F (signedRanks ht len e N g))
    (h.joint_l1 ht e hs F hb hc) (h.biased_l1 ht he e hs F hb hc)

theorem Roots.separate_short (h : c.Roots len)
    (e : J ↪ I) (hs : ∀ j, s.base (e j) = e j)
    (a : K → I) (ha : ∀ k, s.base (a k) = a k)
    (d : K → ℕ) (hd : ∀ k, 0 < d k) (D : ℕ) (B : ℕ → (K → Fin (D+1) → ℕ) → Prop)
    (F : (J → UnitRanks) → ℝ) (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C)
    (hc : ∀ (u : ℕ → J → UnitRanks) (x : J → UnitRanks),
      Tendsto (fun k => familyDistance (u k) x) atTop (𝓝 0) →
        Tendsto (fun k => F (u k)) atTop (𝓝 (F x))) :
    Tendsto (gapAt ht len e (fun N g => B N (shortBins ht len a d D g)) F) atTop (𝓝 0) :=
  h.separate ht (h.robust_short ht a ha d hd D B) e hs F hb hc
end Circuits

end
end FerayNonpower.Joint
