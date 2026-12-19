import Conjectures.JointWordPowerComparison

/-! At any prescribed label the limiting distribution function is
the average of that of U / gcd(a,d), over the uniform residue a.
The endpoints and the entire real line are included. -/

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

omit [Fintype I] in
theorem soft_sandwich (i : I) (n d : ℕ) [NeZero d] (j : (N : ℕ) → Fin (N+1))
    {a b : ℝ} (hab : a < b) (N : ℕ) :
    let Δ := labelGap ht i n d (softCut a b) j N
    Δ + fixedMark ht i n (divideMean d (atMost a)) N 0 ≤
      fixedPower ht i n d (atMost b) N (j N) ∧
    fixedPower ht i n d (atMost a) N (j N) ≤
      Δ + fixedMark ht i n (divideMean d (atMost b)) N 0 := by
  have h₁ : fixedPower ht i n d (atMost a) N (j N) ≤ fixedPower ht i n d (softCut a b) N (j N) :=
    mean_mono fun _ => (softCut_bounds hab _).1
  have h₂ : fixedPower ht i n d (softCut a b) N (j N) ≤ fixedPower ht i n d (atMost b) N (j N) :=
    mean_mono fun _ => (softCut_bounds hab _).2
  have h₃ : fixedMark ht i n (divideMean d (atMost a)) N 0 ≤
      fixedMark ht i n (divideMean d (softCut a b)) N 0 :=
    mean_mono fun _ => mean_mono fun _ => (softCut_bounds hab _).1
  have h₄ : fixedMark ht i n (divideMean d (softCut a b)) N 0 ≤
      fixedMark ht i n (divideMean d (atMost b)) N 0 :=
    mean_mono fun _ => mean_mono fun _ => (softCut_bounds hab _).2
  dsimp only [labelGap]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem Roots.power_fixed_limit (h : c.Roots len) (hi : s.base i = i)
    (j : (N : ℕ) → Fin (N+1)) (d : ℕ) [NeZero d] (t : ℝ) :
    Tendsto (fun N => fixedPower ht i (len i) d (atMost t) N (j N))
      atTop (𝓝 (powerCDF d t)) := by
  have hc := (continuous_powerCDF d).continuousAt (x := t)
  apply tendsto_order.mpr
  constructor
  · intro u hu
    have hl : ∀ᶠ a in nhdsWithin t (Set.Iio t), a < t := self_mem_nhdsWithin
    have hv' : Tendsto (powerCDF d) (nhdsWithin t (Set.Iio t)) (𝓝 (powerCDF d t)) :=
      hc.continuousWithinAt
    obtain ⟨a,ha,hlo⟩ := (hl.and (hv'.eventually (lt_mem_nhds hu))).exists
    have hv := (h.power_continuous ht hi j d (continuous_softCut a t)).add
      (h.divided_cdf ht hi d a)
    rw [zero_add] at hv
    filter_upwards [hv.eventually (lt_mem_nhds hlo)] with N hn
    exact hn.trans_le (soft_sandwich ht i (len i) d j ha N).1
  intro u hu
  have hl : ∀ᶠ b in nhdsWithin t (Set.Ioi t), t < b := self_mem_nhdsWithin
  have hv' : Tendsto (powerCDF d) (nhdsWithin t (Set.Ioi t)) (𝓝 (powerCDF d t)) :=
    hc.continuousWithinAt
  obtain ⟨b,hb,hhi⟩ := (hl.and (hv'.eventually (gt_mem_nhds hu))).exists
  have hv := (h.power_continuous ht hi j d (continuous_softCut t b)).add
    (h.divided_cdf ht hi d b)
  rw [zero_add] at hv
  filter_upwards [hv.eventually (gt_mem_nhds hhi)] with N hn
  exact (soft_sandwich ht i (len i) d j hb N).2.trans_lt hn

end Circuits

end
end FerayNonpower.Joint
