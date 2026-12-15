import Conjectures.JointWordPeriods

/-! A stationary comparison for a fixed period. Stationarity is required
only for the displayed sequence of tests, so no stationarity assumption
on arbitrary names of the slots is needed. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P G : Type} [MeasurableSpace G] {μ : Measure (SlotState P G)}
    [IsProbabilityMeasure μ] {F H : SlotTest P G} {M C : ℝ} {b : ℝ → ℝ}
    {r : ℕ}

theorem RegularSlot.integrable (h : RegularSlot F M) (hm : ∀ᵐ z ∂μ, GoodMass z.1) :
    Integrable F μ := by
  refine Integrable.of_bound h.1.aestronglyMeasurable M ?_
  filter_upwards [hm] with z hz
  rw [Real.norm_eq_abs]
  exact h.2.2 z hz

variable [Fintype G] [AddCommGroup G] (e : Option P ≃ P)

omit [Fintype G] [MeasurableSpace G] in
theorem PotentialBound.initial (h : PotentialBound F b C) (hc : 0 ≤ C)
    (z : SlotState P G) (hz : GoodMass z.1) (i : P) : F z ≤ b (z.1 i) + C := by
  have ht := h (Trace.start z.1 hz.1 hz.2 z.2 i)
  simp only [Trace.eval,Trace.mass,Trace.start,mean_const,sum_singleton] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_of_le_one_right hc (sub_le_self _ (hz.1 i))))

def PreservesRewards (μ : Measure (SlotState P G)) (r : ℕ) (H : SlotTest P G) :=
  ∀ n, (∫ z, (slotKernel e)^[r] (rewards e r H n) z ∂μ) = ∫ z, rewards e r H n z ∂μ

variable [MeasurableAdd₂ G] [MeasurableSub₂ G] [Countable P]

theorem rewards_mean (h : RegularSlot H M) (hm : ∀ᵐ z ∂μ, GoodMass z.1)
    (hs : PreservesRewards e μ r H) (n : ℕ) :
    (∫ z, rewards e r H n z ∂μ) = n * ∫ z, H z ∂μ := by
  induction n with
  | zero => simp only [rewards,Pi.zero_apply,integral_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    have hi := ((h.rewards_bound e r n).iterate e r).integrable hm
    rw [rewards]
    simp only [Pi.add_apply]
    rw [integral_add (h.integrable hm) hi,hs,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

theorem stationary_budget (h : RegularSlot H M) (hm : ∀ᵐ z ∂μ, GoodMass z.1)
    (hs : PreservesRewards e μ r H) (hr : 0 < r)
    (i : P) (hb : Integrable (fun z => b (z.1 i)) μ) (hc : 0 ≤ C)
    (hu : ∀ {A : Type} [Fintype A] [Nonempty A] (T : Trace P A G),
      T.eval H ≤ b T.seed + C * meanGain T.x T.S) :
    (∫ z, H z ∂μ) ≤ ∫ z, b (z.1 i) ∂μ := by
  by_contra! hh
  have hp := sub_pos.mpr hh
  obtain ⟨n,hn⟩ := exists_nat_gt (C / ((∫ z, H z ∂μ) - ∫ z, b (z.1 i) ∂μ))
  have he : ∀ᵐ z ∂μ, rewards e r H n z ≤ (n : ℝ) * b (z.1 i) + C := by
    filter_upwards [hm] with z hz
    exact PotentialBound.initial (F := rewards e r H n) (b := fun a => (n : ℝ) * b a)
      (fun T => cumulative_bound e h hc hu hr n T) hc z hz i
  have ht := integral_mono_ae ((h.rewards_bound e r n).integrable hm)
    ((hb.const_mul (n : ℝ)).add (integrable_const C)) he
  simp only [Pi.add_apply,integral_add (hb.const_mul (n : ℝ)) (integrable_const C),
    integral_const_mul,integral_const,probReal_univ,one_smul,rewards_mean e h hm hs] at ht
  linarith only [ht,(div_lt_iff₀ hp).mp hn]

end
end FerayNonpower.Joint
