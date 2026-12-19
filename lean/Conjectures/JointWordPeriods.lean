import Conjectures.JointWordSlotRegular

/-! Over any positive number of moves the first expected mass gain
alone can be used. This keeps the bound uniform in the period of the
stationarity identity. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P G : Type} [Fintype G] [AddCommGroup G] [MeasurableSpace G]
    {F H : SlotTest P G} {M L C : ℝ} {b : ℝ → ℝ}

omit [Fintype G] [AddCommGroup G] in
theorem RegularSlot.add (h : RegularSlot F M) (h' : RegularSlot H L) :
    RegularSlot (F + H) (M + L) :=
  ⟨h.1.add h'.1,add_nonneg h.2.1 h'.2.1,fun z hz =>
    (abs_add_le _ _).trans (add_le_add (h.2.2 z hz) (h'.2.2 z hz))⟩

variable [MeasurableAdd₂ G] [MeasurableSub₂ G] [Countable P]
    (e : Option P ≃ P)

theorem RegularSlot.iterate (h : RegularSlot F M) (n : ℕ) :
    RegularSlot ((slotKernel e)^[n] F) M := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.kernel e

theorem PotentialBound.iterate (h : PotentialBound F b C) (hr : RegularSlot F M)
    (hc : 0 ≤ C) (n : ℕ) : PotentialBound ((slotKernel e)^[n] F) b C := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro A _ _ T
    have hp := (hr.iterate e n).admissible e
    have hg : 0 ≤ meanGain T.x T.S := tsum_nonneg (flow_nonneg T.S T.nonneg T.total)
    exact (ih.kernel e T hp).trans (sub_le_self _ (mul_nonneg hc hg))

theorem PotentialBound.positive (h : PotentialBound F b C) (hr : RegularSlot F M)
    (hc : 0 ≤ C) {n : ℕ} (hn : 0 < n) {A : Type} [Fintype A] [Nonempty A] (T : Trace P A G) :
    T.eval ((slotKernel e)^[n] F) ≤ b T.seed + C * (1 - T.mass) - C * meanGain T.x T.S := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Function.iterate_succ_apply']
  exact PotentialBound.kernel e T (h.iterate e hr hc k) ((hr.iterate e k).admissible e)

def rewards (r : ℕ) (H : SlotTest P G) : ℕ → SlotTest P G
  | 0 => 0
  | n+1 => H + (slotKernel e)^[r] (rewards r H n)

theorem RegularSlot.rewards_bound (h : RegularSlot H M) (r n : ℕ) :
    RegularSlot (rewards e r H n) (n * M) := by
  induction n with
  | zero =>
    rw [rewards,Nat.cast_zero,zero_mul]
    exact ⟨measurable_const,le_rfl,fun _ _ => (abs_zero).le⟩
  | succ n ih =>
    rw [rewards,Nat.cast_succ,add_mul,one_mul,add_comm ((n : ℝ) * M)]
    exact h.add (ih.iterate e r)

theorem cumulative_bound (h : RegularSlot H M) (hc : 0 ≤ C)
    (hu : ∀ {A : Type} [Fintype A] [Nonempty A] (T : Trace P A G),
      T.eval H ≤ b T.seed + C * meanGain T.x T.S) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    PotentialBound (rewards e r H n) (fun t => n * b t) C := by
  induction n with
  | zero =>
    intro A _ _ T
    simp only [rewards,Trace.eval,Pi.zero_apply,mean_const,Nat.cast_zero,zero_mul,zero_add]
    exact mul_nonneg hc (sub_nonneg.mpr T.mass_le)
  | succ n ih =>
    intro A _ _ T
    rw [rewards]
    have he := ih.positive e (h.rewards_bound e r n) hc hr T
    have hh := hu T
    have ha (F : SlotTest P G) : T.eval (H + F) = T.eval H + T.eval F := mean_add _ _
    rw [ha,Nat.cast_succ]
    linarith only [he,hh]

end
end FerayNonpower.Joint
