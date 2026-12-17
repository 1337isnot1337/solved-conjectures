import Conjectures.JointWordSlotLinear

/-! A time-dependent sign on the centered test is allowed. This gives
an absolute estimate even when the other circuits in a product also
change during each round. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m] {M L C : ℝ}
    {F G : SlotTest ℕ (ZMod m)} {z : SlotState ℕ (ZMod m)}

def signedRewards (F G : SlotTest ℕ (ZMod m)) (r : ℕ) :
    ℕ → (ℕ → ℝ) → SlotTest ℕ (ZMod m)
  | 0, _ => 0
  | n+1, a => combine 1 1 (combine (a 0) (-1) F G)
      ((slotKernel insertFront)^[r] (signedRewards F G r n (fun j => a (j+1))))

theorem regular_signed (h : RegularSlot F M) (g : RegularSlot G L) (r n : ℕ) (a : ℕ → ℝ) :
    ∃ B, RegularSlot (signedRewards F G r n a) B := by
  induction n generalizing a with
  | zero =>
    rw [signedRewards]
    exact ⟨0,measurable_const,le_rfl,fun _ _ => abs_zero.le⟩
  | succ n ih =>
    obtain ⟨B,hB⟩ := ih (fun j => a (j+1))
    exact ⟨_,(h.combine g (a 0) (-1)).combine (hB.iterate insertFront r) 1 1⟩

theorem signed_bound {b : ℝ → ℝ} (h : RegularSlot F M) (g : RegularSlot G L)
    (hc : 0 ≤ C) (hu : ∀ {A : Type} [Fintype A] [Nonempty A] (T : Trace ℕ A (ZMod m)),
      |T.eval F| - T.eval G ≤ b T.seed + C * meanGain T.x T.S)
    {r : ℕ} (hr : 0 < r) (n : ℕ) {a : ℕ → ℝ} (ha : ∀ j, |a j| ≤ 1) :
    PotentialBound (signedRewards F G r n a) (fun t => n * b t) C := by
  induction n generalizing a with
  | zero =>
    intro A _ _ T
    simp only [signedRewards,Trace.eval,Pi.zero_apply,mean_const,Nat.cast_zero,zero_mul,zero_add]
    exact mul_nonneg hc (sub_nonneg.mpr T.mass_le)
  | succ n ih =>
    intro A _ _ T
    obtain ⟨B,hB⟩ := regular_signed h g r n (fun j => a (j+1))
    have hi : PotentialBound (signedRewards F G r n (fun j => a (j+1))) (fun t => n * b t) C :=
      fun R => ih (a := fun j => a (j+1)) (fun _ => ha _) R
    have he := hi.positive insertFront hB hc hr T
    have hh : a 0 * T.eval F ≤ |T.eval F| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ha 0)
    have eq (u v : ℝ) (H I : SlotTest ℕ (ZMod m)) :
        T.eval (combine u v H I) = u * T.eval H + v * T.eval I := by
      simp only [Trace.eval,combine,mean_add,mean_smul]
    rw [signedRewards,eq,eq,Nat.cast_succ]
    linarith only [he,hh,hu T]

theorem signed_value (h : RegularSlot F M) (g : RegularSlot G L) (r n d : ℕ)
    (a : ℕ → ℝ) (hz : GoodMass z.1) :
    ((slotKernel insertFront)^[d] (signedRewards F G r n a)) z =
      ∑ j ∈ range n, (a j * ((slotKernel insertFront)^[d + j * r] F) z -
        ((slotKernel insertFront)^[d + j * r] G) z) := by
  induction n generalizing d a with
  | zero =>
    have he : slotKernel insertFront (0 : SlotTest ℕ (ZMod m)) = 0 := by
      funext t
      simp [slotKernel,slotTerm,afterPlay,mean_const]
    rw [signedRewards,Function.iterate_fixed he,sum_range_zero]
    rfl
  | succ n ih =>
    obtain ⟨B,hB⟩ := regular_signed h g r n (fun j => a (j+1))
    rw [signedRewards,power_combine (h.combine g _ _) (hB.iterate insertFront r) _ _ d hz,
      power_combine h g _ _ d hz,one_mul,one_mul,neg_one_mul,← sub_eq_add_neg,
      ← Function.iterate_add_apply,ih,Finset.sum_range_succ']
    simp only [zero_mul,add_zero,Nat.succ_mul,add_assoc,add_comm,add_left_comm]

theorem absolute_budget {b : ℝ → ℝ} (h : RegularSlot F M) (g : RegularSlot G L)
    (hc : 0 ≤ C) (hu : ∀ {A : Type} [Fintype A] [Nonempty A] (T : Trace ℕ A (ZMod m)),
      |T.eval F| - T.eval G ≤ b T.seed + C * meanGain T.x T.S)
    {r : ℕ} (hr : 0 < r) (n : ℕ) (hz : GoodMass z.1) (i : ℕ) :
    (∑ j ∈ range n, (|((slotKernel insertFront)^[j * r] F) z| -
      ((slotKernel insertFront)^[j * r] G) z)) ≤ n * b (z.1 i) + C := by
  let a := fun j : ℕ => if 0 ≤ ((slotKernel insertFront)^[j * r] F) z then (1 : ℝ) else -1
  have ha (j) : |a j| ≤ 1 := by unfold a; split <;> simp
  have hv := signed_value h g r n 0 a hz
  simp only [Function.iterate_zero_apply,zero_add] at hv
  have hb : PotentialBound (signedRewards F G r n a) (fun t => n * b t) C :=
    fun T => signed_bound h g hc hu hr n ha T
  refine le_trans ?_ (hb.initial hc z hz i)
  rw [hv]
  refine sum_le_sum fun j _ => le_of_eq ?_
  unfold a
  split
  · next hj => rw [abs_of_nonneg hj,one_mul]
  · next hj => rw [abs_of_neg (not_le.mp hj),neg_one_mul]


end
end FerayNonpower.Joint
