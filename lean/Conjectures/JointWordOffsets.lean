import Conjectures.JointWordRoots

/-! A choice of the starting position of each circuit. Walking to a position
takes the least nonnegative number of steps. Only the last step wraps. -/

namespace FerayNonpower.Joint

open Finset
open scoped Classical
noncomputable section

namespace Circuits

variable {I A : Type*} (c : Circuits I A)

structure Starts where
  base : I → I
  inside : ∀ i, c.next.SameCycle (base i) i
  fixed : ∀ i, base (c.next i) = base i

/-- One can take any representative of each orbit. -/
theorem starts_exist : Nonempty c.Starts := by
  let S := Equiv.Perm.SameCycle.setoid c.next
  let f := fun i : I => Quotient.mk S i
  refine ⟨⟨fun i => (f i).out,?_,?_⟩⟩
  · intro i
    exact Quotient.exact (Quotient.out_eq (f i))
  · intro i
    have he : f (c.next i) = f i := Quotient.sound
      (show c.next.SameCycle (c.next i) i by simp [Equiv.Perm.SameCycle.rfl])
    rw [he]

variable {c} [Finite I] (s : c.Starts)

def offset (i : I) : ℕ := Nat.find (s.inside i).exists_nat_pow_eq

theorem reached (i : I) : (c.next ^ offset s i) (s.base i) = i :=
  Nat.find_spec (s.inside i).exists_nat_pow_eq

theorem first (i : I) (k : ℕ) (hk : (c.next ^ k) (s.base i) = i) : offset s i ≤ k :=
  Nat.find_min' (s.inside i).exists_nat_pow_eq hk

variable {len : I → ℕ}

theorem Roots.short_offset (h : c.Roots len) (i : I) : offset s i < len (s.base i) := by
  by_contra! hn
  have he : (c.next ^ (offset s i - len (s.base i))) (s.base i) = i := by
    have hr := reached s i
    conv_lhs at hr =>
      rw [← Nat.sub_add_cancel hn,pow_add,Equiv.Perm.mul_apply,h.closes]
    exact hr
  have hp := h.pos (s.base i)
  have hu := first s i _ he
  omega

theorem Roots.offset_next (h : c.Roots len) (i : I) :
    offset s (c.next i) =
      if offset s i + 1 = len (s.base i) then 0 else offset s i + 1 := by
  have hn : (c.next ^ (offset s i + 1)) (s.base i) = c.next i := by
    rw [pow_succ',Equiv.Perm.mul_apply,reached]
  split
  · next he =>
    rw [he,h.closes] at hn
    exact Nat.eq_zero_of_le_zero (first s (c.next i) 0 (by rw [s.fixed]; exact hn))
  · next he =>
    apply le_antisymm (first s (c.next i) _ (by rw [s.fixed]; exact hn))
    have hr := reached s (c.next i)
    rw [s.fixed] at hr
    cases e : offset s (c.next i) with
    | zero =>
      rw [e,pow_zero,Equiv.Perm.one_apply] at hr
      have hm := h.least (s.base i) _ (Nat.succ_pos _) (hn.trans hr.symm)
      have hl := h.short_offset s i
      omega
    | succ k =>
      rw [e,pow_succ',Equiv.Perm.mul_apply] at hr
      exact Nat.succ_le_succ (first s i k (c.next.injective hr))

end Circuits

end
end FerayNonpower.Joint
