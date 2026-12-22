import Conjectures.FourierFixedPeriod

/-! Agreement on a fixed subspace determines the output precisely
when that subspace contains the spectral support. -/

namespace FourierDim.Fixed
open Finset Project
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

theorem determines_iff (f : G → ℝ) (D : Submodule (ZMod 2) G) :
    (∀ x y : Input G, (∀ a ∈ D, x a = y a) → eval f x = eval f y) ↔
      Submodule.span (ZMod 2) (Pairs.support f : Set G) ≤ D := by
  constructor
  · intro test
    apply Submodule.span_le.mpr
    intro a ha
    by_contra out
    have h : D.mkQ a ≠ 0 := fun bad => out ((Submodule.Quotient.mk_eq_zero D).mp bad)
    obtain ⟨z,hz⟩ := separates h
    let x := z.comp D.mkQ
    have period (y : Input G) : eval f (x+y) = eval f y := by
      apply test
      intro b hb
      have zero : D.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero D).mpr hb
      simp [x,zero]
    have xa := (period_iff f x).mp period a ha
    exact hz (xa.trans (map_zero z).symm)
  · intro sub x y eq
    apply sum_congr rfl
    intro a _
    by_cases h : f a = 0
    · rw [h,zero_mul,zero_mul]
    have mem : a ∈ (Pairs.support f : Set G) := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [sign,sign,eq a (sub (Submodule.subset_span mem))]

end
end FourierDim.Fixed
