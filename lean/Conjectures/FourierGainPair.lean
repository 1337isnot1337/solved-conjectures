import Conjectures.FourierEnergyGain
import Conjectures.FourierNoiseResult
import Conjectures.FourierShiftResult

/-! Transfer a probability of distinct neighboring vertices with close noise
translates to the count of support elements with a companion. -/

namespace FourierDim.Info.Walk
open Finset Energy Module
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
variable {X S : Finset G} {E : Type} [Fintype E]

theorem charge (T : Walk ↥X E ↥S) (sub : X ⊆ S) {M : ℝ} (pos : 0 ≤ M)
    (cap : ∀ u, T.p u ≤ M) (p : G → ℝ)
    (close : 1/2 ≤ T.pair_avg (fun u v =>
      if u ≠ v ∧ tv p (fun z => p (z+(u.val-v.val))) ≤ 1/2 then 1 else 0)) :
    1/2 ≤ ((collided S (Submodule.span (ZMod 2)
      {d | tv p (fun z => p (z+d)) ≤ 1/2})).card:ℝ) * M := by
  let D := Submodule.span (ZMod 2) {d | tv p (fun z => p (z+d)) ≤ 1/2}
  let C := collided S D
  let I := fun u : ↥X => if u.val ∈ C then (1:ℝ) else 0
  have h : 1/2 ≤ T.pair_avg (fun u _ => I u) := by
    apply close.trans
    apply T.pair_mono
    intro u v
    split
    · next good =>
        have mem : u.val - v.val ∈ D := Submodule.subset_span good.2
        have e := (Submodule.Quotient.mk_eq_zero D).mpr mem
        change D.mkQ (u.val - v.val) = 0 at e
        rw [map_sub,sub_eq_zero] at e
        have hc : u.val ∈ C := mem_filter.mpr ⟨sub u.property,v.val,sub v.property,
          fun eq => good.1 (Subtype.ext eq.symm),e.symm⟩
        simp [I,hc]
    · simp only [I]
      split <;> norm_num
  rw [T.pair_left] at h
  let U := univ.filter fun u : ↥X => u.val ∈ C
  have n : U.card ≤ C.card := card_le_card_of_injOn Subtype.val
    (fun _ hx => (mem_filter.mp hx).2) Subtype.val_injective.injOn
  apply h.trans
  change ∑ u : ↥X, T.p u * (if u.val ∈ C then 1 else 0) ≤ (C.card:ℝ) * M
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  have b := sum_le_sum (s:=U) fun u _ => cap u
  rw [sum_const,nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) pos)

end
end FourierDim.Info.Walk
