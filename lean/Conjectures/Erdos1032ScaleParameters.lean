import Conjectures.Erdos1032ScaleBudget
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Fixed column count and logarithmic row count for the network. -/

namespace Erdos1032
open Finset
open scoped Classical
noncomputable section

open Filter

private theorem choices (L F : ℕ) :
    ∃ R D : ℕ, 1 ≤ D ∧ 0 < R ∧ R ≤ D ∧ 2*L ≤ D ∧ 6*F ≤ D ∧ 4*F ≤ R := by
  refine ⟨4*F+1,2*L+6*F+(4*F+1)+1,?_⟩
  omega

theorem parameters :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ h : ℕ in atTop, ∃ k H R : ℕ,
      0 < k ∧ h ≤ H ∧ 0 < R ∧ R ≤ C ∧ H ≤ C*h ∧ Fintype.card (Lamp k) ≤ H ∧
      Nonempty (Address k H R (2^h)) ∧ Fintype.card (Batch k)*(R*2^h) +
        (∑ b : Batch k, Fintype.card (Items b)) ≤ H*(R*2^h) := by
  obtain ⟨R,D,pd,pr,rd,lf,ff,cols⟩ :=
    choices (Fintype.card (Lamp 1)) (Fintype.card (Family × Job))
  refine ⟨2*D,by omega,?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop D] with h ph big
  obtain ⟨u,small,wide,up⟩ := Scale.dyadic pd ph big
  have dh : D ≤ 2^u := (Nat.le_mul_of_pos_right D (by omega : 0 < h)).trans wide
  have hh : h ≤ 2^u := (Nat.le_mul_of_pos_left h pd).trans wide
  obtain ⟨lamp,count⟩ := Scale.fits (by omega : 1 ≤ h) small wide lf ff cols
  refine ⟨u+h,2^u,R,by omega,hh,pr,by omega,?_,lamp,
    Scale.address u h R pr (rd.trans dh),count⟩
  rw [mul_assoc]
  exact up

end
end Erdos1032
