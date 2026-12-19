import Conjectures.CostelloScale
import Conjectures.CostelloInterval

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

abbrev ringSize (a : I → ℤ) (n : ℕ) := modulus (scale a) n
def enc (a : I → ℤ) (j : Fin n) : ZMod (ringSize a n) := ((j.val+1:ℕ) : ZMod _)

theorem enc_val (a : I → ℤ) (j : Fin n) : (enc a j).val = j.val+1 :=
  ZMod.val_natCast_of_lt (lt_of_le_of_lt j.isLt (interval_lt a n))

theorem enc_inj (a : I → ℤ) : Function.Injective (@enc I _ n a) := by
  intro j k h
  have hv := congrArg ZMod.val h
  rw [enc_val,enc_val] at hv
  exact Fin.ext (Nat.add_right_cancel hv)

theorem inside_enc (a : I → ℤ) (j : Fin n) : Inside (scale a) (enc a j) := by
  rw [inside_iff (scale_pos _),enc_val]
  exact ⟨by omega,j.isLt⟩

theorem enc_onto (a : I → ℤ) {x : ZMod (ringSize a n)} (h : Inside (scale a) x) :
    ∃ j : Fin n, enc a j = x := by
  rw [inside_iff (scale_pos _)] at h
  refine ⟨⟨x.val-1,by omega⟩,?_⟩
  apply ZMod.val_injective
  rw [enc_val]
  dsimp;omega

theorem value_bound (a : I → ℤ) (x : I → Fin n) :
    |OddEquation.value a x| ≤ (mass a:ℤ) * n := by
  rw [OddEquation.value,mass,Nat.cast_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((x i).val:ℤ)+1)]
  have h : |a i| = ((a i).natAbs:ℤ) := (Int.natCast_natAbs _).symm
  rw [h]
  exact mul_le_mul_of_nonneg_left (by have := (x i).isLt;omega) (by positivity)

theorem enc_zero (a : I → ℤ) (x : I → Fin n) :
    linear a (enc a ∘ x) = 0 ↔ OddEquation.value a x = 0 := by
  have he : linear a (enc a ∘ x) = (OddEquation.value a x:ZMod (ringSize a n)) := by
    simp [linear,OddEquation.value,enc]
  rw [he,ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun hd => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ?_,fun h => by simp [h]⟩
  have hh := value_bound a x
  have hm : (mass a:ℤ)*n < (ringSize a n:ℤ) := by
    exact_mod_cast Nat.lt_succ_of_le (Nat.mul_le_mul_right n (mass_le a))
  rw [← Nat.cast_lt (α:=ℤ),Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (by positivity : (0:ℤ) ≤ ringSize a n)]
  exact hh.trans_lt hm

end
end Costello
