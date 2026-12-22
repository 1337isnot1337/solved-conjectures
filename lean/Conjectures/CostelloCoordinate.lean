import Conjectures.CostelloCharacters
import Conjectures.CostelloProgression

namespace Costello
open Finset
noncomputable section

variable {q : ℕ} [NeZero q] {D n : ℕ}

def coordinate (x : ZMod q) := (x.val:ℝ)/q
def radius (D : ℕ) := (D:ℝ)⁻¹
def Inside (D : ℕ) (x : ZMod q) : Prop := 0 < coordinate x ∧ coordinate x < radius D
open scoped Classical in
def mask (D : ℕ) (x : ZMod q) : ℝ := if Inside D x then 1 else 0

omit [NeZero q] in
theorem mask_unit (D : ℕ) : UnitRange (mask (q:=q) D) :=
  fun x => by rw [mask];split <;> simp

theorem coord_mem (x : ZMod q) : coordinate x ∈ Set.Icc (0:ℝ) 1 := by
  have h : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  exact ⟨by unfold coordinate;positivity,(div_le_one h).mpr (by exact_mod_cast x.val_lt.le)⟩

theorem phase_coord (x : ZMod q) :
    chi 1 x = ((Circle.exp (2 * Real.pi * coordinate x)):ℂ) := by
  rw [chi,one_mul,ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp]
  rfl

theorem inside_iff (hD : 0 < D) (x : ZMod (modulus D n)) :
    Inside D x ↔ 1 ≤ x.val ∧ x.val ≤ n := by
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hp : (0:ℝ) < modulus D n := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Inside,coordinate,radius,← one_div,lt_div_iff₀ hp,div_lt_div_iff₀ hp hd,zero_mul,one_mul]
  refine and_congr (by exact_mod_cast Iff.rfl) ?_
  have he : (x.val:ℝ)*D < ↑(modulus D n) ↔ x.val*D < D*n+1 := by
    unfold modulus;norm_cast
  rw [he,Nat.lt_succ_iff,mul_comm x.val]
  exact Nat.mul_le_mul_left_iff hD

def near (a δ : ℝ) (x : ZMod q) : ℝ :=
  if |coordinate x-a| ≤ δ then 1 else 0

omit [NeZero q] in
theorem near_nonneg (a δ : ℝ) (x : ZMod q) : 0 ≤ near a δ x := by
  unfold near;split <;> simp

end
end Costello
