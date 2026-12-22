import Conjectures.PostageAlign

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def Window (p c : ℕ) (x : ℤ) := -(c:ℤ) ≤ x ∧ x ≤ (p:ℤ)+c

theorem Window.weaken {x : ℤ} {b : ℕ} (hx : Window p c x) (hc : c ≤ b) : Window p b x := by
  unfold Window at *
  omega

theorem Window.small {x : ℤ} (hx : Window p c x) (hc : c ≤ p) :
    |(x:ℝ)| ≤ 2*(p:ℝ) := by
  unfold Window at hx
  rw [abs_le]
  exact_mod_cast (show -(2*(p:ℤ)) ≤ x ∧ x ≤ 2*(p:ℤ) from by omega)

def Margin (p c : ℕ) (y : ℝ) := -(c:ℝ) ≤ (p:ℝ)*y ∧ (p:ℝ)*y ≤ p+(c:ℝ)

theorem Margin.of_unit {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) : Margin p c y := by
  have hc := Nat.cast_nonneg (α:=ℝ) c
  refine ⟨le_trans (by simp) (mul_nonneg (Nat.cast_nonneg _) hy),?_⟩
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hu).trans (le_add_of_nonneg_right hc)

theorem Margin.bound {y : ℝ} (hy : Margin p c y) (hp : 0 < p) (hc : c ≤ p) : |y| ≤ 2 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hc' : (c:ℝ) ≤ p := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ hp'
  rw [← abs_of_pos hp',← abs_mul,abs_le,abs_of_pos hp']
  unfold Margin at hy
  constructor <;> linarith

theorem Inverts.windows (hi : Inverts W U d) (hp : 0 < p) (hc : c ≤ p)
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    {x : J → ℤ} {y : J → ℝ} (he : M.frac (act W x) = ran W y)
    (hy : ∀ j, Margin p c (y j)) (j : J) :
    Window p (c + drift U W D) (x j) := by
  have hb := abs_le.mp (hi.close hm he (fun j => (hy j).bound hp hc) j)
  have ha := hy j
  unfold Margin at ha
  unfold re at hb
  have hw : -((c:ℝ)+drift U W D) ≤ (x j:ℝ) ∧ (x j:ℝ) ≤ (p:ℝ)+(c+drift U W D:ℝ) :=
    by constructor <;> linarith
  unfold Window
  exact_mod_cast hw

end
end Postage
