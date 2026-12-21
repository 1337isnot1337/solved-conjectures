import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Costello
open Finset
noncomputable section

open Filter

/-- The carry records exactly the small integral multiple when the test vanishes. -/
def carry (b m x : ℤ) : Finset.Icc (-b) b → Prop := fun z => x = m*z.val

theorem carry_equal {b m n x y : ℤ} (hm : 0 < m) (hx : |x| ≤ b*m)
    (h : carry b m x = carry b n y) (hd : m ∣ x) :
    ∃ z, x = m*z ∧ y = n*z := by
  obtain ⟨z,rfl⟩ := hd
  rw [abs_mul,abs_of_pos hm,mul_comm b] at hx
  have hz := abs_le.mp (le_of_mul_le_mul_left hx hm)
  let w : Finset.Icc (-b) b := ⟨z,mem_Icc.mpr hz⟩
  exact ⟨z,rfl,Eq.mp (congrFun h w) (by exact rfl)⟩

def line (a b : ℤ) (t : ℕ) := a+t*(b-a)

theorem line_test {m n x y : ℤ} (hm : 0 < m) (hn : m < n)
    (h : m ∣ x → ∃ z, x = m*z ∧ y = n*z) :
    ∀ᶠ t : ℕ in atTop, line m n t ∣ line x y t ↔ m ∣ x := by
  apply (eventually_ge_atTop (Int.natAbs ((n-m)*x - (y-x)*m)+1)).mono
  intro t ht
  have hp : (t:ℤ) < line m n t := by
    unfold line
    nlinarith [show (1:ℤ) ≤ n-m by omega]
  constructor
  · intro hd
    have he : line m n t ∣ (n-m)*x - (y-x)*m := by
      rw [show (n-m)*x - (y-x)*m =
        (n-m)*line x y t - (y-x)*line m n t by unfold line;ring]
      exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
    have hh := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
    obtain ⟨z,hz⟩ := hd
    refine ⟨z,mul_left_cancel₀ (show line m n t ≠ 0 by omega) ?_⟩
    calc
      _ = m * line x y t := by unfold line;linear_combination (t:ℤ) * hh
      _ = _ := by rw [hz];ring
  · intro hd
    obtain ⟨z,rfl,rfl⟩ := h hd
    exact ⟨z,by unfold line;ring⟩

variable {T : Type} [Fintype T]

theorem repeat_carries (m : ℕ → ℤ) (x : ℕ → T → ℤ) (b : T → ℤ)
    (hm : ∀ i, 0 < m i) (hi : StrictMono m) (hb : ∀ i a, |x i a| ≤ b a*m i) :
    ∃ i j : ℕ, i < j ∧ ∀ᶠ t : ℕ in atTop, ∀ a,
      line (m i) (m j) t ∣ line (x i a) (x j a) t ↔ m i ∣ x i a := by
  classical
  let f (i : ℕ) := fun a => carry (b a) (m i) (x i a)
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux (i j : ℕ) (hlt : i < j) (h : f i = f j) :
      ∀ᶠ t : ℕ in atTop, ∀ a, line (m i) (m j) t ∣ line (x i a) (x j a) t ↔ m i ∣ x i a :=
    eventually_all.mpr fun a => line_test (hm i) (hi hlt)
      (carry_equal (hm i) (hb i a) (congrFun h a))
  rcases hne.lt_or_gt with h|h
  · exact ⟨i,j,h,aux i j h he⟩
  · exact ⟨j,i,h,aux j i h he.symm⟩

end
end Costello
