import Conjectures.PostageDigits
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

theorem card_bound (ha : Covers A h n) : n ≤ A.card ^ h := by
  let f : (Fin h → ↥A) → ℤ := fun a => ∑ i, (a i).val
  let B := univ.image f
  have hu : (range n).image (Nat.cast : ℕ → ℤ) ⊆ B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨a,hm,he⟩ := ha i (mem_range.mp hi)
    exact mem_image.mpr ⟨fun j => ⟨a j,hm j⟩,mem_univ _,he⟩
  have hl := (card_le_card hu).trans card_image_le
  rw [card_image_of_injective _ Nat.cast_injective,card_range] at hl
  simpa using hl

theorem F_lower (pos : Bool) (hh : 0 < h) (n : ℕ) :
    n+1 ≤ (F pos h n + 1)^h := by
  obtain ⟨A,ha,he⟩ := attained pos hh n
  rw [← he]
  exact (card_bound ha.2).trans (Nat.pow_le_pow_left (card_insert_le _ _) h)

theorem F_upper (pos : Bool) (hr : 0 < r) (hn : n < r^h) : F pos h n ≤ h*r :=
  (F_le (n:=n) (h:=h) (A:=digits r h)
    ⟨digits_allowed pos _ _,(digits_cover hr h).mono (subset_insert _ _) hn⟩).trans
    (digits_card r h)

theorem power_bound (pos : Bool) (hh : 0 < h) (n : ℕ) : (F pos h n)^h ≤ (2*h)^h*n := by
  by_cases hn : n = 0
  · subst n
    have he : Basis pos ∅ h 0 := by
      refine ⟨fun _ _ hx => False.elim (notMem_empty _ hx),?_⟩
      intro i hi
      exact ⟨fun _ => 0,by simp,by simp [show i = 0 by omega]⟩
    have := F_le he
    simp [Nat.eq_zero_of_le_zero this,zero_pow hh.ne']
  have he : ∃ r : ℕ, n < (r+1)^h :=
    ⟨n,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow hh.ne' _)⟩
  let r := Nat.find he
  have hr : r^h ≤ n := by
    cases h' : r with
    | zero => simp [zero_pow hh.ne']
    | succ q =>
      have hu : q < Nat.find he := by change q < r;omega
      exact le_of_not_gt (Nat.find_min he hu)
  have hp : 1 ≤ r := by
    by_contra! hz
    have hs : n < (r+1)^h := Nat.find_spec he
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz),zero_add,one_pow] at hs
    omega
  calc
    _ ≤ (h*(r+1))^h := Nat.pow_le_pow_left (F_upper pos (Nat.succ_pos _) (Nat.find_spec he)) _
    _ ≤ (2*h*r)^h := Nat.pow_le_pow_left (by nlinarith) _
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ hr

end
end Postage
