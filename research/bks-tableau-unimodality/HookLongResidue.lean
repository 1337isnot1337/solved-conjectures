import HookQuadratic
import Mathlib.Data.Nat.ModEq

/-! # Counting pairs of complementary multiples in the middle half -/

namespace HookAudit.Long
open Finset

def slices (i r s : ℕ) :=
  (range (i+1)).filter fun x => i/4 ≤ x ∧ i/4 ≤ i-x ∧ r ∣ x ∧ s ∣ i-x

variable {i r s : ℕ}

private theorem middle {a z t : ℕ}
    (small : z < t) (h : r ∣ a+z) (g : s ∣ i-(a+z))
    (u : r ∣ t) (v : s ∣ t) (e : a = i/4) :
    (i-2*a)/t ≤ (slices i r s).card := by
  let L := (i-2*a)/t
  change L ≤ _
  rw [← card_range L]
  refine card_le_card_of_injOn (fun j => a+z+t*j) ?_ ?_
  · intro j m
    have k := mem_range.mp m
    have hi := (Nat.mul_le_mul_left t k).trans (Nat.mul_div_le _ _)
    rw [Nat.mul_succ] at hi
    have v' : s ∣ i-(a+z+t*j) := by
      rw [← Nat.sub_sub]
      exact Nat.dvd_sub g (v.mul_right _)
    change a+z+t*j ∈ slices i r s
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega,
      dvd_add h (u.mul_right _),v'⟩
  intro j _ k _ b
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) (Nat.add_left_cancel b)

theorem slice_count (hr : 0 < r) (hs : 0 < s) (cop : Nat.Coprime r s)
    (high : 4*(r*s) ≤ i) : i ≤ 4*(r*s)*(slices i r s).card := by
  let a := i/4
  let t := r*s
  have ht : 0 < t := Nat.mul_pos hr hs
  have ea : 4*a ≤ i := by unfold a; omega
  have high' : 4*t ≤ i := high
  let b := (a+1)*r-a
  let z := Nat.chineseRemainder cop b (i-a)
  have small : z.val < t := Nat.chineseRemainder_lt_mul cop _ _ hr.ne' hs.ne'
  have h : r ∣ a+z.val := by
    have eq : a+b = (a+1)*r := by
      have l := Nat.mul_le_mul_left (a+1) hr
      unfold b
      omega
    have e := z.property.1.add_left a
    rw [eq] at e
    exact Nat.modEq_zero_iff_dvd.mp (e.trans (dvd_mul_left r (a+1)).modEq_zero_nat)
  have g : s ∣ i-(a+z.val) := by
    have e := z.property.2.add_left a
    rw [Nat.add_sub_of_le (by omega : a ≤ i)] at e
    exact e.dvd'
  have u := middle small h g (dvd_mul_right _ _) (dvd_mul_left _ _) rfl
  have lo := Nat.div_add_mod (i-2*a) t
  have hi := Nat.mod_lt (i-2*a) ht
  have x := Nat.mul_le_mul_left t u
  change i ≤ 4*t*(slices i r s).card
  rw [mul_assoc]
  omega

end HookAudit.Long
