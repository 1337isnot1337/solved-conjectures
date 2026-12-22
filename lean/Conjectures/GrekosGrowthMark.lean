import Conjectures.GrekosGrowthDigits

/-! The new mark has the same nonzero digit in every position of
the block. It is a multiple of the old period. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

namespace Block
variable {P : Set ℕ} {h m n R X M L i j a b V : ℕ} {B : Finset ℕ}

def mark (X M a L : ℕ) := ∑ j ∈ range L, place X M j * a

theorem mark_succ (X M a L : ℕ) :
    mark X M a (L+1) = mark X M a L + place X M L * a := sum_range_succ _ _

theorem mark_dvd (X M a L : ℕ) : X ∣ mark X M a L :=
  dvd_sum fun _ _ => dvd_mul_of_dvd_left (start_dvd _) _

theorem mark_large (X M : ℕ) (ha : 0 < a) (hl : 0 < L) : X ≤ mark X M a L := by
  have e : X*a ≤ mark X M a L := by
    simpa only [place_zero,mark] using single_le_sum (f:=fun j => place X M j * a)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hl)
  exact (Nat.le_mul_of_pos_right _ ha).trans e

theorem mark_lt (hx : 0 < X) (ha : a < M) (L : ℕ) :
    mark X M a L < place X M L := by
  induction L with
  | zero => simpa [mark] using hx
  | succ L ih =>
    rw [mark_succ,place_succ]
    have e := Nat.mul_le_mul_left (place X M L) ha
    rw [Nat.mul_succ] at e
    omega

theorem mark_digit (hx : 0 < X) (ha : a < M) (hj : j < L) :
    digit X M j (mark X M a L) = a := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [mark_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact (digit_congruent lt (Nat.add_modulus_mul_modEq_iff.mpr
        (Nat.ModEq.refl _))).trans (ih lt)
    exact digit_add (place_pos hx (Nat.zero_lt_of_lt ha) _) (mark_lt hx ha _) ha

theorem mark_old (op : Ordinary P h m) (hd : m ∣ X) (M a L : ℕ) : mark X M a L ∈ P :=
  (op.periodic _ 0 (Nat.modEq_zero_iff_dvd.mpr (hd.trans (mark_dvd X M a L)))).mpr op.zero

theorem threshold (hm : 0 < m) (hh : 1 ≤ h) (R : ℕ) :
    ∃ X : ℕ, m ∣ X ∧ R < X ∧ h*(R+m) < X := by
  have ht : h*(R+m) < m*(h*(R+m)+1) := Nat.le_mul_of_pos_left _ hm
  exact ⟨_,dvd_mul_right _ _,((Nat.le_add_right R m).trans
    (Nat.le_mul_of_pos_left _ hh)).trans_lt ht,ht⟩

end Block
end
end GrekosOrderGrowth
