import Conjectures.GrekosGrowthMark

/-!
# Two consecutive blocks of prescribed digits

Concatenate two constant-digit marks from Conjectures.GrekosGrowthMark.
The lower mark lies below the starting place of the upper mark, so
division by that place removes it without a carry.
-/

namespace GrekosFour
open GrekosOrderGrowth.Block

/-- A multiple of the original place with seventeen digits equal to
sixteen followed by seventeen digits equal to eight. -/
theorem exists_bands {X M : ℕ} (hX : 0 < X) (hM : 40 < M) :
    ∃ b : ℕ, X ≤ b ∧ X ∣ b ∧ (∀ i < 17, digit X M i b = 16) ∧
      (∀ i, 17 ≤ i → i < 34 → digit X M i b = 8) := by
  let Y := place X M 17
  let u := mark X M 16 17
  let v := mark Y M 8 17
  have hY : 0 < Y := place_pos hX (by omega) _
  have small : u < Y := mark_lt hX (by omega) _
  have high : Y ∣ v := mark_dvd _ _ _ _
  have large : X ≤ u := mark_large _ _ (by decide) (by decide)
  refine ⟨u + v, large.trans (Nat.le_add_right _ _),
    dvd_add (mark_dvd _ _ _ _) ((start_dvd 17).trans high), ?_, ?_⟩
  · intro i hi
    have eq : u + v ≡ u [MOD Y] := by
      obtain ⟨q, hq⟩ := high
      rw [hq]
      exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    exact (digit_congruent hi eq).trans (mark_digit hX (by omega) hi)
  intro i lo hi
  have div : (u + v) / Y = v / Y := by
    obtain ⟨q, hq⟩ := high
    rw [hq, Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt small, zero_add,
      Nat.mul_div_cancel_left _ hY]
  have shift : place X M i = Y * M^(i-17) := by
    unfold Y place
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le lo]
  rw [digit, shift, ← Nat.div_div_eq_div_mul, div, Nat.div_div_eq_div_mul]
  exact mark_digit (L := 17) (j := i-17) hY (by omega : 8 < M) (by omega)

end GrekosFour
