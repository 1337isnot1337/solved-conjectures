import Conjectures.GrekosGrowthMark

/-!
# One band of constant digits per multiplicity

Concatenate marks from GrekosGrowthMark in increasing order of digit
position. The old part remains below the starting place of the next
band, so adding it cannot affect a digit of that band.
-/

namespace GrekosExact
open GrekosOrderGrowth.Block

private theorem bands_lt {X M : ℕ} (hX : 0 < X) (hM : 0 < M)
    (a : ℕ → ℕ) (ha : ∀ r, a r < M) (w n : ℕ) :
    ∃ b : ℕ, b < place X M (n * w) ∧ X ∣ b ∧
      ∀ r, 1 ≤ r → r ≤ n → ∀ i, (r-1) * w ≤ i → i < r * w → digit X M i b = a r := by
  induction n with
  | zero =>
    exact ⟨0, place_pos hX hM _, dvd_zero _, fun r hr hr' => by omega⟩
  | succ n ih =>
    obtain ⟨u, small, dvd, bands⟩ := ih
    let Y := place X M (n * w)
    let v := mark Y M (a (n+1)) w
    have hY : 0 < Y := place_pos hX hM _
    have high : Y ∣ v := mark_dvd _ _ _ _
    refine ⟨u + v, ?_, dvd_add dvd ((start_dvd (n * w)).trans high), ?_⟩
    · have shift : place X M (n.succ * w) = Y * M^w := by
        simp only [Y, place, Nat.succ_mul, pow_add, mul_assoc]
      have bound : v < Y * M^w := mark_lt hY (ha _) w
      obtain ⟨q, eq⟩ := high
      rw [eq] at bound
      rw [shift, eq, Nat.add_comm u]
      calc
        Y * q + u < Y * q + Y := Nat.add_lt_add_left small _
        _ = Y * (q + 1) := (Nat.mul_succ _ _).symm
        _ ≤ Y * M^w := Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left bound)
    intro r hr hr' i lo hi
    by_cases old : r ≤ n
    · have eq : u + v ≡ u [MOD Y] := by
        obtain ⟨q, hq⟩ := high
        rw [hq]
        exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
      have lt := hi.trans_le (Nat.mul_le_mul_right w old)
      exact (digit_congruent lt eq).trans (bands r hr old i lo hi)
    have last : r = n + 1 := by omega
    subst r
    rw [Nat.succ_sub_one] at lo
    rw [Nat.succ_mul] at hi
    have div : (u + v) / Y = v / Y := by
      obtain ⟨q, hq⟩ := high
      rw [hq, Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt small, zero_add,
        Nat.mul_div_cancel_left _ hY]
    have shift : place X M i = Y * M^(i - n * w) := by
      unfold Y place
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le lo]
    rw [digit, shift, ← Nat.div_div_eq_div_mul, div, Nat.div_div_eq_div_mul]
    exact mark_digit (L := w) (j := i - n * w) hY (ha _) (by omega)

/-- For every multiplicity from one through h - 1 the mark has a band
of 4h digits with value ⌊4(h + 1) / r⌋. -/
theorem exists_bands {X M h : ℕ} {B : Finset ℕ} (hh : 3 ≤ h) (hX : 0 < X)
    (s : Alphabet (h+1) M B) :
    ∃ b : ℕ, X ≤ b ∧ X ∣ b ∧ ∀ r, 1 ≤ r → r ≤ h-1 →
      ∀ i, (r-1) * (4*h) ≤ i → i < r * (4*h) → digit X M i b = 4*(h+1)/r := by
  have large := s.large
  have digits (r : ℕ) : 4*(h+1)/r < M :=
    (Nat.div_le_self _ _).trans_lt (by omega)
  obtain ⟨b, _, dvd, bands⟩ :=
    bands_lt hX (by omega : 0 < M) (fun r => 4*(h+1)/r) digits (4*h) (h-1)
  refine ⟨b, ?_, dvd, bands⟩
  by_contra! small
  have first := bands 1 le_rfl (by omega) 0 (by simp) (by simp; omega)
  simp [digit, place, Nat.div_eq_of_lt small] at first

end GrekosExact
