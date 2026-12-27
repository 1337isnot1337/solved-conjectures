import GapSetup

/-!
# Translating the matrix at a partner unit

The matrix at zero comes from Lemma 6 of twinheterodox, *One lighter label
in Letac’s dice problem*. For a later partner unit the predecessor exclusions
replace the direct low-index argument above the diagonal.
-/

namespace LetacGapExcess.Setup

open Finset

/- The first row never enters the argument. Deleting the diagonal, shifting
the rows up by one and keeping the first m columns gives a triangular matrix.
Reflection in the other diagonal turns its row sums into column sums. -/
private theorem staircase {m : ℕ} {a : ℝ} (A : ℕ → ℕ → ℝ)
    (ha : a < 1) (hn : ∀ i k, 0 ≤ A i k) (hd : ∀ i, A i i = 1 - a)
    (hr : ∀ i, 0 < i → i ≤ m → ∑ k ∈ range (m + 1), A i k = 1)
    (hb : ∀ i k, 0 < i → i < k → k ≤ m → Binary (A i k))
    (hs : ∀ i k, i ≤ m → k ≤ m → A i k = A (m - k) (m - i)) :
    ∀ i k, k < i → i ≤ m → A i k = if i = k + 1 then a else 0 := by
  have upper (i k : ℕ) (hi : 0 < i) (hik : i < k) (hk : k ≤ m) : A i k = 0 := by
    apply (hb i k hi hik hk).resolve_right
    intro h
    have hsum := sum_erase_add (range (m + 1)) (A i) (mem_range.mpr (Nat.lt_succ_of_le hk))
    have hmem : i ∈ (range (m + 1)).erase k := by
      exact mem_erase.mpr ⟨hik.ne, mem_range.mpr (by omega)⟩
    have hpos := single_le_sum (f := A i) (fun l _ => hn i l) hmem
    rw [hr i hi (by omega), h] at hsum
    rw [hd] at hpos
    linarith
  let R (i k : ℕ) := if k ≤ i then A (i + 1) k else 0
  have nonneg (i k : ℕ) : 0 ≤ R i k := by
    dsimp [R]
    split
    · exact hn _ _
    · exact le_rfl
  have above (i k : ℕ) (hik : i < k) : R i k = 0 := ite_eq_right (not_le.mpr hik)
  have row (i : ℕ) (hi : i < m) : ∑ k ∈ range m, R i k = a := by
    have hi' : i + 1 ∈ range (m + 1) := mem_range.mpr (by omega)
    calc
      _ = ∑ k ∈ range (m + 1), R i k := by rw [sum_range_succ, above i m hi, add_zero]
      _ = ∑ k ∈ (range (m + 1)).erase (i + 1), R i k :=
        (sum_erase _ (above i (i + 1) (by omega))).symm
      _ = ∑ k ∈ (range (m + 1)).erase (i + 1), A (i + 1) k := by
        apply sum_congr rfl
        intro k hk
        obtain ⟨hne, hk⟩ := mem_erase.mp hk
        have := mem_range.mp hk
        by_cases h : k ≤ i
        · exact ite_eq_left h
        · rw [above i k (by omega), upper (i + 1) k (by omega) (by omega) (by omega)]
      _ = a := by
        have he := sum_erase_add (range (m + 1)) (A (i + 1)) hi'
        rw [hd, hr (i + 1) (by omega) hi] at he
        linarith
  have col (k : ℕ) (hk : k < m) : ∑ i ∈ range m, R i k = a := by
    rw [← row (m - 1 - k) (by omega)]
    apply sum_bij' (fun i _ => m - 1 - i) (fun i _ => m - 1 - i)
    · intro i _
      exact mem_range.mpr (by omega)
    · intro i _
      exact mem_range.mpr (by omega)
    · intro i hi
      have := mem_range.mp hi
      omega
    · intro i hi
      have := mem_range.mp hi
      omega
    · intro i hi
      have := mem_range.mp hi
      by_cases h : k ≤ i
      · dsimp [R]
        rw [ite_eq_left h, ite_eq_left (by omega), hs (i + 1) k (by omega) hk.le,
          show m - 1 - k + 1 = m - k by omega, show m - 1 - i = m - (i + 1) by omega]
      · rw [above i k (by omega), above _ _ (by omega)]
  intro i k hki him
  have h := triangular nonneg above row col k (by omega) (i - 1) (by omega)
  dsimp [R] at h
  rw [ite_eq_left (by omega), show i - 1 + 1 = i by omega] at h
  rw [h]
  split <;> split <;> first | rfl | omega

variable (S : Setup)

private theorem combine {D : Set ℕ} {x y : ℕ} (hx : Generated D x) (hy : Generated D y) :
    Generated D (x + y) := by
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨r, hr, rfl⟩ := hy
  refine ⟨l ++ r, ?_, List.sum_append⟩
  intro e he
  exact (List.mem_append.mp he).elim (hl e) (hr e)

/- A positive gap sum is a positive multiple of r plus a sum of excesses.
At a predecessor y of j, the light term in the equation at t+y vanishes.
Each positive unit moves to another predecessor, strictly decreasing y. -/
private theorem predecessor_binary (j : ℕ) (hj : j < (S.p + 1) * S.r)
    (hex : ∀ i k z : ℕ, 0 < k → Generated S.D z → i + z + k * S.r = j → ¬ S.IsUnit i) :
    ∀ i l : ℕ, i < l → l ≤ S.m →
      Binary (S.b (S.t + (j : ℤ) + S.u i - S.u l)) := by
  have aux : ∀ n : ℕ, ∀ y : ℤ, y < n → ∀ k z : ℕ, 0 < k → Generated S.D z →
      y + z + (↑(k * S.r) : ℤ) = j → Binary (S.b (S.t + y)) := by
    intro n
    induction n with
    | zero =>
      intro y hy _ _ _ _ _
      exact S.below _ (by omega)
    | succ n ih =>
      intro y hy k z hk hz he
      by_cases hneg : y < 0
      · exact S.below _ (by omega)
      apply S.solve_zero
      · rw [show (S.t : ℤ) + y - S.t = y by omega]
        have hkr := Nat.mul_le_mul_right S.r (show 1 ≤ k from hk)
        rw [one_mul] at hkr
        rw [Nat.succ_mul] at hj
        have := S.ht
        apply (S.below y (by omega)).resolve_right
        intro hunit
        apply hex y.toNat k z hk hz (by omega)
        exact (show (y.toNat : ℤ) = y by omega) ▸ hunit
      · intro i hi him
        obtain ⟨w, hw, hu⟩ := S.gap_sum 0 i hi him
        rw [S.u_zero, zero_add, Nat.sub_zero] at hu
        have := S.r_le_u i hi him
        have := S.hr
        rw [add_sub_assoc]
        apply ih (y - S.u i) (by omega) (k + i) (z + w) (by omega) (combine hz hw)
        rw [Nat.add_mul]
        omega
  intro i l hil hlm
  obtain ⟨z, hz, he⟩ := S.gap_sum i l hil hlm
  rw [show (S.t : ℤ) + j + S.u i - S.u l = S.t + ((j : ℤ) + S.u i - S.u l) by omega]
  exact aux (j + S.u i + 1) _ (by omega) (l - i) z (by omega) hz (by omega)

/-- The matrix at a translated partner unit gives the diagonal weight,
the consecutive-gap weights and the zeros at longer unit distances. -/
theorem matrix (j : ℕ) (hj : j < (S.p + 1) * S.r) (hu : S.IsUnit j)
    (hex : ∀ i k z : ℕ, 0 < k → Generated S.D z → i + z + k * S.r = j → ¬ S.IsUnit i) :
    S.Anchor j := by
  have hb := S.predecessor_binary j hj hex
  have hdiag : S.b (S.t + (j : ℤ)) = 1 - S.a := by
    apply S.solve_one
    · rwa [show (S.t : ℤ) + j - S.t = j by omega]
    intro k hk hkm
    simpa using hb 0 k hk hkm
  let A (i k : ℕ) := S.b (S.t + (j : ℤ) + S.u i - S.u k)
  have hd (i : ℕ) : A i i = 1 - S.a := by simpa [A] using hdiag
  have hn (i k : ℕ) : 0 ≤ A i k := S.hb _
  refine ⟨hdiag, staircase A S.ha' hn hd ?_ (fun i k _ => hb i k) ?_⟩
  · intro i hi him
    have hz := S.overfill j hu i 0 him (Nat.zero_le _) hi.ne'
    rw [S.u_zero, Nat.cast_zero, sub_zero] at hz
    have hc := S.hconv (S.t + (j : ℤ) + S.u i)
    rw [show (S.t : ℤ) + j + S.u i - S.t = j + (S.u i : ℤ) by omega,
      hz, mul_zero, add_zero] at hc
    apply hc.resolve_left
    have hm : i ∈ range (S.m + 1) := mem_range.mpr (by omega)
    have hp := single_le_sum (f := A i) (fun k _ => hn i k) hm
    rw [hd] at hp
    exact (lt_of_lt_of_le (sub_pos.mpr S.ha') hp).ne'
  · intro i k hi hk
    have := S.hsym i hi
    have := S.hsym k hk
    dsimp [A]
    congr 1
    omega

end LetacGapExcess.Setup
