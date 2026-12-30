import Conjectures.ZanelloGorensteinInterval.Construct
import Conjectures.ZanelloLevelInterval.Quartic

/-!
# The transfer theorem and quartic gaps

The transfer theorem in both ranges of socle degrees, and its application to the vectors
`(1, r, x, a, t)` of socle degree four. Only the entries in the degrees `5` and `d - 5` depend on
`x`.
-/

namespace ZanelloGorensteinInterval

open ZanelloLevelInterval (IsLevelHilbert IsLevelVector quartic_gap_iff)
open GorensteinHilbertMinima (growthFrom)

variable {K : Type*} [Field K] {r t e d : ℕ} {v : ℕ → ℕ}

/-- **Transfer theorem.** Let `e ≥ 2`, `r ≥ 3`, `t ≥ 1` and `d ≥ 2 e + 7`. Let `v` vanish above
degree `e`, with `v e = t` and `v 1 ≤ r`. The vector `h_l = C_l + C_{d-l} + a_l` is a Gorenstein
Hilbert function of socle degree `d` exactly if `v` is a level Hilbert function of socle degree
`e`. -/
theorem transfer_theorem (he : 2 ≤ e) (hr : 3 ≤ r) (ht : 1 ≤ t) (hd : 2 * e + 7 ≤ d)
    (hve : v e = t) (hv : ∀ j, e < j → v j = 0) (hv1 : v 1 ≤ r) :
    IsGorensteinHilbert K d (transferVec r t e d v) ↔ IsLevelHilbert K e v :=
  ⟨level_of_transfer hr ht (by omega) hd hve hv,
    transfer_of_level (by omega) ht (by omega) (by omega) hve hv1⟩

/-- **The transfer when the copies meet.** The socle degree is `2 e + 6`, and the entry of the
vector `a` in the middle degree `e + 3` is `2 t`. The number `growthFrom e (2 e - 1) (2 t)` is the
iterated Macaulay bound in degree `2 e - 1` from the entry `2 t` in degree `e`. -/
theorem transfer_theorem_overlap (he : 2 ≤ e) (hr : 3 ≤ r) (ht : 1 ≤ t) (hve : v e = t)
    (hv : ∀ j, e < j → v j = 0) (hv1 : v 1 ≤ r)
    (h11 : (t - 1) * v (e - 1) + growthFrom e (2 * e - 1) (2 * t) < v 1) :
    IsGorensteinHilbert K (2 * e + 6) (transferVec r t e (2 * e + 6) v) ↔ IsLevelHilbert K e v :=
  ⟨level_of_transfer_overlap hr ht he rfl hve hv h11,
    transfer_of_level (by omega) ht (by omega) le_rfl hve hv1⟩

/-- The vector `(1, r, x, a, t)`. -/
def quartic (r x a t : ℕ) (j : ℕ) : ℕ := [1, r, x, a, t].getD j 0

theorem quartic_eq_zero (r x a t : ℕ) : ∀ j, 4 < j → quartic r x a t j = 0 := by
  intro j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show 4 + j + 1 = j + 5 by omega]
  rfl

/-- Changing the middle entry of a quartic vector changes two entries of the transferred vector. -/
theorem transferVec_quartic (hd : 14 ≤ d) (r a t x : ℕ) :
    transferVec r t 4 d (quartic r x a t) = Function.update (Function.update
      (transferVec r t 4 d (quartic r 0 a t)) 5
        (coeffEntry r t 4 d 5 + coeffEntry r t 4 d (d - 5) + x)) (d - 5)
        (coeffEntry r t 4 d 5 + coeffEntry r t 4 d (d - 5) + x) := by
  have h2 : ∀ y, quartic r y a t 2 = y := fun _ => rfl
  have h0 : ∀ y j, j ≠ 2 → quartic r y a t j = quartic r 0 a t j := by
    intro y j hj
    rcases j with _ | _ | _ | _ | _ | j <;> first | rfl | exact absurd rfl hj
  funext l
  rw [Function.update_apply, Function.update_apply]
  split_ifs with h3 h4
  · rw [transferVec, ite_eq_left (by omega), copies, ite_eq_right (by omega),
      ite_eq_left (by omega), h3, show d - (d - 5) = 5 by omega, h2]
    omega
  · rw [transferVec, ite_eq_left (by omega), copies, ite_eq_left (by omega),
      ite_eq_right (by omega), h4, h2, add_zero]
  · rw [transferVec, transferVec]
    refine ite_congr rfl (fun h5 => ?_) fun _ => rfl
    congr 1
    rw [copies, copies]
    congr 1 <;> refine ite_congr rfl (fun h6 => ?_) fun _ => rfl
    · exact h0 _ _ (by omega)
    · exact h0 _ _ (by omega)

theorem transferVec_quartic_five (hd : 14 ≤ d) (r a t x : ℕ) :
    transferVec r t 4 d (quartic r x a t) 5 =
      coeffEntry r t 4 d 5 + coeffEntry r t 4 d (d - 5) + x := by
  rw [transferVec_quartic hd, Function.update_of_ne (by omega), Function.update_self]

theorem transferVec_quartic_reflected (hd : 14 ≤ d) (r a t x : ℕ) :
    transferVec r t 4 d (quartic r x a t) (d - 5) =
      coeffEntry r t 4 d 5 + coeffEntry r t 4 d (d - 5) + x := by
  rw [transferVec_quartic hd, Function.update_self]

theorem update_transferVec_quartic (hd : 14 ≤ d) (r a t x y : ℕ) :
    Function.update (Function.update (transferVec r t 4 d (quartic r x a t)) 5
      (coeffEntry r t 4 d 5 + coeffEntry r t 4 d (d - 5) + y)) (d - 5)
        (coeffEntry r t 4 d 5 + coeffEntry r t 4 d (d - 5) + y) =
      transferVec r t 4 d (quartic r y a t) := by
  rw [transferVec_quartic hd r a t x, transferVec_quartic hd r a t y]
  funext l
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-- A quartic vector with parameters for which both ranges of the transfer apply. -/
theorem exists_quartic_transfer (K : Type*) [Field K] {t : ℕ} (ht : 2 ≤ t) (hd : 14 ≤ d) :
    ∃ r a n : ℕ, 3 ≤ n ∧ (∀ x, IsLevelVector K [1, r, x, a, t] ↔
        x = (t + 1) * (n - 1) ∨ x = (t + 1) * n - t ∨ x = (t + 1) * n) ∧
      ∀ x, IsGorensteinHilbert K d (transferVec r t 4 d (quartic r x a t)) ↔
        IsLevelVector K [1, r, x, a, t] := by
  obtain ⟨G, hG⟩ : ∃ G, G = growthFrom 4 7 (2 * t) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 6 * (t * t) + 6 * G + 6 := ⟨_, rfl⟩
  have hC : 6 * (k + 2).choose 3 = (k + 2) * (k + 1) * k := by
    have h1 := Nat.add_one_mul_choose_eq (k + 1) 2
    have h2 := Nat.add_one_mul_choose_eq k 1
    rw [Nat.choose_one_right] at h2
    have h1' : (k + 2) * (k + 1).choose 2 = (k + 2).choose 3 * 3 := h1
    have h2' : (k + 1) * k = (k + 1).choose 2 * 2 := h2
    rw [show (k + 2) * (k + 1) * k = (k + 2) * ((k + 1) * k) by ring, h2',
      show (k + 2) * ((k + 1).choose 2 * 2) = (k + 2) * (k + 1).choose 2 * 2 by ring, h1']
    ring
  have hbig : t * t * k + G < (k + 2).choose 3 := by
    have h1 : k * k * k ≤ 6 * (k + 2).choose 3 := by
      rw [hC]
      gcongr <;> omega
    have h2 : 6 * (t * t * k) + 6 * (G * k) + 6 * k ≤ k * k * k := by
      calc 6 * (t * t * k) + 6 * (G * k) + 6 * k = 1 * k * k := by
            rw [one_mul]
            nth_rw 4 [hk]
            ring
        _ ≤ k * k * k := by gcongr; omega
    have h3 : G ≤ G * k := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have htt : t * 2 ≤ t * t := Nat.mul_le_mul_left t ht
  have hkt : 6 * t < (k + 1) * (k + 2) := by
    have : k + 1 ≤ (k + 1) * (k + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hn : 3 ≤ (k + 1).choose 2 := by
    have := Nat.choose_le_choose 2 (show 3 ≤ k + 1 by omega)
    exact this
  obtain ⟨p, hp⟩ : ∃ p, p = (k + 2).choose 3 - k := ⟨_, rfl⟩
  have hiff := quartic_gap_iff K (by omega : 3 ≤ k) ht hkt
  rw [← hp] at hiff
  refine ⟨t * p + k, p + t * k, (k + 1).choose 2, hn, hiff, fun x => ?_⟩
  have hv := quartic_eq_zero (t * p + k) x (p + t * k) t
  rcases hd.eq_or_lt with rfl | hd
  · refine transfer_theorem_overlap (e := 4) (by omega) (by omega) (by omega) rfl hv le_rfl ?_
    change (t - 1) * (p + t * k) + growthFrom 4 7 (2 * t) < t * p + k
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← hG]
    have h1 : k ≤ (s + 1) * (s + 1) * k := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : s * (p + (s + 1) * k) + G + ((s + 1) * k + p) =
      (s + 1) * p + (s + 1) * (s + 1) * k + G := by ring
    have h3 : k ≤ (s + 1) * k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · exact transfer_theorem (e := 4) (by omega) (by omega) (by omega) (by omega) rfl hv le_rfl

end ZanelloGorensteinInterval
