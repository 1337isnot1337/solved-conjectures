import Conjectures.PythagoreanAverages.Averages

/-!
# Pythagorean averages: additive functions along an arithmetic progression

A Turán–Kubilius estimate for additive functions at the integers `Q n + 1` with `n` in a window
`(k j, k j + j]`, and the resulting behavior of pretentious phases there.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology
open scoped ComplexConjugate

/-- The window `(k j, k j + j]`. -/
def window (k j : ℕ) : Finset ℕ := Ioc (k * j) (k * j + j)

theorem card_window (k j : ℕ) : (window k j).card = j := by simp [window]

/-- The number of `n` in the window with `d ∣ Q n + 1`. -/
def hits (Q k j d : ℕ) : ℝ := (((window k j).filter fun n => d ∣ Q * n + 1).card : ℝ)

theorem abs_hits_sub_le {Q d : ℕ} (k j : ℕ) (hd : 0 < d) (hQ : Q.Coprime d) :
    |hits Q k j d - j / d| ≤ 1 := by
  obtain ⟨v, hv⟩ : ∃ v : ℕ, d ∣ Q * v + 1 := by
    have : NeZero d := ⟨hd.ne'⟩
    refine ⟨(-(ZMod.unitOfCoprime Q hQ)⁻¹ : (ZMod d)ˣ).val.val, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id, mul_neg]
    nth_rw 1 [← ZMod.coe_unitOfCoprime Q hQ]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, neg_add_cancel]
  have h1 : ∀ n, d ∣ Q * n + 1 ↔ n ≡ v [MOD d] := by
    intro n
    rw [← Nat.modEq_zero_iff_dvd] at *
    constructor
    · intro h
      have h2 : Q * n + 1 ≡ Q * v + 1 [MOD d] := h.trans hv.symm
      exact Nat.ModEq.cancel_left_of_coprime hQ.symm (Nat.ModEq.add_right_cancel' 1 h2)
    · intro h
      exact ((h.mul_left Q).add_right 1).trans hv
  have h2 := Nat.Ioc_filter_modEq_card (k * j) (k * j + j) hd v
  have h3 : hits Q k j d = ((max (⌊(((k * j + j : ℕ) : ℚ) - v) / d⌋ -
      ⌊(((k * j : ℕ) : ℚ) - v) / d⌋) 0 : ℤ) : ℝ) := by
    rw [hits, window, filter_congr fun n _ => h1 n, ← h2]; push_cast; rfl
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  set a : ℚ := (((k * j : ℕ) : ℚ) - v) / d
  have h4 : (((k * j + j : ℕ) : ℚ) - v) / d = a + j / d := by
    simp only [a]; push_cast; ring
  rw [h4] at h3
  have hj : (0 : ℚ) ≤ j / d := by positivity
  have h5 : ⌊a⌋ ≤ ⌊a + j / d⌋ := Int.floor_mono (by linarith)
  rw [max_eq_left (by omega)] at h3
  rw [h3]
  have h6 := Int.floor_le a
  have h7 := Int.lt_floor_add_one a
  have h8 := Int.floor_le (a + j / d)
  have h9 := Int.lt_floor_add_one (a + j / d)
  have h10 : |(((⌊a + j / d⌋ - ⌊a⌋ : ℤ) : ℚ) - j / d)| ≤ 1 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  have h11 : ((|(((⌊a + j / d⌋ - ⌊a⌋ : ℤ) : ℚ) - j / d)| : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) :=
    Rat.cast_le.mpr h10
  push_cast at h11 ⊢
  exact h11

theorem hits_le {Q d : ℕ} (k j : ℕ) (hd : d.Prime) : hits Q k j d ≤ j / d + 1 := by
  by_cases h : Q.Coprime d
  · linarith [(abs_le.mp (abs_hits_sub_le k j hd.pos h)).2]
  · have h1 : d ∣ Q := by
      rcases (Nat.coprime_or_dvd_of_prime hd Q) with h2 | h2
      · exact absurd h2.symm h
      · exact h2
    have h2 : (window k j).filter (fun n => d ∣ Q * n + 1) = ∅ := by
      refine filter_eq_empty_iff.mpr fun n _ h3 => hd.one_lt.ne' ?_
      exact Nat.dvd_one.mp ((Nat.dvd_add_right (h1.mul_right n)).mp h3)
    rw [hits, h2, card_empty, Nat.cast_zero]; positivity

/-- The indicator of divisibility. -/
def ind (Q d n : ℕ) : ℝ := if d ∣ Q * n + 1 then 1 else 0

theorem sum_ind (Q k j d : ℕ) : ∑ n ∈ window k j, ind Q d n = hits Q k j d := by
  simp [ind, hits, sum_boole]

theorem pair_sum_le {Q p p' : ℕ} (k j : ℕ) (hp : p.Prime) (hp' : p'.Prime) (h : Q.Coprime p)
    (h' : Q.Coprime p') (hne : p ≠ p') :
    |∑ n ∈ window k j, (ind Q p n - 1 / p) * (ind Q p' n - 1 / p')| ≤ 3 := by
  have hcop := (Nat.coprime_primes hp hp').mpr hne
  have h1 : ∀ n, ind Q p n * ind Q p' n = ind Q (p * p') n := fun n => by
    unfold ind
    by_cases h1 : p ∣ Q * n + 1 <;> by_cases h2 : p' ∣ Q * n + 1
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hcop.mul_dvd_of_dvd_of_dvd h1 h2), mul_one]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 ((Nat.dvd_mul_left _ _).trans h3), mul_zero]
    · rw [ite_eq_right h1, ite_eq_right fun h3 => h1 ((Nat.dvd_mul_right _ _).trans h3), zero_mul]
    · rw [ite_eq_right h1, ite_eq_right fun h3 => h1 ((Nat.dvd_mul_right _ _).trans h3), zero_mul]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp0' : (0 : ℝ) < p' := by exact_mod_cast hp'.pos
  have h2 : ∑ n ∈ window k j, (ind Q p n - 1 / p) * (ind Q p' n - 1 / p') =
      (hits Q k j (p * p') - j / (p * p' : ℕ)) - 1 / p' * (hits Q k j p - j / p) -
        1 / p * (hits Q k j p' - j / p') := by
    have h3 : ∀ n, (ind Q p n - 1 / p) * (ind Q p' n - 1 / p') = ind Q (p * p') n -
        1 / p' * ind Q p n - 1 / p * ind Q p' n + 1 / p * (1 / p') := fun n => by
      rw [← h1]; ring
    simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ind, sum_const, card_window,
      nsmul_eq_mul]
    push_cast; field_simp; ring
  have h3 := abs_hits_sub_le k j (Nat.mul_pos hp.pos hp'.pos) (h.mul_right h')
  have h4 := abs_hits_sub_le k j hp.pos h
  have h5 := abs_hits_sub_le k j hp'.pos h'
  have h6 : |1 / (p' : ℝ) * (hits Q k j p - j / p)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul ((div_le_one hp0').mpr (by exact_mod_cast hp'.one_lt.le)) h4 (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have h7 : |1 / (p : ℝ) * (hits Q k j p' - j / p')| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul ((div_le_one hp0).mpr (by exact_mod_cast hp.one_lt.le)) h5 (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  rw [h2]
  rw [abs_le] at *
  constructor <;> linarith [h3.1, h3.2, h6.1, h6.2, h7.1, h7.2]

theorem diag_sum_le {Q p : ℕ} (k j : ℕ) (hp : p.Prime) (h : Q.Coprime p) :
    ∑ n ∈ window k j, (ind Q p n - 1 / p) * (ind Q p n - 1 / p) ≤ 2 * (j / p) + 3 := by
  have hp0 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1 : ∀ n, (ind Q p n - 1 / p) * (ind Q p n - 1 / p) ≤ ind Q p n + 1 / p := fun n => by
    have h2 : 0 ≤ 1 / (p : ℝ) := by positivity
    have h3 : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp0
    unfold ind; split_ifs <;> nlinarith
  refine (sum_le_sum fun n _ => h1 n).trans ?_
  rw [sum_add_distrib, sum_ind, sum_const, card_window, nsmul_eq_mul]
  have := (abs_le.mp (abs_hits_sub_le k j hp.pos h)).2
  have h4 : (j : ℝ) * (1 / p) = j / p := by ring
  linarith

/-- The Turán–Kubilius estimate in a window of an arithmetic progression. -/
theorem window_variance_le {u : ℕ → ℝ} (hu : ∀ p, |u p| ≤ 4) {S : Finset ℕ} {Q Y : ℕ} (k j : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Q.Coprime p ∧ p ≤ Y) :
    ∑ n ∈ window k j, (∑ p ∈ S, u p * (ind Q p n - 1 / p)) ^ 2 ≤
      2 * j * ∑ p ∈ S, u p ^ 2 / p + 48 * (Y : ℝ) ^ 2 := by
  have hpair : ∀ p ∈ S, ∀ p' ∈ S,
      ∑ n ∈ window k j, (u p * (ind Q p n - 1 / p)) * (u p' * (ind Q p' n - 1 / p')) ≤
        (if p = p' then 2 * j * (u p ^ 2 / p) else 0) + 48 := by
    intro p hp p' hp'
    have hu2 : ∀ p p', |u p * u p'| ≤ 16 := fun p p' => by
      rw [abs_mul]
      calc _ ≤ (4 : ℝ) * 4 := mul_le_mul (hu p) (hu p') (abs_nonneg _) (by norm_num)
        _ = 16 := by norm_num
    have h1 : ∑ n ∈ window k j, (u p * (ind Q p n - 1 / p)) * (u p' * (ind Q p' n - 1 / p')) =
        u p * u p' * ∑ n ∈ window k j, (ind Q p n - 1 / p) * (ind Q p' n - 1 / p') := by
      rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
    rw [h1]
    split_ifs with h
    · subst h
      have h2 := diag_sum_le k j (hS p hp).1 (hS p hp).2.1
      have h3 := (abs_le.mp (hu2 p p)).2
      have h4 : 0 ≤ u p * u p := mul_self_nonneg _
      calc _ ≤ u p * u p * (2 * (j / p) + 3) := mul_le_mul_of_nonneg_left h2 h4
        _ = 2 * j * (u p ^ 2 / p) + 3 * (u p * u p) := by ring
        _ ≤ _ := by linarith
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, zero_add]
      calc _ ≤ (16 : ℝ) * 3 := mul_le_mul (hu2 p p') (pair_sum_le k j (hS p hp).1 (hS p' hp').1
            (hS p hp).2.1 (hS p' hp').2.1 h) (abs_nonneg _) (by norm_num)
        _ = 48 := by norm_num
  have hcard : (S.card : ℝ) ≤ Y := by
    have h1 : S ⊆ Icc 1 Y := fun p hp => mem_Icc.mpr ⟨(hS p hp).1.pos, (hS p hp).2.2⟩
    have := card_le_card h1
    rw [Nat.card_Icc] at this
    exact_mod_cast this
  calc _ = ∑ p ∈ S, ∑ p' ∈ S, ∑ n ∈ window k j,
        (u p * (ind Q p n - 1 / p)) * (u p' * (ind Q p' n - 1 / p')) := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ p ∈ S, ∑ p' ∈ S, ((if p = p' then 2 * j * (u p ^ 2 / p) else 0) + 48) :=
        sum_le_sum fun p hp => sum_le_sum fun p' hp' => hpair p hp p' hp'
    _ = 2 * j * ∑ p ∈ S, u p ^ 2 / p + 48 * (S.card : ℝ) ^ 2 := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
        rw [mul_sum]
        congr 1
        · refine sum_congr rfl fun p hp => ?_
          rw [sum_ite_eq, ite_eq_left hp]
        · ring
    _ ≤ _ := by gcongr

/-- The exponent of a prime in `Q n + 1`. -/
def expo (Q p n : ℕ) : ℝ := ((Q * n + 1).factorization p : ℝ)

theorem expo_nonneg (Q p n : ℕ) : 0 ≤ expo Q p n := Nat.cast_nonneg _

theorem expo_eq_zero {Q p : ℕ} (hp : p.Prime) (h : ¬ Q.Coprime p) (n : ℕ) : expo Q p n = 0 := by
  have h1 : p ∣ Q := by
    rcases (Nat.coprime_or_dvd_of_prime hp Q) with h2 | h2
    · exact absurd h2.symm h
    · exact h2
  rw [expo, Nat.factorization_eq_zero_of_not_dvd, Nat.cast_zero]
  exact fun h3 => hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (h1.mul_right n)).mp h3))

theorem expo_eq_ind {Q p n : ℕ} (hp : p.Prime) (h : ¬ p ^ 2 ∣ Q * n + 1) :
    expo Q p n = ind Q p n := by
  unfold expo ind
  split_ifs with h1
  · have h0 : Q * n + 1 ≠ 0 := by omega
    have h2 : (Q * n + 1).factorization p = 1 := by
      refine le_antisymm ?_ ((hp.dvd_iff_one_le_factorization h0).mp h1)
      by_contra h3
      exact h ((hp.pow_dvd_iff_le_factorization h0).mpr (by omega))
    rw [h2, Nat.cast_one]
  · rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.cast_zero]

open scoped Classical in
/-- The points of the window where a sieved prime divides twice. -/
def squareful (M Y Q k j : ℕ) : Finset ℕ :=
  (window k j).filter fun n => ∃ p ∈ primesIn M Y, p ^ 2 ∣ Q * n + 1

theorem card_squareful_le {M Y : ℕ} (hM : 1 ≤ M) (Q k j : ℕ) :
    ((squareful M Y Q k j).card : ℝ) ≤ j / M + Y := by
  classical
  have h1 : squareful M Y Q k j ⊆ (primesIn M Y).biUnion fun p =>
      (window k j).filter fun n => p ^ 2 ∣ Q * n + 1 := by
    intro n hn
    obtain ⟨h1, p, hp, h2⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨h1, h2⟩⟩
  have h2 : ∀ p ∈ primesIn M Y, hits Q k j (p ^ 2) ≤ j * (1 / (p : ℝ) ^ 2) + 1 := by
    intro p hp
    have hp' := (mem_primesIn.mp hp).1
    by_cases h : Q.Coprime p
    · have := (abs_le.mp (abs_hits_sub_le k j (pow_pos hp'.pos 2) (h.pow_right 2))).2
      push_cast at this
      have h3 : (j : ℝ) * (1 / (p : ℝ) ^ 2) = j / (p : ℝ) ^ 2 := by ring
      linarith
    · have h3 : (window k j).filter (fun n => p ^ 2 ∣ Q * n + 1) = ∅ := by
        refine filter_eq_empty_iff.mpr fun n _ h3 => hp'.one_lt.ne' ?_
        have h1 : p ∣ Q := by
          rcases (Nat.coprime_or_dvd_of_prime hp' Q) with h2 | h2
          · exact absurd h2.symm h
          · exact h2
        exact Nat.dvd_one.mp ((Nat.dvd_add_right (h1.mul_right n)).mp
          ((Dvd.intro_left (p ^ 1) (by ring)).trans h3))
      rw [hits, h3, card_empty, Nat.cast_zero]; positivity
  have h3 : ((primesIn M Y).card : ℝ) ≤ Y := by
    have h1 : primesIn M Y ⊆ Icc 1 Y := fun p hp => mem_Icc.mpr
      ⟨(mem_primesIn.mp hp).1.pos, (mem_primesIn.mp hp).2.2⟩
    have := card_le_card h1
    rw [Nat.card_Icc] at this
    exact_mod_cast this
  calc _ ≤ ∑ p ∈ primesIn M Y, hits Q k j (p ^ 2) := by
        have h4 := (card_le_card h1).trans card_biUnion_le
        have h5 : ((squareful M Y Q k j).card : ℝ) ≤ _ := Nat.cast_le.mpr h4
        rw [Nat.cast_sum] at h5
        exact h5
    _ ≤ ∑ p ∈ primesIn M Y, (j * (1 / (p : ℝ) ^ 2) + 1) := sum_le_sum h2
    _ = j * ∑ p ∈ primesIn M Y, 1 / (p : ℝ) ^ 2 + (primesIn M Y).card := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ j * (1 / M) + Y := add_le_add
        (mul_le_mul_of_nonneg_left (sum_inv_sq_le hM Y) (Nat.cast_nonneg _)) h3
    _ = _ := by ring

theorem window_large_le {u : ℕ → ℝ} {T : Finset ℕ} {Q k j X : ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ≤ X) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∀ n ∈ window k j, ∑ p ∈ T, expo Q p n ≤ l) :
    ∑ n ∈ window k j, (∑ p ∈ T, u p * expo Q p n) ^ 2 ≤
      l ^ 2 * (j + X) * ∑ p ∈ T, u p ^ 2 / p := by
  have h4 : ∀ n ∈ window k j, (∑ p ∈ T, u p * expo Q p n) ^ 2 ≤
      l * ∑ p ∈ T, u p ^ 2 * expo Q p n := by
    intro n hn
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul T (f := fun p => expo Q p n)
      (g := fun p => u p ^ 2 * expo Q p n) (fun _ _ => expo_nonneg _ _ _)
      (fun _ _ => mul_nonneg (sq_nonneg _) (expo_nonneg _ _ _)) fun p _ => ?_).trans ?_
    · exact le_of_eq (by ring)
    · exact mul_le_mul_of_nonneg_right (hl n hn)
        (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (expo_nonneg _ _ _))
  have h5 : ∀ p ∈ T, ∑ n ∈ window k j, expo Q p n ≤ l * ((j + X) / p) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hT p hp).1.pos
    have h6 : ∀ n ∈ window k j, expo Q p n ≤ l * ind Q p n := by
      intro n hn
      unfold ind
      split_ifs with h
      · rw [mul_one]
        exact (single_le_sum (f := fun p => expo Q p n) (fun _ _ => expo_nonneg _ _ _)
          hp).trans (hl n hn)
      · rw [expo, Nat.factorization_eq_zero_of_not_dvd h]; simp
    refine (sum_le_sum h6).trans ?_
    rw [← mul_sum, sum_ind]
    refine mul_le_mul_of_nonneg_left ((hits_le k j (hT p hp).1).trans ?_) hl0
    rw [add_div]
    have : (1 : ℝ) ≤ X / p := (one_le_div hp0).mpr (by exact_mod_cast (hT p hp).2)
    linarith
  calc _ ≤ ∑ n ∈ window k j, l * ∑ p ∈ T, u p ^ 2 * expo Q p n := sum_le_sum h4
    _ = l * ∑ p ∈ T, u p ^ 2 * ∑ n ∈ window k j, expo Q p n := by
        rw [← mul_sum, sum_comm]
        congr 1; exact sum_congr rfl fun p _ => by rw [mul_sum]
    _ ≤ l * ∑ p ∈ T, u p ^ 2 * (l * ((j + X) / p)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (h5 p hp) (sq_nonneg _)) hl0
    _ = _ := by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun p _ => by ring

/-- **Concentration** of `exp (i ∑ u_p v_p)` on a window of the progression `Q n + 1`. -/
theorem window_concentration {u : ℕ → ℝ} (hu : ∀ p, |u p| ≤ 4) {M Q Y X k j : ℕ} (hM : 1 ≤ M)
    (hMY : M ≤ Y) (hYX : Y ≤ X) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∀ n ∈ window k j, ∑ p ∈ primesIn Y X, expo Q p n ≤ l) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∑ n ∈ window k j,
      ‖Complex.exp (((∑ p ∈ primesIn M X, u p * expo Q p n : ℝ) : ℂ) * Complex.I) - z‖ ^ 2 ≤
      4 * (j / M + Y) + 96 * (Y : ℝ) ^ 2 +
        4 * j * ∑ p ∈ primesIn M X, u p ^ 2 / p +
        2 * l ^ 2 * (j + X) * ∑ p ∈ primesIn Y X, u p ^ 2 / p := by
  classical
  set S := (primesIn M Y).filter fun p => Q.Coprime p
  set T := primesIn Y X
  set m : ℝ := ∑ p ∈ S, u p * (1 / p)
  refine ⟨Complex.exp (m * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  set a : ℕ → ℝ := fun n => ∑ p ∈ S, u p * (ind Q p n - 1 / p)
  set b : ℕ → ℝ := fun n => ∑ p ∈ T, u p * expo Q p n
  have hpt : ∀ n ∈ window k j,
      ‖Complex.exp (((∑ p ∈ primesIn M X, u p * expo Q p n : ℝ) : ℂ) * Complex.I) -
        Complex.exp (m * Complex.I)‖ ^ 2 ≤
      4 * (if ∃ p ∈ primesIn M Y, p ^ 2 ∣ Q * n + 1 then 1 else 0) +
        (2 * a n ^ 2 + 2 * b n ^ 2) := by
    intro n hn
    split_ifs with hbad
    · have h1 : ‖Complex.exp (((∑ p ∈ primesIn M X, u p * expo Q p n : ℝ) : ℂ) * Complex.I) -
          Complex.exp (m * Complex.I)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have : 0 ≤ 2 * a n ^ 2 + 2 * b n ^ 2 := by positivity
      linarith
    · rw [mul_zero, zero_add, primesIn_split hMY hYX, sum_union (primesIn_disjoint _ _ _)]
      have h1 : ∑ p ∈ primesIn M Y, u p * expo Q p n = a n + m := by
        rw [← sum_add_distrib, sum_filter]
        refine sum_congr rfl fun p hp => ?_
        have hp' := mem_primesIn.mp hp
        split_ifs with h2
        · rw [expo_eq_ind hp'.1 fun h => hbad ⟨p, hp, h⟩]; ring
        · rw [expo_eq_zero hp'.1 h2, mul_zero]
      rw [h1]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_exp_sub_exp_le _ _) 2).trans ?_
      rw [sq_abs]
      have : a n + m + b n - m = a n + b n := by ring
      change (a n + m + b n - m) ^ 2 ≤ _
      rw [this]
      nlinarith [sq_nonneg (a n - b n)]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_boole]
  have h1 := card_squareful_le (Y := Y) hM Q k j
  have h2 : ∑ n ∈ window k j, a n ^ 2 ≤ _ := window_variance_le (Y := Y) hu k j fun p hp => by
    have hp' := mem_filter.mp hp
    have hp'' := mem_primesIn.mp hp'.1
    exact ⟨hp''.1, hp'.2, hp''.2.2⟩
  have h3 : ∑ n ∈ window k j, b n ^ 2 ≤ _ := window_large_le (X := X)
    (fun p hp => ⟨(mem_primesIn.mp hp).1, (mem_primesIn.mp hp).2.2⟩) hl0 hl
  have h5 : ∑ p ∈ S, u p ^ 2 / p ≤ ∑ p ∈ primesIn M X, u p ^ 2 / p :=
    sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans
      (by rw [primesIn_split hMY hYX]; exact subset_union_left)) fun p _ _ => by positivity
  have h7 : 2 * (j : ℝ) * ∑ p ∈ S, u p ^ 2 / p ≤ 2 * j * ∑ p ∈ primesIn M X, u p ^ 2 / p := by
    gcongr
  change 4 * ((squareful M Y Q k j).card : ℝ) + _ ≤ _
  linarith

end PythagoreanAverages

end
