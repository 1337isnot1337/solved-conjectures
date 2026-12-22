import Conjectures.Erdos187Cohen.Params

/-!
# Sizes of the word families at the chosen parameters

Words have length `2 ^ (40 * i)`; the level is `j ≤ i + 2`.
-/

namespace Erdos187Cohen

open Finset

theorem pe {a b : ℕ} (h : a = b) : 2 ^ a = 2 ^ b := by rw [h]

theorem lin_pow {i c : ℕ} : c * i ≤ c * 2 ^ i := by
  gcongr; have := lt_pow i; omega

theorem refined_cost {i j : ℕ} (hi : 1000 ≤ i) (hj : j ≤ i + 2) :
    2 ^ (4 * j) * (9 * (40 * i) + 3 * (521 * j + 2) + 15) ≤ 2 ^ (5 * i + 19) := by
  have h1 : 9 * (40 * i) + 3 * (521 * j + 2) + 15 ≤ 2 ^ 11 * 2 ^ i := by
    have := lin_pow (i := i) (c := 1927); norm_num; omega
  calc _ ≤ 2 ^ (4 * i + 8) * (2 ^ 11 * 2 ^ i) := by gcongr; omega
    _ = _ := by rw [← pow_add, ← pow_add]; exact pe (by omega)

/-- Relative labels of one level, given a return. -/
theorem rel_cost {i j : ℕ} (hi : 1000 ≤ i) (hj : 1000 ≤ j) (hji : j ≤ i + 2) :
    Bd {w : Fin (2 ^ (40 * i)) → Lab | ∃ (a d : ℤ) (t₀ g : ℕ), 0 < g ∧ t₀ + g < 2 ^ (40 * i) ∧
      (lv j).lab (a + ((t₀ + g : ℕ) : ℤ) * d) = (lv j).lab (a + (t₀ : ℤ) * d) ∧
      w = fun t : Fin (2 ^ (40 * i)) => (lv j).rel a (a + ((t : ℕ) : ℤ) * d)}
      (2 ^ (5 * i + 21)) := by
  refine (Lv.rel_bd (lv_ok hj) rfl (lv_pi hj) (lv_zeta hj)).mono (fun w hw => hw) ?_
  have h1 := refined_cost hi hji
  have h2 : 8 * (40 * i) + 9 ≤ 2 ^ 9 * 2 ^ i := by
    have := lin_pow (i := i) (c := 321); norm_num; omega
  have h3 : 2 ^ (4 * j) * (8 * (40 * i) + 9) ≤ 2 ^ (5 * i + 17) := by
    calc _ ≤ 2 ^ (4 * i + 8) * (2 ^ 9 * 2 ^ i) := by gcongr; omega
      _ = _ := by rw [← pow_add, ← pow_add]; exact pe (by omega)
  have h4 : 8 * (40 * i) + 9 ≤ 2 ^ (5 * i + 17) := by
    refine h2.trans ?_; rw [← pow_add]; exact pow_mono (by omega)
  change 2 ^ (4 * j) * _ + (_ + 2 ^ (4 * j) * _) ≤ _
  have e1 : 2 ^ (5 * i + 19) = 4 * 2 ^ (5 * i + 17) := by rw [pow_add _ _ 19, pow_add _ _ 17]; ring
  have e2 : 2 ^ (5 * i + 21) = 16 * 2 ^ (5 * i + 17) := by rw [pow_add _ _ 21, pow_add _ _ 17]; ring
  omega

theorem box_num {i j : ℕ} (hi : 1000 ≤ i) (hji : j ≤ i + 2) :
    2 ^ (4 * j) * ((2 * (40 * i) + (480 * j + 1) + 3) * 3) ≤ 2 ^ (5 * i + 19) := by
  have h2 : (2 * (40 * i) + (480 * j + 1) + 3) * 3 ≤ 2 ^ 11 * 2 ^ i := by
    have := lin_pow (i := i) (c := 1700); norm_num; omega
  calc _ ≤ 2 ^ (4 * i + 8) * (2 ^ 11 * 2 ^ i) := by gcongr; omega
    _ = _ := by rw [← pow_add, ← pow_add]; exact pe (by omega)

/-- Words of boxes of one level. -/
theorem box_cost {i j : ℕ} (hi : 1000 ≤ i) (hj : 1000 ≤ j) (hji : j ≤ i + 2) :
    Bd {w : ℕ → Fin (2 ^ (40 * i)) → ℤ | ∃ a d : ℤ,
      w = fun r (t : Fin (2 ^ (40 * i))) => (lv j).box (a + ((t : ℕ) : ℤ) * d) r}
      (2 ^ (5 * i + 19)) :=
  (Lv.box_words (lv_ok hj) rfl (two_H j).le).mono (fun _ hw => hw) (box_num hi hji)

/-- All labels of one level. -/
theorem lab_cost {i j : ℕ} (hi : 1000 ≤ i) (hj : 1000 ≤ j) (hji : j ≤ i + 2) :
    Bd {w : Fin (2 ^ (40 * i)) → Lab | ∃ a d : ℤ,
      w = fun t : Fin (2 ^ (40 * i)) => (lv j).lab (a + ((t : ℕ) : ℤ) * d)}
      (3 * 2 ^ (40 * j - 97) + 2 ^ (26 * i)) := by
  refine (Lv.lab_bd (lv_ok hj) rfl (lv_pi hj) (lv_zeta hj) (lv_M j) (lv_L hj)).mono
    (fun w hw => hw) ?_
  have h1 := refined_cost hi hji
  have h2 : (2 * (40 * i) + (480 * j + 1) + 3) * 3 ≤ 2 ^ 11 * 2 ^ i := by
    have := lin_pow (i := i) (c := 1700); norm_num; omega
  have h3 : 2 ^ (4 * j) * ((2 * (40 * i) + (20 * j * 2 ^ (20 * j) + 480 * j + 1) + 3) * 3) ≤
      2 ^ (25 * i + 60) := by
    have h4 : (2 * (40 * i) + (20 * j * 2 ^ (20 * j) + 480 * j + 1) + 3) * 3 ≤
        2 ^ 12 * 2 ^ i * 2 ^ (20 * i + 40) := by
      have a1 : 20 * j * 2 ^ (20 * j) * 3 ≤ 2 ^ 11 * 2 ^ i * 2 ^ (20 * i + 40) := by
        have : 20 * j * 3 ≤ 2 ^ 11 * 2 ^ i := by
          have := lin_pow (i := i) (c := 61); norm_num; omega
        calc _ = (20 * j * 3) * 2 ^ (20 * j) := by ring
          _ ≤ _ := by gcongr; omega
      have a2 : 2 ^ 11 * 2 ^ i ≤ 2 ^ 11 * 2 ^ i * 2 ^ (20 * i + 40) :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      calc _ = (2 * (40 * i) + (480 * j + 1) + 3) * 3 + 20 * j * 2 ^ (20 * j) * 3 := by ring
        _ ≤ 2 ^ 11 * 2 ^ i * 2 ^ (20 * i + 40) + 2 ^ 11 * 2 ^ i * 2 ^ (20 * i + 40) :=
            Nat.add_le_add (h2.trans a2) a1
        _ = _ := by
            generalize 2 ^ (20 * i + 40) = x
            generalize 2 ^ i = y
            ring
    calc _ ≤ 2 ^ (4 * i + 8) * (2 ^ 12 * 2 ^ i * 2 ^ (20 * i + 40)) := by gcongr; omega
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]; exact pe (by omega)
  have h5 : (2 * (40 * i) + (2 ^ (40 * j - 97) + 480 * j + 1) + 3) * 3 =
      3 * 2 ^ (40 * j - 97) + (2 * (40 * i) + (480 * j + 1) + 3) * 3 := by ring
  change 2 ^ (4 * j) * _ + (_ + 2 ^ (4 * j) * _) ≤ _
  rw [h5]
  have h6 : 2 ^ 11 * 2 ^ i ≤ 2 ^ (25 * i + 60) := by
    rw [← pow_add]; exact pow_mono (by omega)
  have h7 : 2 ^ (5 * i + 19) ≤ 2 ^ (25 * i + 60) := pow_mono (by omega)
  have h8 : 4 * 2 ^ (25 * i + 60) ≤ 2 ^ (26 * i) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; exact pow_mono (by omega)
  omega

/-- Words of keys of one level on a slow progression. -/
theorem key_cost {i j : ℕ} (hi : 1000 ≤ i) (hj : 1000 ≤ j) (hji : j ≤ i + 2) :
    Bd {w : Fin (2 ^ (40 * i)) → (ℕ → ℤ) × ℤ | ∃ a d : ℤ,
      (4 * i < 5 * j → (lv j).Short a d (2 ^ (40 * i))) ∧ w = (lv j).kw a d (2 ^ (40 * i))}
      (2 ^ (37 * i - 79)) := by
  have hok := lv_ok hj
  by_cases hc : 4 * i < 5 * j
  · have hq : 4 ≤ (lv j).q := by
      have : 2 ≤ be j := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (35 * j) := pow_mono (by omega)
          _ ≤ _ := be_ge hj
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ be j := pow_mono this
    have hkH : 8 * 2 ^ (40 * i) ≤ (lv j).H := by
      change 2 ^ 3 * 2 ^ (40 * i) ≤ 2 ^ (480 * j)
      rw [← pow_add]; exact pow_mono (by omega)
    refine (Lv.short_keys (δ := 4 * j) (β := be j) hok rfl hkH (two_H j).le le_rfl le_rfl hq).mono
      (fun w hw => ?_) ?_
    · obtain ⟨a, d, h1, h2⟩ := hw
      exact ⟨a, d, h1 hc, h2⟩
    · have h1 := box_num hi hji
      have h2 : (2 * (40 * i) + 4) * 3 ≤ 2 ^ 8 * 2 ^ i := by
        have := lin_pow (i := i) (c := 241); norm_num; omega
      have h3 : 2 ^ (4 * j) * ((2 * (40 * i) + 4) * 3) ≤ 2 ^ (5 * i + 16) := by
        calc _ ≤ 2 ^ (4 * i + 8) * (2 ^ 8 * 2 ^ i) := by gcongr; omega
          _ = _ := by rw [← pow_add, ← pow_add]; exact pe (by omega)
      have h4 : 2 ^ (4 * j) ≤ 2 ^ (5 * i + 16) := pow_mono (by omega)
      have h5 : be j ≤ 2 ^ (37 * i - 84) :=
        (be_le hj).trans (pow_mono (by omega))
      have h6 : (2 * (40 * i) + 3) * 3 + (40 * i + 4 * j + 3) * 7 ≤ 2 ^ (5 * i + 16) := by
        have a1 := lin_pow (i := i) (c := 1000)
        calc _ ≤ 2 ^ 10 * 2 ^ i := by norm_num; omega
          _ = 2 ^ (10 + i) := by rw [← pow_add]
          _ ≤ _ := pow_mono (by omega)
      have e1 : 2 ^ (5 * i + 19) = 8 * 2 ^ (5 * i + 16) := by
        rw [pow_add _ _ 19, pow_add _ _ 16]; ring
      have e2 : 11 * 2 ^ (5 * i + 16) ≤ 2 ^ (37 * i - 84) := by
        calc _ ≤ 2 ^ 4 * 2 ^ (5 * i + 16) := by gcongr; norm_num
          _ = 2 ^ (4 + (5 * i + 16)) := by rw [← pow_add]
          _ ≤ _ := pow_mono (by omega)
      have e3 : 2 ^ (37 * i - 79) = 32 * 2 ^ (37 * i - 84) := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; exact pe (by omega)
      change (((2 * (40 * i) + 3) * 3 + 2 ^ (4 * j)) + (2 ^ (4 * j) * _ + 2 ^ (4 * j) * _)) + _ ≤ _
      generalize 2 ^ (37 * i - 79) = x1 at *
      generalize 2 ^ (37 * i - 84) = x2 at *
      generalize 2 ^ (5 * i + 19) = x3 at *
      generalize 2 ^ (5 * i + 16) = x4 at *
      generalize 2 ^ (4 * j) * ((2 * (40 * i) + 4) * 3) = x5 at *
      generalize 2 ^ (4 * j) * ((2 * (40 * i) + (480 * j + 1) + 3) * 3) = x6 at *
      generalize 2 ^ (4 * j) = x7 at *
      clear h2 hkH
      omega
  · refine (Lv.period_keys hok (lv_P hj).le).mono (fun w hw => ?_) ?_
    · obtain ⟨a, d, -, h2⟩ := hw
      exact ⟨a, d, h2⟩
    · have h1 := al_five j
      rcases al_le j with h2 | h2
      · calc _ ≤ 2 ^ 4 * 2 ^ (41 * j - 160) := by norm_num; omega
          _ = 2 ^ (4 + (41 * j - 160)) := by rw [← pow_add]
          _ ≤ _ := pow_mono (by omega)
      · omega

/-- Sum of a constant over the active levels. -/
theorem sum_levels {i a : ℕ} (I : Finset ℕ) (hI : ∀ j ∈ I, j ≤ i + 2) (f : ℕ → ℕ)
    (hf : ∀ j ∈ I, f j ≤ 2 ^ a) : ∑ j ∈ I, f j ≤ 2 ^ (a + i + 2) := by
  have h1 : I.card ≤ i + 3 := by
    have : I ⊆ range (i + 3) := fun j hj => mem_range.2 (by have := hI j hj; omega)
    simpa using card_le_card this
  calc _ ≤ ∑ j ∈ I, 2 ^ a := sum_le_sum hf
    _ = I.card * 2 ^ a := by simp
    _ ≤ (i + 3) * 2 ^ a := by gcongr
    _ ≤ 2 ^ (i + 2) * 2 ^ a := by gcongr; exact lt_pow (i + 2)
    _ = _ := by rw [← pow_add]; exact pe (by omega)

theorem geom_levels {i e : ℕ} (he : e ≤ 40 * 1000) (I : Finset ℕ)
    (hI : ∀ j ∈ I, 1000 ≤ j ∧ j ≤ i) : ∑ j ∈ I, 2 ^ (40 * j - e) ≤ 2 ^ (40 * i - e + 1) := by
  have key : ∀ n, ∑ j ∈ Ico 1000 n, 2 ^ (40 * j - e) ≤ 2 ^ (40 * n - 40 - e + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : 1000 ≤ n
      · rw [sum_Ico_succ_top hn]
        rcases Nat.eq_or_lt_of_le hn with h0 | h0
        · rw [← h0]
          simp only [Ico_self, sum_empty, zero_add]
          exact pow_mono (by omega)
        calc _ ≤ 2 ^ (40 * n - 40 - e + 1) + 2 ^ (40 * n - e) := by gcongr
          _ ≤ 2 ^ (40 * n - e) + 2 ^ (40 * n - e) := by gcongr; omega
          _ = 2 ^ (40 * n - e + 1) := by rw [pow_succ]; ring
          _ ≤ _ := pow_mono (by omega)
      · rw [Ico_eq_empty (by omega)]; simp
  calc _ ≤ ∑ j ∈ Ico 1000 (i + 1), 2 ^ (40 * j - e) := by
        apply sum_le_sum_of_subset
        intro j hj
        have := hI j hj
        exact mem_Ico.2 ⟨this.1, by omega⟩
    _ ≤ _ := key (i + 1)
    _ ≤ _ := pow_mono (by omega)

end Erdos187Cohen
