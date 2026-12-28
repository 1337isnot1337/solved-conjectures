import Conjectures.RamaniPortCost.Basic

/-!
# The one-variable integer minima in the cost formula

`sideCeil N = ⌈√N⌉`, `roundGain N` is the indicator of `N ≤ t (t - 1)` for `t = ⌈√N⌉`, and
`starMin N A B` is the minimum of `A k + B ⌈N / k⌉` over `1 ≤ k ≤ N`.
-/

namespace RamaniPortCost

open Finset

/-- `t = ⌈√N⌉`. -/
noncomputable def sideCeil (N : ℕ) : ℕ := ⌈√(N : ℝ)⌉₊

/-- `ε_N`, which is one when `N ≤ t (t - 1)` and zero otherwise. -/
noncomputable def roundGain (N : ℕ) : ℕ := if N ≤ sideCeil N * (sideCeil N - 1) then 1 else 0

/-- `⌈N / k⌉` as a natural number. -/
def cdiv (N k : ℕ) : ℕ := N ⌈/⌉ k

/-- `f_N(A, B) = min_{1 ≤ k ≤ N} (A k + B ⌈N / k⌉)`. -/
noncomputable def starMin (N : ℕ) (A B : ℝ) : ℝ :=
  sInf ((fun k : ℕ => A * k + B * ((cdiv N k : ℕ) : ℝ)) '' Set.Icc 1 N)

theorem le_sideCeil_sq (N : ℕ) : N ≤ sideCeil N * sideCeil N := by
  have h : √(N : ℝ) ≤ sideCeil N := Nat.le_ceil _
  have h2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have : (N : ℝ) ≤ (sideCeil N : ℝ) * sideCeil N := by
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  exact_mod_cast this

theorem lt_of_lt_sideCeil {N m : ℕ} (h : m < sideCeil N) : m * m < N := by
  have h1 : (m : ℝ) < √(N : ℝ) := Nat.lt_ceil.1 h
  have h2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have : (m : ℝ) * m < N := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact_mod_cast this

theorem sideCeil_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ sideCeil N :=
  Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 (by exact_mod_cast hN))

theorem mul_sub_roundGain {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ sideCeil N - roundGain N ∧ N ≤ (sideCeil N - roundGain N) * sideCeil N := by
  have h1 := sideCeil_pos hN
  have h2 := le_sideCeil_sq N
  unfold roundGain
  split_ifs with h
  · refine ⟨?_, by rwa [mul_comm]⟩
    by_contra h3
    have : sideCeil N - 1 = 0 := by omega
    rw [this] at h; omega
  · exact ⟨h1, h2⟩

theorem roundGain_le_one (N : ℕ) : roundGain N ≤ 1 := by unfold roundGain; split_ifs <;> simp

/-- Two labels whose product is at least `N` have sum at least `2 t - ε_N`. -/
theorem two_mul_sideCeil_le {N a b : ℕ} (h : N ≤ a * b) :
    2 * sideCeil N ≤ a + b + roundGain N := by
  by_contra hlt
  have ht := lt_of_lt_sideCeil (N := N) (m := sideCeil N - 1)
  unfold roundGain at hlt
  set t := sideCeil N
  split_ifs at hlt with he
  · have := ht (by omega)
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    simp only [hs, Nat.add_sub_cancel] at this hlt
    have h1 : a + b ≤ 2 * s := by omega
    zify at *
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  · apply he
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    simp only [hs, Nat.add_sub_cancel]
    have h1 : a + b ≤ 2 * s + 1 := by omega
    refine h.trans ?_
    rcases le_total a s with h2 | h2
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
      nlinarith
    · rcases Nat.eq_or_lt_of_le h2 with h2 | h2
      · subst h2; nlinarith
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h2
        nlinarith

theorem ceilDiv_le {N k m : ℕ} (hk : 1 ≤ k) : cdiv N k ≤ m ↔ N ≤ k * m :=
  ceilDiv_le_iff_le_mul hk

theorem le_mul_ceilDiv {N k : ℕ} (hk : 1 ≤ k) : N ≤ k * (cdiv N k) := (ceilDiv_le hk).1 le_rfl

/-- `k` is the least minimizer in the definition of `starMin N A B`. -/
structure IsLeastMinimizer (N : ℕ) (A B : ℝ) (k : ℕ) : Prop where
  one_le : 1 ≤ k
  le : k ≤ N
  min : ∀ m, 1 ≤ m → A * k + B * ((cdiv N k : ℕ) : ℝ) ≤ A * m + B * ((cdiv N m : ℕ) : ℝ)
  least : ∀ m, 1 ≤ m → A * m + B * ((cdiv N m : ℕ) : ℝ) ≤ A * k + B * ((cdiv N k : ℕ) : ℝ) → k ≤ m

theorem starMin_isLeast {N : ℕ} (hN : 1 ≤ N) (A B : ℝ) :
    IsLeast ((fun k : ℕ => A * k + B * ((cdiv N k : ℕ) : ℝ)) '' Set.Icc 1 N) (starMin N A B) := by
  obtain ⟨k, hk, hmin⟩ := Set.exists_min_image (Set.Icc 1 N)
    (fun k : ℕ => A * k + B * ((cdiv N k : ℕ) : ℝ)) (Set.finite_Icc 1 N) ⟨1, le_refl 1, hN⟩
  have : IsLeast ((fun k : ℕ => A * k + B * ((cdiv N k : ℕ) : ℝ)) '' Set.Icc 1 N)
      (A * k + B * ((cdiv N k : ℕ) : ℝ)) := by
    refine ⟨⟨k, hk, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hmin b hb
  rw [starMin, this.csInf_eq]
  exact this

/-- Any admissible pair of labels bounds `starMin` from above. -/
theorem starMin_le {N : ℕ} (hN : 1 ≤ N) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {k m : ℕ}
    (hk : 1 ≤ k) (h : N ≤ k * m) : starMin N A B ≤ A * k + B * m := by
  by_cases hkN : k ≤ N
  · refine ((starMin_isLeast hN A B).2 ⟨k, ⟨hk, hkN⟩, rfl⟩).trans ?_
    have : ((cdiv N k : ℕ) : ℝ) ≤ m := by exact_mod_cast (ceilDiv_le hk).2 h
    simp only
    gcongr
  · refine ((starMin_isLeast hN A B).2 ⟨N, ⟨hN, le_rfl⟩, rfl⟩).trans ?_
    have h1 : cdiv N N ≤ m := (ceilDiv_le hN).2 (by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · omega
      · exact Nat.le_mul_of_pos_right _ hm)
    have h1' : ((cdiv N N : ℕ) : ℝ) ≤ m := by exact_mod_cast h1
    have h2 : (N : ℝ) ≤ k := by exact_mod_cast (not_le.1 hkN).le
    simp only
    gcongr

theorem exists_isLeastMinimizer {N : ℕ} (hN : 1 ≤ N) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ k, IsLeastMinimizer N A B k ∧ A * k + B * ((cdiv N k : ℕ) : ℝ) = starMin N A B := by
  classical
  have hex : ∃ k : ℕ, k ∈ Set.Icc 1 N ∧ A * k + B * ((cdiv N k : ℕ) : ℝ) = starMin N A B :=
    (starMin_isLeast hN A B).1
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, ⟨hs.1.1, hs.1.2, fun m hm => ?_, fun m hm h => ?_⟩, hs.2⟩
  · rw [hs.2]
    exact starMin_le hN hA hB hm (le_mul_ceilDiv hm)
  · by_cases hmN : m ≤ N
    · refine Nat.find_min' hex ⟨⟨hm, hmN⟩, le_antisymm (h.trans hs.2.le) ?_⟩
      exact starMin_le hN hA hB hm (le_mul_ceilDiv hm)
    · exact hs.1.2.trans (not_le.1 hmN).le

namespace IsLeastMinimizer

variable {N k : ℕ} {A B : ℝ}

theorem le_ceilDiv (h : IsLeastMinimizer N A B k) (hN : 1 ≤ N) (hB : 0 ≤ B) (hAB : B < A) :
    k ≤ cdiv N k := by
  have h1 := le_mul_ceilDiv (N := N) h.one_le
  have hl : 1 ≤ cdiv N k := by
    rcases Nat.eq_zero_or_pos (cdiv N k) with h0 | h0
    · rw [h0] at h1; omega
    · exact h0
  have h2 : cdiv N (cdiv N k) ≤ k := (ceilDiv_le hl).2 (by rwa [mul_comm])
  have h3 := h.min _ hl
  have h2' : ((cdiv N (cdiv N k) : ℕ) : ℝ) ≤ k := by exact_mod_cast h2
  by_contra hlt
  have h4 : ((cdiv N k : ℕ) : ℝ) < k := by exact_mod_cast not_le.1 hlt
  nlinarith [mul_le_mul_of_nonneg_left h2' hB]

theorem le_sideCeil_sub (h : IsLeastMinimizer N A B k) (hN : 1 ≤ N) (hB : 0 ≤ B) (hAB : B < A) :
    k ≤ sideCeil N - roundGain N := by
  have h1 := h.le_ceilDiv hN hB hAB
  have ht := le_sideCeil_sq N
  have hk := h.one_le
  by_contra hlt
  unfold roundGain at hlt
  split_ifs at hlt with he
  · have h2 : cdiv N k ≤ sideCeil N - 1 := (ceilDiv_le hk).2
      (he.trans (Nat.mul_le_mul_right _ (by omega)))
    have := sideCeil_pos hN
    omega
  · have h2 : cdiv N k ≤ sideCeil N := (ceilDiv_le hk).2
      (ht.trans (Nat.mul_le_mul_right _ (by omega)))
    omega

theorem sideCeil_le (h : IsLeastMinimizer N A B k) (hN : 1 ≤ N) (hB : 0 ≤ B) (hAB : B < A) :
    sideCeil N ≤ cdiv N k := by
  have h1 := h.le_ceilDiv hN hB hAB
  by_contra hlt
  have h2 := lt_of_lt_sideCeil (not_le.1 hlt)
  have h3 := le_mul_ceilDiv (N := N) h.one_le
  have := Nat.mul_le_mul_right (cdiv N k) h1
  omega

/-- The least minimizer grows when the ratio `A / B` falls. -/
theorem mono (h : IsLeastMinimizer N A B k) {A' B' : ℝ} {k' : ℕ}
    (h' : IsLeastMinimizer N A' B' k') (hB : 0 < B) (hB' : 0 < B')
    (hr : A' * B ≤ A * B') : k ≤ k' := by
  have h1 := h.min k' h'.one_le
  have h2 := h'.min k h.one_le
  rcases hr.eq_or_lt with hr | hr
  · refine h.least k' h'.one_le ?_
    have : B' * (A * k' + B * ((cdiv N k' : ℕ) : ℝ)) ≤ B' * (A * k + B * ((cdiv N k : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h2 hB.le
      linear_combination this + (k - k' : ℝ) * hr
    exact le_of_mul_le_mul_left this hB'
  · by_contra hlt
    have h3 : (k' : ℝ) < k := by exact_mod_cast not_le.1 hlt
    have h4 := mul_le_mul_of_nonneg_left h2 hB.le
    have h5 := mul_le_mul_of_nonneg_left h1 hB'.le
    nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 h3)]

end IsLeastMinimizer

end RamaniPortCost
