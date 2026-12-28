import Conjectures.ZanelloLevelInterval.Select
import Mathlib.Tactic.LinearCombination

/-!
# Connecting the intervals of types

If the interval of types given by numerical data does not reach the middle value `(a - 3) / 2`, then
there are numerical data with one more variable. Hence all types are connected through that value.
-/

namespace ZanelloLevelInterval

/-- The numerical inequality, for `k` variables, `p` quadrics, `P` additional cubics and `q` the
number of all quadrics in `k + 1` variables. -/
theorem room_of_short {k u m z C Δ a p P q : ℤ} (hp : 2 * p = k * (k - 1) + 2 * u)
    (hP : 6 * P = (k - 1) * k * (k + 1) + 3 * (u * (u + 1))) (hq : 2 * q = (k + 1) * (k + 2))
    (hu : 1 ≤ u) (huk : u ≤ k) (hk : 2 ≤ k) (hz : 0 ≤ z) (ha : p + k + C + z = a)
    (hC : C ≤ m * k) (hshort : 2 * P + 2 * m + 2 * z + 7 ≤ a)
    (hA : 2 * p ≤ k ^ 2 → 2 * Δ ≤ (k - 2) * C) (hB : k ^ 2 ≤ 2 * p → k * Δ ≤ (p - k) * C) :
    2 * Δ ≤ k * (a - q - 2 * k - 1) := by
  have hL : k * (2 * P + 7) - 2 * p - 2 * k ≤ (k - 2) * a := by
    have h1 := mul_le_mul_of_nonneg_left hshort (by omega : 0 ≤ k)
    have h2 : 0 ≤ (k - 1) * z := mul_nonneg (by omega) hz
    nlinarith
  have hk3 : 3 ≤ k := by
    by_contra h0
    obtain rfl : k = 2 := by omega
    have : u = 1 ∨ u = 2 := by omega
    rcases this with rfl | rfl <;> omega
  rcases le_total (2 * p) (k ^ 2) with h | h
  · have h1 := hA h
    have h2 : 0 ≤ 4 * k ^ 4 - 24 * k ^ 3 + 6 * k ^ 2 * u + 14 * k ^ 2 + 12 * k * u ^ 2 -
        12 * k * u + 108 * k := by
      have e : 4 * k ^ 4 - 24 * k ^ 3 + 6 * k ^ 2 * u + 14 * k ^ 2 + 12 * k * u ^ 2 -
          12 * k * u + 108 * k = k * (4 * ((k - 4) ^ 2 * (k + 2)) + 20 * (k - 1) +
            6 * (k * (u - 1)) + 12 * (u * (u - 1))) := by ring
      rw [e]
      have h3 : 0 ≤ (k - 4) ^ 2 * (k + 2) := mul_nonneg (sq_nonneg _) (by omega)
      have h4 : 0 ≤ k * (u - 1) := mul_nonneg (by omega) (by omega)
      have h5 : 0 ≤ u * (u - 1) := mul_nonneg (by omega) (by omega)
      exact mul_nonneg (by omega) (by linarith)
    have h3 : 0 ≤ (k - 2) * (2 * a + (k - 2) * (p + k) - k * (q + 2 * k + 1)) := by
      have e : 6 * (2 * (k * (2 * P + 7) - 2 * p - 2 * k) + (k - 2) ^ 2 * (p + k) -
          k * (k - 2) * (q + 2 * k + 1)) = 4 * k ^ 4 - 24 * k ^ 3 + 6 * k ^ 2 * u + 14 * k ^ 2 +
            12 * k * u ^ 2 - 12 * k * u + 108 * k := by
        linear_combination 4 * k * hP + (3 * (k - 2) ^ 2 - 12) * hp - 3 * k * (k - 2) * hq
      nlinarith
    have h4 := nonneg_of_mul_nonneg_right h3 (by omega : 0 < k - 2)
    have h5 : (k - 2) * C ≤ (k - 2) * (a - p - k) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  · have h1 := hB h
    obtain ⟨y, rfl⟩ : ∃ y, u = k - y := ⟨k - u, by ring⟩
    have hy : 0 ≤ y := by omega
    have hyk : 2 * y ≤ k := by nlinarith
    have h2 : 0 ≤ 2 * k ^ 5 + 4 * k ^ 4 * y - 9 * k ^ 4 - 12 * k ^ 3 * y + 7 * k ^ 3 -
        18 * k ^ 2 * y ^ 2 + 2 * k ^ 2 * y + 66 * k ^ 2 + 12 * k * y ^ 3 + 84 * k * y := by
      have e : 4 * (2 * k ^ 5 + 4 * k ^ 4 * y - 9 * k ^ 4 - 12 * k ^ 3 * y + 7 * k ^ 3 -
          18 * k ^ 2 * y ^ 2 + 2 * k ^ 2 * y + 66 * k ^ 2 + 12 * k * y ^ 3 + 84 * k * y) =
          k * (4 * (k * ((k - 3) ^ 2 * (2 * k + 3) + 7 * k + 39)) +
            y * ((2 * k - 7) ^ 2 * (4 * k + 7) + (8 * k - 7)) + 36 * (k * y * (k - 2 * y)) +
              48 * y ^ 3) := by ring
      have h3 : 0 ≤ (k - 3) ^ 2 * (2 * k + 3) := mul_nonneg (sq_nonneg _) (by omega)
      have h4 : 0 ≤ (2 * k - 7) ^ 2 * (4 * k + 7) := mul_nonneg (sq_nonneg _) (by omega)
      have h5 : 0 ≤ k * ((k - 3) ^ 2 * (2 * k + 3) + 7 * k + 39) :=
        mul_nonneg (by omega) (by linarith)
      have h6 : 0 ≤ y * ((2 * k - 7) ^ 2 * (4 * k + 7) + (8 * k - 7)) :=
        mul_nonneg hy (by linarith)
      have h7 : 0 ≤ k * y * (k - 2 * y) := mul_nonneg (mul_nonneg (by omega) hy) (by omega)
      have h8 : 0 ≤ y ^ 3 := pow_nonneg hy 3
      have h9 := mul_nonneg (by omega : 0 ≤ k) (by linarith :
        0 ≤ 4 * (k * ((k - 3) ^ 2 * (2 * k + 3) + 7 * k + 39)) +
            y * ((2 * k - 7) ^ 2 * (4 * k + 7) + (8 * k - 7)) + 36 * (k * y * (k - 2 * y)) +
              48 * y ^ 3)
      rw [← e] at h9
      linarith
    have h3 : 0 ≤ (k - 2) * ((k + 2 * y) * a - k ^ 2 * (q + 2 * k + 1) +
        2 * (p ^ 2 - k ^ 2)) := by
      have e : 6 * ((k + 2 * y) * (k * (2 * P + 7) - 2 * p - 2 * k) -
          (k - 2) * (k ^ 2 * (q + 2 * k + 1) - 2 * (p ^ 2 - k ^ 2))) =
            2 * k ^ 5 + 4 * k ^ 4 * y - 9 * k ^ 4 - 12 * k ^ 3 * y + 7 * k ^ 3 -
              18 * k ^ 2 * y ^ 2 + 2 * k ^ 2 * y + 66 * k ^ 2 + 12 * k * y ^ 3 + 84 * k * y := by
        linear_combination 2 * k * (k + 2 * y) * hP - 3 * (k - 2) * k ^ 2 * hq +
          (3 * (k - 2) * (2 * p + k * (k - 1) + 2 * (k - y)) - 6 * (k + 2 * y)) * hp
      have h4 := mul_le_mul_of_nonneg_left hL (by omega : 0 ≤ k + 2 * y)
      have e' : (k - 2) * ((k + 2 * y) * a - k ^ 2 * (q + 2 * k + 1) + 2 * (p ^ 2 - k ^ 2)) =
          (k + 2 * y) * ((k - 2) * a) -
            (k - 2) * (k ^ 2 * (q + 2 * k + 1) - 2 * (p ^ 2 - k ^ 2)) := by ring
      rw [← e] at h2
      rw [e']
      linarith
    have h4 := nonneg_of_mul_nonneg_right h3 (by omega : 0 < k - 2)
    have hpk : 0 ≤ p - k := by
      have := mul_le_mul_of_nonneg_left hk3 (by omega : 0 ≤ k)
      linarith
    have h5 : (p - k) * C ≤ (p - k) * (a - p - k) := mul_le_mul_of_nonneg_left (by omega) hpk
    have h6 : 0 ≤ k * (k * (a - q - 2 * k - 1) - 2 * Δ) := by
      have e : k * (k * (a - q - 2 * k - 1)) - 2 * ((p - k) * (a - p - k)) =
          (k + 2 * y) * a - k ^ 2 * (q + 2 * k + 1) + 2 * (p ^ 2 - k ^ 2) := by
        linear_combination (-a) * hp
      have e' : k * (k * (a - q - 2 * k - 1) - 2 * Δ) =
          k * (k * (a - q - 2 * k - 1)) - 2 * (k * Δ) := by ring
      rw [e']
      linarith
    have h7 := nonneg_of_mul_nonneg_right h6 (by omega : 0 < k)
    omega

/-- Bounds for the total gain of a list of costs. -/
theorem gain_le {κ u : ℕ} (hκ : 1 ≤ κ) (c : List ℕ) (hc : ∀ x ∈ c, 2 ≤ x ∧ x ≤ κ + 1) :
    let S := (c.map fun x => min (quadrics κ u) (Nat.multichoose x 2) - x).sum
    c.sum ≤ c.length * (κ + 1) ∧ S ≤ c.length * Nat.multichoose κ 2 ∧
      (2 * quadrics κ u ≤ (κ + 1) ^ 2 → 2 * S + c.sum ≤ κ * c.sum) ∧
      ((κ + 1) ^ 2 ≤ 2 * quadrics κ u →
        (κ + 1) * S + (κ + 1) * c.sum ≤ quadrics κ u * c.sum) := by
  induction c with
  | nil => simp
  | cons x c ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
    obtain ⟨h5, h6⟩ := hc x List.mem_cons_self
    have h7 := two_mul_multichoose x
    have h8 := two_mul_multichoose κ
    have h9 := multichoose_succ_two κ
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    set S := (c.map fun x => min (quadrics κ u) (Nat.multichoose x 2) - x).sum
    set d := min (quadrics κ u) (Nat.multichoose x 2) - x with hd
    have hd1 : d + x ≤ quadrics κ u ∨ d = 0 := by omega
    have hd2 : d + x ≤ Nat.multichoose x 2 ∨ d = 0 := by omega
    have hd3 : d ≤ Nat.multichoose κ 2 := by
      rcases Nat.lt_or_ge κ x with h | h
      · obtain rfl : x = κ + 1 := by omega
        omega
      · have : Nat.multichoose x 2 ≤ Nat.multichoose κ 2 := multichoose_mono h 2
        omega
    refine ⟨by rw [add_mul]; omega, by rw [add_mul]; omega, fun h => ?_, fun h => ?_⟩
    · have h10 : 2 * d + x ≤ κ * x := by
        rcases hd2 with h11 | h11
        · rcases Nat.lt_or_ge κ x with h12 | h12
          · obtain rfl : x = κ + 1 := by omega
            rcases hd1 with h13 | h13 <;> nlinarith
          · nlinarith
        · nlinarith
      have := h3 h
      rw [mul_add, mul_add]
      omega
    · have h10 : (κ + 1) * d + (κ + 1) * x ≤ quadrics κ u * x := by
        rcases Nat.lt_or_ge κ x with h12 | h12
        · obtain rfl : x = κ + 1 := by omega
          rcases hd1 with h13 | h13
          · nlinarith
          · rw [h13]; nlinarith
        · rcases hd2 with h13 | h13
          · have h14 : 2 * ((κ + 1) * d + (κ + 1) * x) ≤ (κ + 1) * (x * (x + 1)) := by nlinarith
            have h15 : (κ + 1) * (x * (x + 1)) ≤ (κ + 1) * (x * (κ + 1)) := by gcongr
            nlinarith
          · rw [h13]; nlinarith
      have := h4 h
      rw [mul_add, mul_add, mul_add]
      omega

/-- Data whose interval is too short can be replaced by data with one more variable. -/
theorem Adm.next {a Δ κ u m z : ℕ} (h : Adm a Δ κ u m z) (hΔ : 0 < Δ)
    (hshort : m + 1 + extras κ u + z < (a - 3) / 2) :
    ∃ m' ≤ m, ∃ z', Adm a Δ (κ + 1) (κ + 2) m' z' := by
  obtain ⟨hu, huk, hp3, c, rfl, hc, ha, hgain⟩ := h
  have h8 := two_mul_multichoose κ
  have hκ : 1 ≤ κ := by
    by_contra h0
    obtain rfl : κ = 0 := by omega
    rw [quadrics] at hp3
    simp at hp3
    omega
  obtain ⟨g1, g2, g3, g4⟩ := gain_le (u := u) hκ c hc
  have h6 := six_mul_multichoose κ
  have h7 := two_mul_multichoose u
  have hq := two_mul_multichoose (κ + 2)
  have h9 := multichoose_succ_two (κ + 1)
  have h10 := two_mul_multichoose (κ + 1)
  have hqq : quadrics (κ + 1) (κ + 2) = Nat.multichoose (κ + 2) 2 := h9.symm
  generalize (c.map fun x => min (quadrics κ u) (Nat.multichoose x 2) - x).sum = S at *
  have hroom := room_of_short (k := (κ + 1 : ℕ)) (u := u) (m := c.length) (z := z) (C := c.sum)
    (Δ := Δ) (a := a) (p := quadrics κ u) (P := extras κ u) (q := Nat.multichoose (κ + 2) 2)
    (by rw [quadrics]; zify at h8; push_cast; linarith)
    (by rw [extras]; zify at h6 h7; push_cast; linarith)
    (by zify at hq; push_cast; linarith) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast g1) (by omega)
    (fun h => by
      have h1 := g3 (by zify; push_cast at h; linarith)
      zify at h1 hgain; push_cast; linarith)
    (fun h => by
      have h1 := g4 (by zify; push_cast at h; linarith)
      have h2 := Nat.mul_le_mul_left (κ + 1) hgain
      zify at h1 h2; push_cast; linarith)
  have hpos : (0 : ℤ) < (a : ℤ) - Nat.multichoose (κ + 2) 2 - 2 * (κ + 1 : ℕ) - 1 := by
    by_contra h0
    have := mul_nonneg (by omega : (0 : ℤ) ≤ (κ + 1 : ℕ)) (neg_nonneg.2 (not_lt.1 h0))
    rw [mul_neg] at this
    omega
  let N := (a - Nat.multichoose (κ + 2) 2 - (κ + 2)) / (κ + 2)
  have hN : N * (κ + 2) ≤ a - Nat.multichoose (κ + 2) 2 - (κ + 2) := Nat.div_mul_le_self _ _
  have hN' : a - Nat.multichoose (κ + 2) 2 - (κ + 2) < (N + 1) * (κ + 2) := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ _ (by omega)
  have hm : min c.length N * (κ + 2) ≤ N * (κ + 2) :=
    Nat.mul_le_mul_right _ (min_le_right _ _)
  refine ⟨min c.length N, min_le_left _ _,
    a - (Nat.multichoose (κ + 2) 2 + (κ + 2) + min c.length N * (κ + 2)), by omega, by omega,
    by rw [hqq]; nlinarith, List.replicate (min c.length N) (κ + 2), List.length_replicate, ?_, ?_,
    ?_⟩
  · intro x hx
    obtain rfl := List.eq_of_mem_replicate hx
    omega
  · rw [List.sum_replicate, smul_eq_mul, hqq]
    omega
  · rw [List.map_replicate, List.sum_replicate, smul_eq_mul, hqq, min_self]
    have h11 : Nat.multichoose (κ + 2) 2 - (κ + 2) = Nat.multichoose (κ + 1) 2 := by
      have h12 : Nat.multichoose (κ + 2) 2 = Nat.multichoose (κ + 1) 2 + (κ + 2) := h9
      omega
    rw [h11]
    rcases le_total c.length N with h12 | h12
    · rw [min_eq_left h12]
      have h13 := multichoose_succ_two κ
      exact hgain.trans (g2.trans (Nat.mul_le_mul_left _ (by omega)))
    · rw [min_eq_right h12]
      have h13 : (a : ℤ) - Nat.multichoose (κ + 2) 2 - 2 * (κ + 1 : ℕ) - 1 ≤ N * (κ + 2) := by
        have h14 : (N + 1) * (κ + 2) = N * (κ + 2) + (κ + 2) := by ring
        rw [h14] at hN'
        have h15 : ((N * (κ + 2) : ℕ) : ℤ) = N * (κ + 2) := by push_cast; ring
        rw [← h15]
        omega
      have h14 := mul_le_mul_of_nonneg_left h13 (by omega : (0 : ℤ) ≤ (κ + 1 : ℕ))
      zify at h10 ⊢
      push_cast at h14 hroom h10
      have h15 : (N : ℤ) * (2 * Nat.multichoose (κ + 1) 2) = N * ((κ + 1) * (κ + 1 + 1)) := by
        rw [h10]
      linarith

/-- **Data whose interval reaches the middle value.** -/
theorem Adm.exists_long {a Δ t : ℕ} (hΔ : 0 < Δ) (d : ℕ) : ∀ {κ u m z : ℕ}, a ≤ κ + d →
    Adm a Δ κ u m z → m + 1 ≤ t → ∃ κ' u' m' z', Adm a Δ κ' u' m' z' ∧ m' + 1 ≤ t ∧
      (a - 3) / 2 ≤ m' + 1 + extras κ' u' + z' := by
  induction d with
  | zero =>
    rintro κ u m z hκ ⟨-, -, -, c, -, -, ha, -⟩ _
    omega
  | succ d ih =>
    intro κ u m z hκ h hm
    rcases Nat.lt_or_ge (m + 1 + extras κ u + z) ((a - 3) / 2) with h1 | h1
    · obtain ⟨m', hm', z', h2⟩ := h.next hΔ h1
      exact ih (by omega) h2 (by omega)
    · exact ⟨κ, u, m, z, h, hm, h1⟩

theorem Adm.start_le {a Δ κ u m z : ℕ} (h : Adm a Δ κ u m z) : m + 1 ≤ (a - 3) / 2 := by
  obtain ⟨hu, huk, hp3, c, rfl, hc, ha, -⟩ := h
  have h1 : 2 * c.length ≤ c.sum := by
    clear ha
    induction c with
    | nil => simp
    | cons x c ih =>
      have h2 := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
      have h3 := (hc x List.mem_cons_self).1
      simp only [List.length_cons, List.sum_cons]
      omega
  have h2 : 1 ≤ κ := by
    by_contra h0
    obtain rfl : κ = 0 := by omega
    rw [quadrics] at hp3
    simp at hp3
    omega
  omega

variable {K : Type*} [Field K] [Infinite K]

/-- Every attained type is connected to the middle value by attained types. -/
theorem Att.connected (h2 : (2 : K) ≠ 0) {r a t : ℕ} (h : Att K r a t) (har : a < r) (t' : ℕ)
    (h' : (t ≤ t' ∧ t' ≤ (a - 3) / 2) ∨ ((a - 3) / 2 ≤ t' ∧ t' ≤ t)) : Att K r a t' := by
  obtain ⟨κ, u, m, z, j, hadm, hmt, hj, hjt⟩ := h.exists_adm har
  rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨κ', u', m', z', h5, h6, h7⟩ := hadm.exists_long (by omega) a (by omega) hmt
    exact h5.att h2 har (by omega) (by omega)
  · have h5 := hadm.start_le
    rcases Nat.lt_or_ge t' j with h6 | h6
    · exact hadm.att h2 har (by omega) (by omega)
    · exact hjt t' h6 h4

/-- The type varies in an interval. -/
theorem interval_type (h2 : (2 : K) ≠ 0) {r a t₁ t₂ t : ℕ} (h₁ : Att K r a t₁)
    (h₂ : Att K r a t₂) (h3 : t₁ ≤ t) (h4 : t ≤ t₂) : Att K r a t := by
  rcases Nat.lt_or_ge a r with har | har
  · rcases le_total t ((a - 3) / 2) with h5 | h5
    · exact h₁.connected h2 har t (Or.inl ⟨h3, h5⟩)
    · exact h₂.connected h2 har t (Or.inr ⟨h5, h4⟩)
  · exact interval_type_of_le har h₁ h₂ h3 h4

end ZanelloLevelInterval
