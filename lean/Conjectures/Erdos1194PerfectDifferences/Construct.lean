import Conjectures.Erdos1194PerfectDifferences.Good
import Conjectures.Erdos1194PerfectDifferences.Assembly
import Conjectures.Erdos1194PerfectDifferences.CloseCrossEnd
import Conjectures.Erdos1194PerfectDifferences.Omit

/-!
# Erdős #1194: the primary construction and the main theorem

With the points `omSeq hq k` chosen in `Good.lean`, the labels of level `k ≥ k₀` that are kept
are those of `Lab q k` that are not the first label of a bad quadruple with a far lower level.
The primary rows of the kept labels form a `Primary (9q) 20000 k₀` family; together with
`exists_perfect_of_primary` this proves the main theorem `erdos1194_exponent_2_9999`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace Erdos1194PerfectDifferences

/-! ## Exponent arithmetic -/

theorem e_disc (k : ℕ) (hk : 10 ^ 12 ≤ k) :
    (k + 1) / 1000000000 + 1 + (k / 10000000 + 1 + (k - k / 500) + 1) ≤ k - k / 4000 := by
  have h1 := Nat.div_mul_le_self (k + 1) 1000000000
  have h2 := Nat.div_mul_le_self k 10000000
  have h3 := Nat.lt_div_mul_add (a := k) (b := 500) (by norm_num)
  have h4 := Nat.div_mul_le_self k 4000
  generalize (k + 1) / 1000000000 = a at *
  generalize k / 10000000 = b at *
  generalize k / 500 = c at *
  generalize k / 4000 = d at *
  omega

theorem e_shortsum (l : ℕ) (hl : 10 ^ 12 ≤ l) :
    (12 * l + 12) / 1000000000 + 1 + (2 * l + l / 21000) ≤ 2 * l + l / 20000 + 1 := by
  have h1 := Nat.div_mul_le_self (12 * l + 12) 1000000000
  have h2 := Nat.div_mul_le_self l 21000
  have h3 := Nat.lt_div_mul_add (a := l) (b := 20000) (by norm_num)
  generalize (12 * l + 12) / 1000000000 = a at *
  generalize l / 21000 = b at *
  generalize l / 20000 = c at *
  omega

theorem crossSet_empty : crossSet (∅ : Finset (ℕ × ℤ)) = ∅ := by
  unfold crossSet; simp

section Build

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)

/-- The discarded labels of level `k`: first labels of bad quadruples with far lower levels. -/
noncomputable def Disc (k : ℕ) : Finset ℕ :=
  (farL k).biUnion (fun l => (BadQ q k l (omSeq hq k) (omSeq hq l)).image (fun Q => Q.1.1.1))

/-- The kept labels of level `k`. -/
noncomputable def Keep (k : ℕ) : Finset ℕ :=
  if k0s ≤ k then Lab q k \ Disc hq k else ∅

/-- The primary rows of level `k`. -/
noncomputable def prows (k : ℕ) : Finset (ℕ × ℤ) := rowsOf q (omSeq hq k) (Keep hq k)

include hq

theorem Keep_sub (k : ℕ) : Keep hq k ⊆ Lab q k := by
  unfold Keep; split_ifs
  · exact sdiff_subset
  · exact empty_subset _

theorem prows_empty {k : ℕ} (hk : ¬ k0s ≤ k) : prows hq k = ∅ := by
  unfold prows Keep rowsOf; simp [hk]

theorem mem_prows {k : ℕ} {r : ℕ × ℤ} (hr : r ∈ prows hq k) :
    k0s ≤ k ∧ ∃ n, n ∈ Lab q k ∧ n ∉ Disc hq k ∧ r = row q (omSeq hq k) n := by
  unfold prows rowsOf at hr
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hr
  unfold Keep at hn
  split_ifs at hn with h
  · obtain ⟨h1, h2⟩ := mem_sdiff.mp hn
    exact ⟨h, n, h1, h2, rfl⟩
  · simp at hn

theorem card_prows_le (k : ℕ) : (prows hq k).card ≤ (9 * q) ^ k :=
  card_image_le.trans ((card_le_card (Keep_sub hq k)).trans (card_Lab_le hq k))

theorem prows_ok (k : ℕ) : StageOK (9 * q) 20000 (2 * k) (prows hq k) := by
  by_cases hk : k0s ≤ k
  · exact stageOK_rows hq hk _ (Keep_sub hq k)
  · rw [prows_empty hq hk]; exact StageOK.empty _ _ _

/-- Distinct levels never share a cross difference. -/
theorem cross_lt {k l : ℕ} (hlk : l < k) {r₁ r₂ r₃ r₄ : ℕ × ℤ}
    (h₁ : r₁ ∈ prows hq k) (h₂ : r₂ ∈ prows hq k) (h12 : r₁ ≠ r₂)
    (h₃ : r₃ ∈ prows hq l) (h₄ : r₄ ∈ prows hq l) (h34 : r₃ ≠ r₄)
    {x₁ x₂ x₃ x₄ : ℤ} (hx₁ : x₁ ∈ ends r₁) (hx₂ : x₂ ∈ ends r₂) (hx₃ : x₃ ∈ ends r₃)
    (hx₄ : x₄ ∈ ends r₄) (he : x₁ - x₂ = x₃ - x₄) : False := by
  obtain ⟨-, n₁, hn₁, hd₁, rfl⟩ := mem_prows hq h₁
  obtain ⟨-, n₂, hn₂, -, rfl⟩ := mem_prows hq h₂
  obtain ⟨hl, n₃, hn₃, -, rfl⟩ := mem_prows hq h₃
  obtain ⟨-, n₄, hn₄, -, rfl⟩ := mem_prows hq h₄
  have hne12 : n₁ ≠ n₂ := fun h => h12 (by rw [h])
  have hne34 : n₃ ≠ n₄ := fun h => h34 (by rw [h])
  obtain ⟨σ₁, hσ₁, rfl⟩ := mem_ends_row hq _ hn₁ hx₁
  obtain ⟨σ₂, hσ₂, rfl⟩ := mem_ends_row hq _ hn₂ hx₂
  obtain ⟨σ₃, hσ₃, rfl⟩ := mem_ends_row hq _ hn₃ hx₃
  obtain ⟨σ₄, hσ₄, rfl⟩ := mem_ends_row hq _ hn₄ hx₄
  by_cases hc : 100 * (k - l + 1) ≤ l
  · exact close_cross_ne hq hl hlk hc _ _ hn₁ hn₂ hn₃ hn₄ hσ₁ hσ₂ hσ₃ hσ₄ hne12 he
  · push Not at hc
    have hfar : l ∈ farL k := mem_farL.mpr ⟨hl, hlk, hc⟩
    apply hd₁
    unfold Disc
    refine mem_biUnion.mpr ⟨l, hfar, mem_image.mpr
      ⟨(((n₁, σ₁), (n₂, σ₂)), ((n₃, σ₃), (n₄, σ₄))), ?_, rfl⟩⟩
    unfold BadQ
    exact mem_filter.mpr ⟨mem_base.mpr ⟨⟨hn₁, hσ₁⟩, ⟨hn₂, hσ₂⟩, ⟨hn₃, hσ₃⟩, ⟨hn₄, hσ₄⟩⟩,
      ⟨hne12, hne34⟩, he⟩

theorem prows_cross_inj (k k' : ℕ) : ∀ r₁ ∈ prows hq k, ∀ r₂ ∈ prows hq k, r₁ ≠ r₂ →
    ∀ r₃ ∈ prows hq k', ∀ r₄ ∈ prows hq k', r₃ ≠ r₄ →
    ∀ x₁ ∈ ends r₁, ∀ x₂ ∈ ends r₂, ∀ x₃ ∈ ends r₃, ∀ x₄ ∈ ends r₄,
    0 < x₁ - x₂ → x₁ - x₂ = x₃ - x₄ → k = k' ∧ x₁ = x₃ ∧ x₂ = x₄ := by
  intro r₁ h₁ r₂ h₂ h12 r₃ h₃ r₄ h₄ h34 x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hpos he
  rcases lt_trichotomy k' k with h | rfl | h
  · exact (cross_lt hq h h₁ h₂ h12 h₃ h₄ h34 hx₁ hx₂ hx₃ hx₄ he).elim
  · exact ⟨rfl, (prows_ok hq k').cross_inj r₁ h₁ r₂ h₂ h12 r₃ h₃ r₄ h₄ h34 x₁ hx₁ x₂ hx₂
      x₃ hx₃ x₄ hx₄ hpos he⟩
  · exact (cross_lt hq h h₃ h₄ h34 h₁ h₂ h12 hx₃ hx₄ hx₁ hx₂ he.symm).elim

/-! ## The omitted labels -/

theorem card_Disc_le {k : ℕ} (hk : k0s ≤ k) : 2 * (Disc hq k).card ≤ (9 * q) ^ (k - k / 4000) := by
  have hq0 := q_pos hq
  -- the bad quadruples
  have hD : (Disc hq k).card ≤ ∑ l ∈ farL k, (BadQ q k l (omSeq hq k) (omSeq hq l)).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  set E := Sk k + k - k / 500 + 1
  have hW : ∀ l ∈ farL k, Wt q k l (omSeq hq l) ≤ q ^ E := by
    intro l hl
    have hf := mem_farL.mp hl
    refine far_W_le hq hf (omSeq hq l) (fun hnar => omSeq_fwd hq l k ?_)
    rw [fwdL, mem_filter, mem_range]
    exact ⟨by omega, hf, hnar⟩
  have hfc : (farL k).card ≤ k := (card_filter_le _ _).trans (by rw [card_range])
  have hsum : ∑ l ∈ farL k, Wt q k l (omSeq hq l) ≤ k * q ^ E :=
    (sum_le_sum hW).trans (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hfc)
  have hfar := omSeq_far hq k
  set B := ∑ l ∈ farL k, (BadQ q k l (omSeq hq k) (omSeq hq l)).card
  have hB : q ^ Sk k * B ≤ q ^ Sk k * (k * q ^ (sl k + (k - k / 500) + 1)) := by
    calc q ^ Sk k * B ≤ q ^ sl k * (k * q ^ E) := hfar.trans (Nat.mul_le_mul_left _ hsum)
      _ = q ^ Sk k * (k * q ^ (sl k + (k - k / 500) + 1)) := by
        have : E = Sk k + (k - k / 500 + 1) := by
          have := Nat.div_le_self k 500; simp only [E]; omega
        rw [this]; ring
  have hB' : B ≤ k * q ^ (sl k + (k - k / 500) + 1) :=
    Nat.le_of_mul_le_mul_left hB (pow_pos hq0 _)
  have h2k : 2 * k ≤ q ^ ((k + 1) / 1000000000 + 1) := by
    have a := Nat.lt_two_pow_self (n := k)
    have b := two_pow_le' hq (k + 1)
    have c : 2 * k ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    exact c.trans b
  have hB0 := B0_le_of_k0s hk
  unfold B0 at hB0
  calc 2 * (Disc hq k).card ≤ 2 * k * q ^ (sl k + (k - k / 500) + 1) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hD.trans hB')
    _ ≤ q ^ ((k + 1) / 1000000000 + 1) * q ^ (sl k + (k - k / 500) + 1) :=
        Nat.mul_le_mul_right _ h2k
    _ = q ^ ((k + 1) / 1000000000 + 1 + (sl k + (k - k / 500) + 1)) := by rw [← pow_add]
    _ ≤ q ^ (k - k / 4000) := Nat.pow_le_pow_right hq0 (by unfold sl; exact e_disc k (by omega))
    _ ≤ (9 * q) ^ (k - k / 4000) := Nat.pow_le_pow_left (by omega) _

theorem prows_omit (k : ℕ) (hk : k0s ≤ k) :
    ((levelSet (9 * q) k).filter (fun n => ∀ r ∈ prows hq k, r.1 ≠ n)).card ≤
      (9 * q) ^ (k - k / 4000) := by
  have hsub : (levelSet (9 * q) k).filter (fun n => ∀ r ∈ prows hq k, r.1 ≠ n) ⊆
      (levelSet (9 * q) k).filter (fun n => n ∉ Lab q k) ∪ Disc hq k := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    by_cases hL : n ∈ Lab q k
    · by_cases hD : n ∈ Disc hq k
      · exact mem_union_right _ hD
      · exfalso
        have : row q (omSeq hq k) n ∈ prows hq k := by
          unfold prows rowsOf Keep; simp only [hk, ↓reduceIte]
          exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hL, hD⟩)
        exact hn2 _ this rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hn1, hL⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 := card_not_Lab_le hq hk
  have h2 := card_Disc_le hq hk
  omega

/-! ## Short cross differences -/

theorem term_le (l : ℕ) (hl : k0s ≤ l) (k : ℕ) :
    ((crossSet (prows hq k)).filter (fun v => v < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3))).card ≤
      if k < 3 * l + 3 then 4 * (9 * q) ^ (2 * l + l / 21000) else 0 := by
  have hq0 := q_pos hq
  have hp1 : 1 ≤ 9 * q := by omega
  by_cases hk0 : k0s ≤ k
  swap
  · rw [prows_empty hq hk0, crossSet_empty]; simp
  by_cases hkl : k ≤ l
  · simp only [show k < 3 * l + 3 by omega, ↓reduceIte]
    refine (card_filter_le _ _).trans ((card_crossSet_le _).trans ?_)
    have := card_prows_le hq k
    calc 4 * (prows hq k).card ^ 2 ≤ 4 * ((9 * q) ^ k) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)
      _ = 4 * (9 * q) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1 (by omega))
  push Not at hkl
  by_cases hs : k + 200000 < Hc l + 3
  · have hH := Hc_le l
    simp only [show k < 3 * l + 3 by omega, ↓reduceIte]
    have hsl : l ∈ shortL k := by
      rw [shortL, mem_filter, mem_range]; exact ⟨hkl, hl, hs⟩
    have hsh := omSeq_short hq k l hsl
    have hsub : (crossSet (prows hq k)).filter (fun v => v < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3)) ⊆
        (ShortP q k l (omSeq hq k)).image
          (fun ee => P q (omSeq hq k) ee.1 - P q (omSeq hq k) ee.2) := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
      obtain ⟨hpos, r, hr, r', hr', hne, x, hx, x', hx', rfl⟩ := mem_crossSet.mp hv1
      obtain ⟨-, n, hn, -, rfl⟩ := mem_prows hq hr
      obtain ⟨-, n', hn', -, rfl⟩ := mem_prows hq hr'
      have hnn : n ≠ n' := fun h => hne (by rw [h])
      obtain ⟨σ, hσ, rfl⟩ := mem_ends_row hq _ hn hx
      obtain ⟨σ', hσ', rfl⟩ := mem_ends_row hq _ hn' hx'
      refine mem_image.mpr ⟨((n, σ), (n', σ')), ?_, rfl⟩
      unfold ShortP
      refine mem_filter.mpr ⟨?_, hnn, ?_⟩
      · simp only [mem_product, EL, mem_Sg]
        exact ⟨⟨hn, hσ⟩, ⟨hn', hσ'⟩⟩
      · rw [abs_of_pos hpos]; exact hv2
    refine (card_le_card hsub).trans (card_image_le.trans (hsh.trans ?_))
    calc q ^ (2 * l + l / 21000) ≤ (9 * q) ^ (2 * l + l / 21000) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by norm_num)
  · push Not at hs
    have : (crossSet (prows hq k)).filter (fun v => v < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3)) = ∅ := by
      rw [filter_eq_empty_iff]
      intro v hv hlt
      obtain ⟨hpos, r, hr, r', hr', hne, x, hx, x', hx', rfl⟩ := mem_crossSet.mp hv
      have hb := (prows_ok hq k).cross_big r hr r' hr' hne x hx x' hx'
      rw [abs_of_pos hpos] at hb
      have hk2 : 2 * k / 2 + 10 * 20000 = k + 200000 := by omega
      rw [hk2] at hb
      have hmono : ((9 * q : ℕ) : ℤ) ^ (Hc l + 3) ≤ ((9 * q : ℕ) : ℤ) ^ (k + 200000) :=
        pow_le_pow_right₀ (by exact_mod_cast hp1) hs
      linarith
    rw [this, card_empty]; exact Nat.zero_le _

theorem prows_short (l : ℕ) (hl : k0s ≤ l) (K : ℕ) :
    (((range K).biUnion fun k => crossSet (prows hq k)).filter
      (fun v => v < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3))).card ≤ (9 * q) ^ (2 * l + l / 20000 + 1) := by
  have hq0 := q_pos hq
  set T := 4 * (9 * q) ^ (2 * l + l / 21000)
  rw [filter_biUnion]
  refine card_biUnion_le.trans ?_
  calc ∑ k ∈ range K, ((crossSet (prows hq k)).filter
          (fun v => v < ((9 * q : ℕ) : ℤ) ^ (Hc l + 3))).card
      ≤ ∑ k ∈ range K, (if k < 3 * l + 3 then T else 0) := sum_le_sum fun k _ => term_le hq l hl k
    _ = ∑ k ∈ (range K).filter (fun k => k < 3 * l + 3), T := by rw [sum_filter]
    _ ≤ ∑ k ∈ range (3 * l + 3), T := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro k hk; rw [mem_filter] at hk; exact mem_range.mpr hk.2
    _ = (12 * l + 12) * (9 * q) ^ (2 * l + l / 21000) := by
        rw [sum_const, card_range, smul_eq_mul]; simp only [T]; ring
    _ ≤ q ^ ((12 * l + 12) / 1000000000 + 1) * (9 * q) ^ (2 * l + l / 21000) := by
        refine Nat.mul_le_mul_right _ ?_
        exact (Nat.lt_two_pow_self).le.trans (two_pow_le' hq _)
    _ ≤ (9 * q) ^ ((12 * l + 12) / 1000000000 + 1) * (9 * q) ^ (2 * l + l / 21000) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (9 * q) ^ ((12 * l + 12) / 1000000000 + 1 + (2 * l + l / 21000)) := by rw [← pow_add]
    _ ≤ _ := by
        have hB0 := B0_le_of_k0s hl
        unfold B0 at hB0
        exact Nat.pow_le_pow_right (by omega) (e_shortsum l (by omega))

/-- **The primary construction lemma** for `p = 9q`, `M = 20000`, `k₀ = k0s`. -/
noncomputable def primaryOf : Primary (9 * q) 20000 k0s where
  rows := prows hq
  below := fun k hk => prows_empty hq (by omega)
  level := by
    intro k r hr
    obtain ⟨-, n, hn, -, rfl⟩ := mem_prows hq hr
    have := mem_Lab hq hn
    exact ⟨this.1, this.2.1⟩
  ok := prows_ok hq
  cross_inj := prows_cross_inj hq
  omit_le := prows_omit hq
  short := prows_short hq

end Build

/-! ## The main theorem -/

/-- **Erdős Problem #1194, exponent `2.9999`.** There is a set `A` of positive integers such that
every `n ≥ 1` has exactly one representation `n = a - b` with `a, b ∈ A`, and for a constant `C`
the larger endpoint of the representation of `n` satisfies `a ≤ C n^{2.9999}`. -/
theorem erdos1194_exponent_2_9999 :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, 0 < n → ∃! ab : ℕ × ℕ, ab.1 ∈ A ∧ ab.2 ∈ A ∧ (ab.1 : ℤ) - ab.2 = n) ∧
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ a ∈ A, ∀ b ∈ A, (a : ℤ) - b = n →
        (a : ℝ) ≤ C * (n : ℝ) ^ (2.9999 : ℝ) := by
  obtain ⟨q, hqge, hqp⟩ := Nat.exists_infinite_primes (2 ^ Gq)
  have : Fact q.Prime := ⟨hqp⟩
  have h400 : 2 ^ 400000 ≤ 9 * q := by
    have := q_ge hqge 400000 (by rw [Gq_def]; norm_num); omega
  have hodd : Odd (9 * q) := by
    have := q_odd hqge; exact Nat.odd_iff.mpr (by omega)
  have hcode : 8 * sidonCode (2 * 20000) (2 * 20000) < 9 * q := code_small hqge
  exact exists_perfect_of_primary h400 hodd le_rfl hcode (primaryOf hqge)

end Erdos1194PerfectDifferences
