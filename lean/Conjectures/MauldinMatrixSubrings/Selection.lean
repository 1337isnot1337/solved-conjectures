import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Selection of scales

A function on `{0, …, G}` with increments at most two and large final value has many points from
which it stays above a line of definite slope. Two such points at a suitable distance have sums,
with multiplicity, close to any large enough target.
-/

namespace MauldinMatrixSubrings

open Finset

/-- From `a` on, up to `G`, the function `P` stays above the line of slope `2/S`. -/
def Rising (S G : ℕ) (P : ℕ → ℝ) (a : ℕ) : Prop :=
  ∀ u, a + u ≤ G → P a + 2 / S * u ≤ P (a + u)

open Classical in
/-- Counting rising points. -/
theorem card_rising {S G : ℕ} {P : ℕ → ℝ} (hstep : ∀ g < G, P (g + 1) ≤ P g + 2) :
    P G - 2 / S * G - P 0 ≤ 2 * ((range G).filter fun a => Rising S G P a).card := by
  set q : ℕ → ℝ := fun g => P g - 2 / S * g with hq
  have key : ∀ j ≤ G, ∃ v : ℝ, (∀ u, G - j ≤ u → u ≤ G → v ≤ q u) ∧
      q G - v ≤ 2 * ((Ico (G - j) G).filter fun a => Rising S G P a).card := by
    intro j
    induction j with
    | zero =>
      refine fun _ => ⟨q G, fun u h1 h2 => ?_, by simp⟩
      rw [show u = G by omega]
    | succ j ih =>
      intro hj
      obtain ⟨v, hv, hc⟩ := ih (by omega)
      set a := G - (j + 1) with ha
      have ha1 : G - j = a + 1 := by omega
      rw [ha1] at hv hc
      have hins : Ico a G = insert a (Ico (a + 1) G) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      by_cases hva : v ≤ q a
      · refine ⟨v, fun u h1 h2 => ?_, hc.trans ?_⟩
        · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · exact hva
          · exact hv u h1 h2
        · gcongr; omega
      · push Not at hva
        have hrise : Rising S G P a := by
          intro u hu
          rcases Nat.eq_zero_or_pos u with rfl | hu0
          · simp
          have := hva.le.trans (hv (a + u) (by omega) hu)
          simp only [hq] at this
          push_cast at this
          linarith
        refine ⟨q a, fun u h1 h2 => ?_, ?_⟩
        · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · exact le_rfl
          · exact hva.le.trans (hv u h1 h2)
        · rw [hins, filter_insert, ite_eq_left hrise, card_insert_of_notMem (by simp)]
          push_cast
          have h1 := hv (a + 1) le_rfl (by omega)
          have h2 := hstep a (by omega)
          have h3 : q (a + 1) ≤ q a + 2 := by
            simp only [hq]; push_cast
            have : (0 : ℝ) ≤ 2 / S := by positivity
            linarith
          linarith
  obtain ⟨v, hv, hc⟩ := key G le_rfl
  rw [Nat.sub_self, ← range_eq_Ico] at hc
  have h0 := hv 0 (by omega) (by omega)
  simp only [hq, Nat.cast_zero, mul_zero, sub_zero] at h0 hc
  linarith

/-- Two rising points at distance between `h` and `4 S h`, away from both ends. -/
theorem exists_pair {S h G : ℕ} (hS : 0 < S) (hh : 0 < h) (hG : G = 48 * S ^ 2 * h) {P : ℕ → ℝ}
    (h0 : P 0 ≤ 1) (hstep : ∀ g < G, P (g + 1) ≤ P g + 2) (hend : 4 / S * G - 2 ≤ P G) :
    ∃ a b, 12 * S * h ≤ a ∧ a + h ≤ b ∧ b ≤ a + 4 * S * h ∧ b + 12 * S * h ≤ G ∧
      Rising S G P a ∧ Rising S G P b := by
  classical
  have hSh : 0 < S * h := Nat.mul_pos hS hh
  have hcount := card_rising (S := S) hstep
  set A := (range G).filter fun a => Rising S G P a with hA
  have hGS : (2 : ℝ) / S * G = 96 * (S * h) := by rw [hG]; push_cast; field_simp; norm_num
  have hAcard : 48 * (S * h) - 1 ≤ A.card := by
    have h1 : (4 : ℝ) / S * G = 192 * (S * h) := by rw [hG]; push_cast; field_simp; norm_num
    rw [hGS] at hcount; rw [h1] at hend
    have h2 : (96 * (S * h) : ℝ) < 2 * A.card + 4 := by linarith
    have h3 : 96 * (S * h) < 2 * A.card + 4 := by exact_mod_cast h2
    omega
  set A' := A.filter fun a => 12 * (S * h) ≤ a ∧ a + 12 * (S * h) ≤ G with hA'
  have hG' : G = 12 * S * (4 * (S * h)) := by rw [hG]; ring
  have hsub : A ⊆ A' ∪ (range (12 * (S * h)) ∪ Ioo (G - 12 * (S * h)) G) := by
    intro a ha
    have haG := mem_range.1 (mem_filter.1 ha).1
    simp only [hA', mem_union, mem_filter, mem_range, mem_Ioo]
    by_cases h1 : a < 12 * (S * h)
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : a + 12 * (S * h) ≤ G
      · exact Or.inl ⟨ha, by omega, h2⟩
      · exact Or.inr (Or.inr ⟨by omega, haG⟩)
  have hGbig : 48 * (S * h) ≤ G := by rw [hG']; nlinarith
  have hA'card : 24 * (S * h) ≤ A'.card := by
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_range, Nat.card_Ioo] at h1
    omega
  have hmaps : ∀ a ∈ A', a / (4 * (S * h)) ∈ range (12 * S) := by
    intro a ha
    have haG := mem_range.1 (mem_filter.1 (mem_filter.1 ha).1).1
    rw [mem_range, Nat.div_lt_iff_lt_mul (by omega), ← hG']; exact haG
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (n := 2 * h - 1) (by
      rw [card_range]
      calc 12 * S * (2 * h - 1) < 12 * S * (2 * h) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = 24 * (S * h) := by ring
        _ ≤ _ := hA'card)
  set F := A'.filter fun a => a / (4 * (S * h)) = y with hF
  have hne : F.Nonempty := card_pos.1 (by omega)
  have hmin := F.min'_mem hne
  have hmax := F.max'_mem hne
  set a := F.min' hne with ha
  set b := F.max' hne with hb
  have hcard : F.card ≤ b + 1 - a := by
    rw [← Nat.card_Icc]
    exact card_le_card fun x hx => mem_Icc.2 ⟨F.min'_le x hx, F.le_max' x hx⟩
  have ha1 := mem_filter.1 hmin
  have hb1 := mem_filter.1 hmax
  have ha2 := mem_filter.1 ha1.1
  have hb2 := mem_filter.1 hb1.1
  have ha3 := Nat.div_add_mod a (4 * (S * h))
  have hb3 := Nat.div_add_mod b (4 * (S * h))
  have hb4 := Nat.mod_lt b (show 0 < 4 * (S * h) by omega)
  rw [ha1.2] at ha3
  rw [hb1.2] at hb3
  have ha5 := (mem_filter.1 ha2.1).2
  have hb5 := (mem_filter.1 hb2.1).2
  refine ⟨a, b, ?_, ?_, ?_, ?_, ha5, hb5⟩
  · rw [mul_assoc]; exact ha2.2.1
  · omega
  · rw [mul_assoc]; omega
  · rw [mul_assoc]; exact hb2.2.2

/-- Sums of the two selected scales come close to every large target from below. -/
theorem exists_sum {S h G k₀ a b : ℕ} (hS : 0 < S) (hh : 0 < h) (hG : G = 48 * S ^ 2 * h)
    (ha : 12 * S * h ≤ a) (hab : a + h ≤ b) (hba : b ≤ a + 4 * S * h) (hbG : b ≤ G) {T : ℝ}
    (hT : (48 * S ^ 2 + k₀ + 1 : ℕ) * (G : ℝ) + 4 * S * h ≤ T) :
    ∃ p q : ℕ, k₀ + 1 ≤ p + q ∧ ((p + q : ℕ) : ℝ) * (12 * S * h) ≤ T ∧
      p * (a : ℝ) + q * b + 4 * S * h ≤ T ∧ T ≤ p * (a : ℝ) + q * b + 8 * S * h := by
  have hSh : 0 < 12 * S * h := by positivity
  have ha0 : (0 : ℝ) < a := by exact_mod_cast lt_of_lt_of_le hSh ha
  obtain ⟨g, rfl⟩ : ∃ g, b = a + g := ⟨b - a, by omega⟩
  have hg : h ≤ g := by omega
  have hg' : g ≤ 4 * S * h := by omega
  have hg0 : (0 : ℝ) < g := by exact_mod_cast lt_of_lt_of_le hh hg
  have haG : a ≤ G := by omega
  set T' : ℝ := T - 4 * S * h with hT'
  have hT'0 : 0 ≤ T' := by
    have : (0 : ℝ) ≤ (48 * S ^ 2 + k₀ + 1 : ℕ) * (G : ℝ) := by positivity
    linarith
  set N := ⌊T' / a⌋₊ with hN
  have hN1 : (N : ℝ) * a ≤ T' := by
    have := Nat.floor_le (div_nonneg hT'0 ha0.le)
    rwa [le_div_iff₀ ha0] at this
  have hN2 : T' < (N + 1) * a := by
    have := Nat.lt_floor_add_one (T' / a)
    rwa [div_lt_iff₀ ha0] at this
  have hNbig : 48 * S ^ 2 + k₀ + 1 ≤ N := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ ha0]
    calc ((48 * S ^ 2 + k₀ + 1 : ℕ) : ℝ) * a ≤ (48 * S ^ 2 + k₀ + 1 : ℕ) * (G : ℝ) := by
          gcongr
      _ ≤ T' := by linarith
  set q := ⌊(T' - N * a) / g⌋₊ with hq
  have hrem : 0 ≤ T' - N * a := by linarith
  have hq1 : (q : ℝ) * g ≤ T' - N * a := by
    have := Nat.floor_le (div_nonneg hrem hg0.le)
    rwa [le_div_iff₀ hg0] at this
  have hq2 : T' - N * a < (q + 1) * g := by
    have := Nat.lt_floor_add_one ((T' - N * a) / g)
    rwa [div_lt_iff₀ hg0] at this
  have hqN : q ≤ N := by
    have h1 : (q : ℝ) * h ≤ 48 * S ^ 2 * h := by
      calc (q : ℝ) * h ≤ q * g := by gcongr
        _ ≤ a := by linarith
        _ ≤ G := by exact_mod_cast haG
        _ = _ := by rw [hG]; push_cast; ring
    have h2 : (q : ℝ) ≤ 48 * S ^ 2 := le_of_mul_le_mul_right h1 (by exact_mod_cast hh)
    have h3 : q ≤ 48 * S ^ 2 := by exact_mod_cast h2
    omega
  have hcast : ((N - q : ℕ) : ℝ) = N - q := Nat.cast_sub hqN
  have hg'' : (g : ℝ) ≤ 4 * S * h := by exact_mod_cast hg'
  refine ⟨N - q, q, by omega, ?_, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hqN]
    have h1 : (12 * S * h : ℝ) ≤ a := by exact_mod_cast ha
    have h2 : (0 : ℝ) ≤ 4 * S * h := by positivity
    calc (N : ℝ) * (12 * S * h) ≤ N * a := by gcongr
      _ ≤ T := by linarith
  · rw [hcast]; push_cast; linarith
  · rw [hcast]; push_cast; linarith

end MauldinMatrixSubrings
