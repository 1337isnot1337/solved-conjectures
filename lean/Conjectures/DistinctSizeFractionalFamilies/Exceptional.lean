import Conjectures.DistinctSizeFractionalFamilies.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Families of exceptional sets (Theorem 2)
-/

namespace DistinctSizeFractionalFamilies

open Finset

/-- Gram matrix expansion of a signed sum of indicator functions. -/
theorem signed_gram {α : Type*} [DecidableEq α] [Fintype α] (m : ℕ) (A : ℕ → Finset α)
    (v : ℕ → ℝ) :
    ∑ x : α, (∑ j ∈ range m, if x ∈ A j then v j else 0) ^ 2 =
      ∑ j ∈ range m, ∑ k ∈ range m, v j * v k * ((A j ∩ A k).card : ℝ) := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∀ x : α, ((if x ∈ A j then v j else 0) * if x ∈ A k then v k else 0) =
      if x ∈ A j ∩ A k then v j * v k else 0 := by
    intro x
    by_cases h1 : x ∈ A j <;> by_cases h2 : x ∈ A k <;> simp [h1, h2]
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `∑ v_j v_k min(d_j, d_k)` is a sum of squares over the levels `s < D`. -/
theorem signed_min (m D : ℕ) (d : ℕ → ℕ) (hd : ∀ j < m, d j ≤ D) (v : ℕ → ℝ) :
    ∑ j ∈ range m, ∑ k ∈ range m, v j * v k * ((min (d j) (d k) : ℕ) : ℝ) =
      ∑ s ∈ range D, (∑ j ∈ range m, if s < d j then v j else 0) ^ 2 := by
  symm
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∀ s : ℕ, ((if s < d j then v j else 0) * if s < d k then v k else 0) =
      if s ∈ range (min (d j) (d k)) then v j * v k else 0 := by
    intro s
    by_cases h1 : s < d j <;> by_cases h2 : s < d k <;> simp [h1, h2]
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_range]
  intro s hs
  have := hd j (mem_range.1 hj)
  have := lt_min_iff.1 (mem_range.1 hs)
  exact mem_range.2 (by omega)

/-- The sign `1` on the first half and `-1` on the second half. -/
def halfSign (h j : ℕ) : ℝ := if j < h then 1 else -1

theorem sum_halfSign_le (h i : ℕ) (hi : i ≤ h) : ∑ j ∈ range i, halfSign h j = i := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
  · simp
  · intro j hj
    have := mem_range.1 hj
    exact ite_eq_left (by omega)

theorem sum_halfSign_ge (h i : ℕ) : ∑ j ∈ range (h + i), halfSign h j = h - i := by
  rw [Finset.sum_range_add, sum_halfSign_le h h le_rfl,
    Finset.sum_congr rfl (g := fun _ => (-1 : ℝ))]
  · simp; ring
  · intro j _
    exact ite_eq_right (by omega)

theorem sum_sq_halfSign (h : ℕ) :
    2 * (h : ℝ) ^ 3 / 3 ≤ ∑ i ∈ range (2 * h), (∑ j ∈ range (i + 1), halfSign h j) ^ 2 := by
  have e1 : ∀ g : ℕ, ∑ i ∈ range g, ((i : ℝ) + 1) ^ 2 = (g : ℝ) * (g + 1) * (2 * g + 1) / 6 := by
    intro g
    induction g with
    | zero => simp
    | succ g ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have e2 : ∀ g : ℕ, ∑ i ∈ range g, ((h : ℝ) - ((i : ℝ) + 1)) ^ 2 =
      (g : ℝ) * h ^ 2 - h * (g * (g + 1)) + g * (g + 1) * (2 * g + 1) / 6 := by
    intro g
    induction g with
    | zero => simp
    | succ g ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [two_mul h, Finset.sum_range_add]
  have h1 : ∑ i ∈ range h, (∑ j ∈ range (i + 1), halfSign h j) ^ 2 =
      ∑ i ∈ range h, ((i : ℝ) + 1) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by
      rw [sum_halfSign_le h (i + 1) (mem_range.1 hi)]; push_cast; ring
  have h2 : ∑ i ∈ range h, (∑ j ∈ range (h + i + 1), halfSign h j) ^ 2 =
      ∑ i ∈ range h, ((h : ℝ) - ((i : ℝ) + 1)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      rw [add_assoc, sum_halfSign_ge h (i + 1)]; push_cast; ring
  rw [h1, h2, e1, e2]
  have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  nlinarith

/-- The main estimate: `2h` sets with increasing sizes, any two meeting in `θ` times the larger. -/
theorem exceptional_core {α : Type*} [DecidableEq α] [Fintype α] {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ < 1) (h : ℕ) (hh : 0 < h) (A : ℕ → Finset α)
    (hlt : ∀ i j, i < j → j < 2 * h → (A i).card < (A j).card)
    (hA : ∀ i j, i < j → j < 2 * h → ((A i ∩ A j).card : ℝ) = θ * (A j).card) :
    (h : ℝ) ^ 2 ≤ 3 * (1 - θ) * Fintype.card α / θ := by
  set m := 2 * h with hm
  set v := halfSign h
  set D := (A (m - 1)).card with hD
  set d : ℕ → ℕ := fun j => D - (A j).card with hd
  have hle : ∀ j < m, (A j).card ≤ D := by
    intro j hj
    rcases eq_or_lt_of_le (show j ≤ m - 1 by omega) with e | e
    · rw [e]
    · exact (hlt j (m - 1) e (by omega)).le
  have hsum0 : ∑ j ∈ range m, v j = 0 := by
    have := sum_halfSign_ge h h
    rw [← two_mul] at this
    rw [this]; ring
  have hsq : ∀ j, v j * v j = 1 := by
    intro j; simp only [v, halfSign]; split_ifs <;> norm_num
  have hentry : ∀ j ∈ range m, ∀ k ∈ range m, v j * v k * ((A j ∩ A k).card : ℝ) =
      (if j = k then (1 - θ) * (A j).card else 0) + θ * D * (v j * v k)
        - θ * (v j * v k * ((min (d j) (d k) : ℕ) : ℝ)) := by
    intro j hj k hk
    have hj' := hle j (mem_range.1 hj)
    have hk' := hle k (mem_range.1 hk)
    have key : ∀ a b, a < b → b < m → ((min (d a) (d b) : ℕ) : ℝ) = D - (A b).card := by
      intro a b hab hb
      have h1 := hlt a b hab hb
      have h2 := hle b hb
      rw [min_eq_right (by simp only [hd]; omega)]
      simp only [hd]; push_cast [h2]; ring
    rcases lt_trichotomy j k with h1 | h1 | h1
    · rw [ite_eq_right h1.ne, hA j k h1 (mem_range.1 hk), key j k h1 (mem_range.1 hk)]; ring
    · subst h1
      rw [ite_eq_left rfl, hsq, inter_self, min_self]
      simp only [hd]; push_cast [hj']; ring
    · rw [ite_eq_right h1.ne', inter_comm, hA k j h1 (mem_range.1 hj), min_comm,
        key k j h1 (mem_range.1 hj)]; ring
  have hgram := signed_gram m A v
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hentry j hj k hk] at hgram
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hgram
  have hz : ∑ i ∈ range m, v i * ∑ j ∈ range m, v j = 0 := by simp [hsum0]
  rw [hz, mul_zero, add_zero] at hgram
  have hdiag : ∑ j ∈ range m, ∑ k ∈ range m, (if j = k then (1 - θ) * ((A j).card : ℝ) else 0) =
      (1 - θ) * ∑ j ∈ range m, ((A j).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_ite_eq, ite_eq_left hj]
  rw [hdiag] at hgram
  have hpos : 0 ≤ ∑ x : α, (∑ j ∈ range m, if x ∈ A j then v j else 0) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmin : ∑ j ∈ range m, v j * ∑ k ∈ range m, v k * ((min (d j) (d k) : ℕ) : ℝ) =
      ∑ j ∈ range m, ∑ k ∈ range m, v j * v k * ((min (d j) (d k) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hlow : 2 * (h : ℝ) ^ 3 / 3 ≤
      ∑ j ∈ range m, ∑ k ∈ range m, v j * v k * ((min (d j) (d k) : ℕ) : ℝ) := by
    rw [signed_min m D d (fun j _ => Nat.sub_le _ _) v]
    refine (sum_sq_halfSign h).trans ?_
    have hdlt : ∀ i j, i < j → j < m → d j < d i := by
      intro i j hij hj
      have h1 := hlt i j hij hj
      have h2 := hle j hj
      simp only [hd]; omega
    have hlast : ∑ i ∈ range (2 * h), (∑ j ∈ range (i + 1), v j) ^ 2 =
        ∑ i ∈ range (m - 1), (∑ j ∈ range (i + 1), v j) ^ 2 := by
      have e : m = (m - 1) + 1 := by omega
      rw [← hm, e, Finset.sum_range_succ, ← e, hsum0]; simp
    rw [hlast]
    have hinj : Set.InjOn (fun i => d i - 1) (range (m - 1) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := mem_range.1 (mem_coe.1 ha)
      have hb' := mem_range.1 (mem_coe.1 hb)
      have ha1 := hdlt a (m - 1) (by omega) (by omega)
      have hb1 := hdlt b (m - 1) (by omega) (by omega)
      simp only at hab
      rcases lt_trichotomy a b with c | c | c
      · have := hdlt a b c (by omega); omega
      · exact c
      · have := hdlt b a c (by omega); omega
    have hval : ∀ i ∈ range (m - 1), (∑ j ∈ range (i + 1), v j) ^ 2 =
        (fun s => (∑ j ∈ range m, if s < d j then v j else 0) ^ 2) (d i - 1) := by
      intro i hi
      have hi' := mem_range.1 hi
      have hi1 := hdlt i (m - 1) (by omega) (by omega)
      simp only
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [mem_range, mem_filter]
      constructor
      · intro hj
        refine ⟨by omega, ?_⟩
        rcases eq_or_lt_of_le (show j ≤ i by omega) with c | c
        · rw [c]; omega
        · have := hdlt j i c (by omega); omega
      · rintro ⟨hj, hj2⟩
        by_contra hc
        have := hdlt i j (by omega) hj
        omega
    rw [Finset.sum_congr rfl hval, ← Finset.sum_image hinj (f := fun s =>
      (∑ j ∈ range m, if s < d j then v j else 0) ^ 2)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
    have hi1 := hdlt i (m - 1) (by have := mem_range.1 hi; omega) (by omega)
    have : d i ≤ D := Nat.sub_le _ _
    exact mem_range.2 (by omega)
  have hsizes : ∑ j ∈ range m, ((A j).card : ℝ) ≤ 2 * h * Fintype.card α := by
    refine (Finset.sum_le_sum (g := fun _ => (Fintype.card α : ℝ)) fun j _ => ?_).trans ?_
    · exact_mod_cast Finset.card_le_univ (A j)
    · simp [hm]
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  rw [le_div_iff₀ hθ]
  have h1 : θ * (2 * (h : ℝ) ^ 3 / 3) ≤ (1 - θ) * (2 * h * Fintype.card α) := by
    have a1 := mul_le_mul_of_nonneg_left hlow hθ.le
    have a2 := mul_le_mul_of_nonneg_left hsizes (sub_nonneg.2 hθ1.le)
    simp only [mul_assoc] at hgram a1 a2 ⊢
    linarith
  have h2 : (2 * (h : ℝ) / 3) * ((h : ℝ) ^ 2 * θ) ≤
      (2 * (h : ℝ) / 3) * (3 * (1 - θ) * Fintype.card α) := by nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- A finite family with distinct sizes can be listed by increasing size. -/
theorem exists_enum {α : Type*} [DecidableEq α] [Fintype α] (F : Finset (Finset α))
    (hF : DistinctSizes F) :
    ∃ A : ℕ → Finset α, (∀ i < F.card, A i ∈ F) ∧
      ∀ i j, i < j → j < F.card → (A i).card < (A j).card := by
  classical
  have hinj : Set.InjOn Finset.card (F : Set (Finset α)) := fun A hA B hB => hF A hA B hB
  set I := F.image Finset.card with hI
  have hc : I.card = F.card := Finset.card_image_of_injOn hinj
  have hex : ∀ i : Fin F.card, ∃ B ∈ F, B.card = I.orderEmbOfFin hc i := by
    intro i
    exact mem_image.1 (I.orderEmbOfFin_mem hc i)
  choose B hB hBc using hex
  refine ⟨fun i => if hi : i < F.card then B ⟨i, hi⟩ else ∅, ?_, ?_⟩
  · intro i hi
    simp only
    rw [dite_eq_left hi]; exact hB _
  · intro i j hij hj
    simp only
    rw [dite_eq_left (hij.trans hj), dite_eq_left hj, hBc, hBc]
    exact (I.orderEmbOfFin hc).strictMono hij

/-- **Theorem 2.** A family of subsets of an `n`-element set with distinct sizes, all of whose
members are exceptional, has at most `2 √(3 (1 - θ) n / θ) + 1` members. -/
theorem exceptional_family_bound {α : Type*} [DecidableEq α] [Fintype α] {θ : ℚ} (hθ : 0 < θ)
    (hθ1 : θ < 1) (F : Finset (Finset α)) (hF : DistinctSizes F)
    (hex : ∀ A ∈ F, IsExceptional θ F A) :
    (F.card : ℝ) ≤ 2 * √(3 * (1 - θ) * Fintype.card α / θ) + 1 := by
  obtain ⟨A, hA, hlt⟩ := exists_enum F hF
  have hsqrt := Real.sqrt_nonneg (3 * (1 - (θ : ℝ)) * Fintype.card α / θ)
  set h := F.card / 2 with hh
  have hcard : (F.card : ℝ) ≤ 2 * h + 1 := by
    exact_mod_cast (show F.card ≤ 2 * h + 1 by omega)
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · rw [h0] at hcard; push_cast at hcard; linarith
  have := exceptional_core (θ := θ) (by exact_mod_cast hθ) (by exact_mod_cast hθ1) h h0 A
    (fun i j hij hj => hlt i j hij (by omega)) (by
      intro i j hij hj
      have h1 := hlt i j hij (by omega)
      have h2 := hex (A i) (hA i (by omega)) (A j) (hA j (by omega))
        (fun e => by rw [e] at h1; exact lt_irrefl _ h1) h1.le
      exact_mod_cast h2)
  have h3 := Real.le_sqrt_of_sq_le this
  linarith

end DistinctSizeFractionalFamilies
