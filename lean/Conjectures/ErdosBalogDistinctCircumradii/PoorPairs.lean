import Conjectures.ErdosBalogDistinctCircumradii.RichLines
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring

/-!
# Many pairs on lines with few points

If no line contains more than a small positive fraction of the points, then half of the ordered
pairs lie on nonvertical lines with fewer than an absolute constant number of points.
-/

namespace ErdosBalogDistinctCircumradii

open Finset

noncomputable section

/-- Slope and intercept of the line through two points with different abscissas. -/
def lineThrough (z w : ℝ × ℝ) : ℝ × ℝ :=
  ((w.2 - z.2) / (w.1 - z.1), z.2 - (w.2 - z.2) / (w.1 - z.1) * z.1)

theorem lineThrough_left (z w : ℝ × ℝ) :
    z.2 = (lineThrough z w).1 * z.1 + (lineThrough z w).2 := by
  simp [lineThrough]

theorem lineThrough_right {z w : ℝ × ℝ} (h : z.1 ≠ w.1) :
    w.2 = (lineThrough z w).1 * w.1 + (lineThrough z w).2 := by
  have : w.1 - z.1 ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [lineThrough]
  field_simp
  ring

/-- The richness threshold. -/
def richBound : ℕ := 2 ^ 18

theorem sq_eq_sum_odd (n : ℕ) : ∑ j ∈ range n, (2 * j + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem sq_le_layers {K M o : ℕ} (hoM : o ≤ M) :
    o ^ 2 ≤ K ^ 2 + ∑ j ∈ Ico K M, if j ≤ o then 2 * j + 1 else 0 := by
  rcases le_or_gt o K with h | h
  · exact (Nat.pow_le_pow_left h 2).trans (Nat.le_add_right _ _)
  · have h1 : ∑ j ∈ Ico K o, (2 * j + 1) ≤ ∑ j ∈ Ico K M, if j ≤ o then 2 * j + 1 else 0 := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset fun j hj => ?_
      rw [mem_Ico] at hj
      simp only [mem_filter, mem_Ico]; omega
    have h2 : K ^ 2 + ∑ j ∈ Ico K o, (2 * j + 1) = o ^ 2 := by
      rw [← sq_eq_sum_odd K, ← sq_eq_sum_odd o, range_eq_Ico, range_eq_Ico,
        sum_Ico_consecutive _ (Nat.zero_le _) h.le]
    omega

/-- The pairs on rich lines are few. -/
theorem rich_square_sum {P L : Finset (ℝ × ℝ)} {K M : ℕ} (hK2 : 2 ≤ K)
    (hK : ∀ l ∈ L, K ≤ (onLine P l).card) (hM : ∀ l ∈ L, (onLine P l).card ≤ M) :
    ∑ l ∈ L, ((onLine P l).card : ℝ) ^ 2 ≤
      28672 * (P.card : ℝ) ^ 2 / K + 16 * P.card * K + 48 * P.card * M := by
  classical
  set v : ℝ := (P.card : ℝ) with hv
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h1 : ∑ l ∈ L, ((onLine P l).card : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 * L.card +
      ∑ j ∈ Ico K M, (2 * (j : ℝ) + 1) * (L.filter fun l => j ≤ (onLine P l).card).card := by
    have h := sum_le_sum fun l (hl : l ∈ L) => sq_le_layers (K := K) (hM l hl)
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_comm] at h
    have e : ∀ j, (∑ l ∈ L, if j ≤ (onLine P l).card then 2 * j + 1 else 0) =
        (2 * j + 1) * (L.filter fun l => j ≤ (onLine P l).card).card := by
      intro j; rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    simp only [e] at h
    have h' : ((∑ l ∈ L, (onLine P l).card ^ 2 : ℕ) : ℝ) ≤ ((L.card * K ^ 2 + ∑ j ∈ Ico K M,
      (2 * j + 1) * (L.filter fun l => j ≤ (onLine P l).card).card : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have h2 : ∀ j ∈ Ico K M, (2 * (j : ℝ) + 1) * (L.filter fun l => j ≤ (onLine P l).card).card ≤
      12288 * v ^ 2 * ((j : ℝ) ^ 2)⁻¹ + 48 * v := by
    intro j hj
    have hj2 : 2 ≤ j := hK2.trans (mem_Ico.mp hj).1
    have hjR : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    have hj0 : (0 : ℝ) < j := by linarith
    have h := rich_lines_card (L := L.filter fun l => j ≤ (onLine P l).card) hj2
      (fun l hl => (mem_filter.mp hl).2)
    calc _ ≤ (3 * (j : ℝ)) * (4096 * v ^ 2 / (j : ℝ) ^ 3 + 16 * v / j) := by
          apply mul_le_mul _ h (Nat.cast_nonneg _) (by positivity)
          linarith
      _ = _ := by field_simp; ring
  have h3 := rich_lines_card hK2 hK
  have h4 : ∑ j ∈ Ico K M, ((j : ℝ) ^ 2)⁻¹ ≤ 2 / K := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) (K - 1) M
    have e : Ioo (K - 1) M = Ico K M := by ext j; simp only [mem_Ioo, mem_Ico]; omega
    rw [e, Nat.cast_sub (by omega)] at h
    simpa using h
  calc _ ≤ _ := h1
    _ ≤ (K : ℝ) ^ 2 * (4096 * v ^ 2 / (K : ℝ) ^ 3 + 16 * v / K) +
        ∑ j ∈ Ico K M, (12288 * v ^ 2 * ((j : ℝ) ^ 2)⁻¹ + 48 * v) :=
      add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) (sum_le_sum h2)
    _ ≤ (K : ℝ) ^ 2 * (4096 * v ^ 2 / (K : ℝ) ^ 3 + 16 * v / K) +
        (12288 * v ^ 2 * (2 / K) + M * (48 * v)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      refine add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity)) ?_)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
    _ = _ := by field_simp; ring

open Classical in
/-- Ordered pairs with different abscissas on a line with fewer than `richBound` points. -/
def poorPairs (P : Finset (ℝ × ℝ)) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (P ×ˢ P).filter fun p => p.1.1 ≠ p.2.1 ∧ (onLine P (lineThrough p.1 p.2)).card < richBound

theorem poorPairs_card {P : Finset (ℝ × ℝ)} (hv : 2 ^ 26 ≤ P.card)
    (hline : ∀ l, 1000 * (onLine P l).card ≤ P.card)
    (hvert : ∀ x : ℝ, 1000 * (P.filter fun z => z.1 = x).card ≤ P.card) :
    P.card ^ 2 ≤ 2 * (poorPairs P).card := by
  classical
  let A := (P ×ˢ P).filter fun p => p.1.1 = p.2.1
  let B := (P ×ˢ P).filter fun p => p.1.1 ≠ p.2.1 ∧
    richBound ≤ (onLine P (lineThrough p.1 p.2)).card
  have hcover : P ×ˢ P ⊆ A ∪ B ∪ poorPairs P := by
    intro p hp
    simp only [mem_union, A, B, poorPairs, mem_filter, hp, true_and]
    by_cases h1 : p.1.1 = p.2.1
    · simp [h1]
    · rcases le_or_gt richBound (onLine P (lineThrough p.1 p.2)).card with h | h <;> simp [h1, h]
  have h0 := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_product] at h0
  have hA : 1000 * A.card ≤ P.card * P.card := by
    have : A.card = ∑ z ∈ P, (P.filter fun w => w.1 = z.1).card := by
      simp only [A, card_filter, sum_product]
      refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
      simp only [eq_comm]
    rw [this, mul_sum]
    exact (sum_le_card_nsmul _ _ _ fun z _ => hvert z.1).trans_eq (by simp)
  let L := (B.image fun p => lineThrough p.1 p.2)
  have hB : B.card ≤ ∑ l ∈ L, (onLine P l).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p => lineThrough p.1 p.2) (t := L)
      (fun p hp => mem_image_of_mem _ hp)]
    refine sum_le_sum fun l _ => ?_
    rw [pow_two, ← card_product]
    refine card_le_card fun p hp => ?_
    obtain ⟨hpB, rfl⟩ := mem_filter.mp hp
    obtain ⟨hpP, hne, -⟩ := mem_filter.mp hpB
    obtain ⟨h1, h2⟩ := mem_product.mp hpP
    exact mem_product.mpr ⟨mem_onLine.mpr ⟨h1, lineThrough_left _ _⟩,
      mem_onLine.mpr ⟨h2, lineThrough_right hne⟩⟩
  have hL : ∀ l ∈ L, richBound ≤ (onLine P l).card := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
    exact (mem_filter.mp hp).2.2
  have hLM : ∀ l ∈ L, (onLine P l).card ≤ P.card / 1000 := fun l _ => by
    have := hline l; omega
  have h1 := rich_square_sum (by norm_num [richBound]) hL hLM
  have hB' : (B.card : ℝ) ≤ ∑ l ∈ L, ((onLine P l).card : ℝ) ^ 2 := by exact_mod_cast hB
  have hM : ((P.card / 1000 : ℕ) : ℝ) ≤ P.card / 1000 := by exact_mod_cast Nat.cast_div_le
  have hv' : (2 : ℝ) ^ 26 ≤ P.card := by exact_mod_cast hv
  have hA' : 1000 * (A.card : ℝ) ≤ (P.card : ℝ) * P.card := by exact_mod_cast hA
  have h0' : (P.card : ℝ) * P.card ≤ A.card + B.card + (poorPairs P).card := by exact_mod_cast h0
  have hK : ((richBound : ℕ) : ℝ) = 262144 := by norm_num [richBound]
  rw [hK] at h1
  have key : (P.card : ℝ) ^ 2 ≤ 2 * (poorPairs P).card := by
    set v : ℝ := (P.card : ℝ)
    have hv0 : 0 ≤ v := Nat.cast_nonneg _
    have e1 : 48 * v * ((P.card / 1000 : ℕ) : ℝ) ≤ 48 * v * (v / 1000) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    norm_num at hv'
    nlinarith
  exact_mod_cast key

end

end ErdosBalogDistinctCircumradii
