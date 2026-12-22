import Mathlib.Tactic

/-!
# Erdős 301 density: Bonferroni inequalities for elementary symmetric sums
-/

namespace Erdos301Density

open Finset

/-- Elementary symmetric sum `e_k(x_q : q ∈ s)`. -/
noncomputable def esym (s : Finset ℕ) (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ K ∈ s.powersetCard k, ∏ q ∈ K, x q

/-- Truncated alternating sum `∑_{k ≤ r} (-1)^k e_k`. -/
noncomputable def bon (s : Finset ℕ) (r : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), (-1) ^ k * esym s k x

theorem esym_zero (s : Finset ℕ) (x : ℕ → ℝ) : esym s 0 x = 1 := by
  simp [esym]

theorem esym_empty_succ (k : ℕ) (x : ℕ → ℝ) : esym ∅ (k + 1) x = 0 := by
  unfold esym
  rw [Finset.powersetCard_eq_empty.2 (by simp)]
  simp

theorem esym_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) (k : ℕ) (x : ℕ → ℝ) :
    esym (insert a s) (k + 1) x = esym s (k + 1) x + x a * esym s k x := by
  unfold esym
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro K hK
      have : a ∉ K := fun h => ha (Finset.mem_powersetCard.1 hK |>.1 h)
      rw [Finset.prod_insert this]
    · intro K hK L hL hKL
      have hK' : a ∉ K := fun h => ha (Finset.mem_powersetCard.1 hK |>.1 h)
      have hL' : a ∉ L := fun h => ha (Finset.mem_powersetCard.1 hL |>.1 h)
      rw [← Finset.erase_insert hK', hKL, Finset.erase_insert hL']
  · rw [Finset.disjoint_left]
    intro K hK hK'
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.1 hK'
    exact ha ((Finset.mem_powersetCard.1 hK).1 (Finset.mem_insert_self a L))

theorem bon_zero (s : Finset ℕ) (x : ℕ → ℝ) : bon s 0 x = 1 := by
  simp [bon, esym_zero]

theorem bon_empty (r : ℕ) (x : ℕ → ℝ) : bon ∅ r x = 1 := by
  unfold bon
  rw [Finset.sum_range_succ']
  simp [esym_empty_succ, esym_zero]

theorem bon_insert {a : ℕ} {s : Finset ℕ} (ha : a ∉ s) (r : ℕ) (x : ℕ → ℝ) :
    bon (insert a s) (r + 1) x = bon s (r + 1) x - x a * bon s r x := by
  unfold bon
  rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ (r + 1)]
  simp only [esym_insert ha, esym_zero, pow_zero, one_mul]
  rw [Finset.mul_sum]
  have : ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ (k + 1) * (esym s (k + 1) x + x a * esym s k x) =
      ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ (k + 1) * esym s (k + 1) x -
        ∑ k ∈ Finset.range (r + 1), x a * ((-1) ^ k * esym s k x) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [this]
  ring

theorem prod_one_sub_mem {s : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ q ∈ s, 0 ≤ x q ∧ x q ≤ 1) :
    0 ≤ ∏ q ∈ s, (1 - x q) ∧ ∏ q ∈ s, (1 - x q) ≤ 1 := by
  constructor
  · apply Finset.prod_nonneg; intro q hq; linarith [(hx q hq).2]
  · apply Finset.prod_le_one₀
    · intro q hq; linarith [(hx q hq).2]
    · intro q hq; linarith [(hx q hq).1]

theorem esym_nonneg (s : Finset ℕ) (k : ℕ) {x : ℕ → ℝ} (hx : ∀ q ∈ s, 0 ≤ x q) :
    0 ≤ esym s k x := by
  apply Finset.sum_nonneg
  intro K hK
  apply Finset.prod_nonneg
  intro q hq
  exact hx q ((Finset.mem_powersetCard.1 hK).1 hq)

/-- Bonferroni inequalities. -/
theorem bonferroni (s : Finset ℕ) {x : ℕ → ℝ} (hx : ∀ q ∈ s, 0 ≤ x q ∧ x q ≤ 1) (r : ℕ) :
    0 ≤ (-1) ^ r * (bon s r x - ∏ q ∈ s, (1 - x q)) ∧
      (-1) ^ r * (bon s r x - ∏ q ∈ s, (1 - x q)) ≤ esym s (r + 1) x := by
  induction s using Finset.induction_on generalizing r with
  | empty => simp [bon_empty, esym_empty_succ]
  | insert a s ha ih =>
    have hx' : ∀ q ∈ s, 0 ≤ x q ∧ x q ≤ 1 := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hxa := hx a (Finset.mem_insert_self a s)
    have hprod := prod_one_sub_mem hx'
    rw [Finset.prod_insert ha]
    rcases r with _ | r
    · have h0 := ih hx' 0
      simp only [pow_zero, one_mul, bon_zero] at h0 ⊢
      rw [show (0 + 1 : ℕ) = 0 + 1 from rfl, esym_insert ha 0, esym_zero]
      constructor
      · nlinarith
      · nlinarith
    · have h1 := ih hx' (r + 1)
      have h2 := ih hx' r
      rw [bon_insert ha, esym_insert ha (r + 1)]
      have e : (-1 : ℝ) ^ (r + 1) * (bon s (r + 1) x - x a * bon s r x -
          (1 - x a) * ∏ q ∈ s, (1 - x q)) =
          (-1) ^ (r + 1) * (bon s (r + 1) x - ∏ q ∈ s, (1 - x q)) +
            x a * ((-1) ^ r * (bon s r x - ∏ q ∈ s, (1 - x q))) := by ring
      rw [e]
      constructor
      · nlinarith [h1.1, h2.1, hxa.1]
      · nlinarith [h1.2, h2.2, hxa.1, h2.1]

theorem pow_add_ge {S y : ℝ} (hS : 0 ≤ S) (hy : 0 ≤ y) (k : ℕ) :
    S ^ (k + 1) + (k + 1) * y * S ^ k ≤ (S + y) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (S + y)]
    have h1 : 0 ≤ S ^ k := pow_nonneg hS k
    have h2 : 0 ≤ S + y := by linarith
    have h3 := mul_le_mul_of_nonneg_right ih h2
    have h4 : 0 ≤ (k + 1) * y * y * S ^ k := by positivity
    have e1 : S ^ (k + 1 + 1) = S ^ k * S * S := by ring
    have e2 : S ^ (k + 1) = S ^ k * S := by ring
    push_cast
    rw [e1, e2]
    rw [e2] at h3
    nlinarith

/-- `e_k ≤ (∑ x)^k / k!`. -/
theorem esym_le (s : Finset ℕ) {x : ℕ → ℝ} (hx : ∀ q ∈ s, 0 ≤ x q) (k : ℕ) :
    esym s k x ≤ (∑ q ∈ s, x q) ^ k / k.factorial := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | k
    · simp [esym_zero]
    · simp [esym_empty_succ]
  | insert a s ha ih =>
    have hx' : ∀ q ∈ s, 0 ≤ x q := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hxa := hx a (Finset.mem_insert_self a s)
    rcases k with _ | k
    · simp [esym_zero]
    · rw [esym_insert ha, Finset.sum_insert ha]
      have h1 := ih hx' (k + 1)
      have h2 := ih hx' k
      set S := ∑ q ∈ s, x q
      have hS : 0 ≤ S := Finset.sum_nonneg hx'
      have h3 := pow_add_ge hS hxa k
      have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have hf' : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hf', add_comm (x a) S]
      have : esym s (k + 1) x + x a * esym s k x ≤
          S ^ (k + 1) / ((k + 1) * k.factorial) + x a * (S ^ k / k.factorial) := by
        rw [← hf']; gcongr
      calc esym s (k + 1) x + x a * esym s k x
          ≤ S ^ (k + 1) / ((k + 1) * k.factorial) + x a * (S ^ k / k.factorial) := this
        _ = (S ^ (k + 1) + (k + 1) * x a * S ^ k) / ((k + 1) * k.factorial) := by
            field_simp
        _ ≤ (S + x a) ^ (k + 1) / ((k + 1) * k.factorial) := by gcongr

/-- `∑_{K ⊆ s, |K| ≤ r} (-1)^{|K|} ∏_K x = bon s r x`. -/
theorem sum_powerset_le_eq_bon (s : Finset ℕ) (r : ℕ) (x : ℕ → ℝ) :
    ∑ K ∈ s.powerset.filter (fun K => K.card ≤ r), (-1 : ℝ) ^ K.card * ∏ q ∈ K, x q =
      bon s r x := by
  unfold bon esym
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (r + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_congr
    · ext K
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.mem_range] at hk ⊢
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · intro K hK
      rw [(Finset.mem_powersetCard.1 hK).2]
  · intro K hK
    simp only [Finset.mem_filter] at hK
    exact Finset.mem_range.2 (by omega)

/-- The number of subsets of size at most `r`. -/
theorem card_powerset_le (s : Finset ℕ) (r : ℕ) :
    (s.powerset.filter (fun K => K.card ≤ r)).card ≤ (s.card + 1) ^ r := by
  have h1 : (s.powerset.filter (fun K => K.card ≤ r)).card =
      ∑ k ∈ Finset.range (r + 1), s.card.choose k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (r + 1))]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.card_powersetCard]
      congr 1
      ext K
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.mem_range] at hk ⊢
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
    · intro K hK
      have := (Finset.mem_filter.1 (Finset.mem_coe.1 hK)).2
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
  rw [h1, add_pow]
  apply Finset.sum_le_sum
  intro k hk
  simp only [one_pow, mul_one]
  push_cast
  calc s.card.choose k ≤ s.card ^ k := Nat.choose_le_pow _ _
    _ ≤ s.card ^ k * r.choose k :=
        Nat.le_mul_of_pos_right _ (Nat.choose_pos (by simp at hk; omega))

/-- Alternating binomial sums: `∑_{k ≤ r} (-1)^k C(m,k)` for even `r`. -/
theorem alt_choose_ge (m r : ℕ) (hr : Even r) :
    (if m = 0 then (1 : ℝ) else 0) ≤ ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * m.choose k ∧
      0 ≤ ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * m.choose k := by
  rcases m with _ | m
  · have : ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (0 : ℕ).choose k = 1 := by
      rw [Finset.sum_range_succ']
      simp
    rw [this]; simp
  · have h := Int.alternating_sum_range_choose_eq_choose (n := m) (m := r)
    have h' : ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (m + 1).choose k =
        (-1) ^ r * m.choose r := by exact_mod_cast h
    rw [h', hr.neg_one_pow, one_mul]
    simp only [Nat.add_one_ne_zero, ite_false]
    exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

end Erdos301Density
