import Conjectures.FullStarMatching.Cover
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Part sizes

Edge counts for a graph with a proper map into `Fin q`, in terms of the part sizes and the number
of missing pairs, together with the exact value of the Turán number as a real number.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The Turán density `1 - 1/q`. -/
noncomputable def lam (q : ℕ) : ℝ := 1 - 1 / q

theorem lam_le_one (q : ℕ) : lam q ≤ 1 := by
  rw [lam]; have : (0 : ℝ) ≤ 1 / q := by positivity
  linarith

/-- The Turán number at `q k + h` with `h < q`. -/
theorem turanNumber_real {q : ℕ} (hq : 1 ≤ q) (k h : ℕ) (hh : h < q) :
    (SimpleGraph.turanNumber (q * k + h) q : ℝ) =
      lam q * (q * k + h) ^ 2 / 2 - h * (q - h) / (2 * q) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  induction k with
  | zero =>
    rw [mul_zero, zero_add, SimpleGraph.turanNumber_eq, Nat.mod_eq_of_lt hh, Nat.sub_self, zero_mul,
      Nat.zero_div, zero_add, Nat.cast_choose_two, lam]
    field_simp
    push_cast
    ring
  | succ k ih =>
    rw [show q * (k + 1) + h = q * k + h + q by ring, SimpleGraph.turanNumber_add]
    push_cast
    rw [ih, Nat.cast_choose_two, Nat.cast_sub hq, lam]
    field_simp
    push_cast
    ring

theorem turanNumber_le_real {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (SimpleGraph.turanNumber m q : ℝ) ≤ lam q * m ^ 2 / 2 := by
  have h := turanNumber_real hq (m / q) (m % q) (Nat.mod_lt _ hq)
  rw [Nat.div_add_mod] at h
  have h2 : ((q * (m / q : ℕ) + (m % q : ℕ) : ℝ)) = m := by exact_mod_cast Nat.div_add_mod m q
  rw [h2] at h
  have h3 : ((m % q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt _ hq).le
  have : 0 ≤ ((m % q : ℕ) : ℝ) * (q - (m % q : ℕ)) / (2 * q) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  linarith

theorem le_turanNumber_real {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    lam q * m ^ 2 / 2 - q / 8 ≤ (SimpleGraph.turanNumber m q : ℝ) := by
  have h := turanNumber_real hq (m / q) (m % q) (Nat.mod_lt _ hq)
  rw [Nat.div_add_mod] at h
  have h2 : ((q * (m / q : ℕ) + (m % q : ℕ) : ℝ)) = m := by exact_mod_cast Nat.div_add_mod m q
  rw [h2] at h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have : ((m % q : ℕ) : ℝ) * (q - (m % q : ℕ)) / (2 * q) ≤ q / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((q : ℝ) - 2 * (m % q : ℕ))]
  linarith

variable {B : Type*} [Fintype B] {q : ℕ}

/-- The size of a part. -/
noncomputable def sz (c : B → Fin q) (j : Fin q) : ℕ := (univ.filter fun x => c x = j).card

theorem sum_sz (c : B → Fin q) : ∑ j, sz c j = Fintype.card B := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)]
  rfl

theorem sum_sz_sq (c : B → Fin q) :
    ∑ j, sz c j ^ 2 = ∑ x, ∑ y, if c x = c y then 1 else 0 := by
  have : ∀ x, (∑ y, if c x = c y then 1 else 0) = sz c (c x) := by
    intro x
    rw [sz, card_filter]
    exact sum_congr rfl fun y _ => by simp only [eq_comm]
  simp_rw [this]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := c) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (g := fun _ => sz c j) (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const,
    smul_eq_mul, pow_two]
  rfl

/-- The number of vertices in other parts not joined to `x`. -/
noncomputable def miss (G : SimpleGraph B) (c : B → Fin q) (x : B) : ℕ :=
  (univ.filter fun y => c x ≠ c y ∧ ¬ G.Adj x y).card

theorem dg_add_miss (G : SimpleGraph B) (c : B → Fin q) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    (x : B) : dg G x + miss G c x + sz c (c x) = Fintype.card B := by
  rw [dg, miss, sz, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
    ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun y _ => ?_
  have := hc x y
  by_cases h : G.Adj x y
  · have h' := this h
    simp [h, h', h'.symm]
  · by_cases h2 : c x = c y
    · simp [h, h2]
    · simp [h, h2, Ne.symm h2]

theorem two_mul_ne_label (G : SimpleGraph B) (c : B → Fin q) (hc : ∀ x y, G.Adj x y → c x ≠ c y) :
    2 * ne G + ∑ x, miss G c x + ∑ j, sz c j ^ 2 = Fintype.card B ^ 2 := by
  have h : ∑ x, (dg G x + miss G c x + sz c (c x)) = Fintype.card B ^ 2 := by
    simp_rw [dg_add_miss G c hc]
    simp [pow_two]
  rw [sum_add_distrib, sum_add_distrib, sum_dg] at h
  rw [← h, sum_sz_sq]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sz, card_filter]
  exact sum_congr rfl fun y _ => by simp only [eq_comm]

/-- The deviation of a part size from the mean. -/
noncomputable def dev (c : B → Fin q) (j : Fin q) : ℝ := sz c j - (Fintype.card B : ℝ) / q

theorem sum_dev (hq : 1 ≤ q) (c : B → Fin q) : ∑ j, dev c j = 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  simp only [dev, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hq0, sub_eq_zero]
  exact_mod_cast sum_sz c

theorem sum_sz_sq_real (hq : 1 ≤ q) (c : B → Fin q) :
    ∑ j, (sz c j : ℝ) ^ 2 = (Fintype.card B : ℝ) ^ 2 / q + ∑ j, dev c j ^ 2 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h1 : ∀ j, (sz c j : ℝ) ^ 2 = ((Fintype.card B : ℝ) / q) ^ 2 +
      2 * ((Fintype.card B : ℝ) / q) * dev c j + dev c j ^ 2 := by
    intro j; rw [dev]; ring
  simp_rw [h1]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_dev hq]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The defect of a labelled graph from `lam q * m ^ 2 / 2`. -/
theorem defect_eq (hq : 1 ≤ q) (G : SimpleGraph B) (c : B → Fin q)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) :
    lam q * (Fintype.card B : ℝ) ^ 2 / 2 - ne G =
      (∑ x, (miss G c x : ℝ)) / 2 + (∑ j, dev c j ^ 2) / 2 := by
  have h : (2 * ne G + ∑ x, (miss G c x : ℝ) + ∑ j, (sz c j : ℝ) ^ 2 : ℝ) = (Fintype.card B : ℝ) ^ 2 := by
    exact_mod_cast two_mul_ne_label G c hc
  rw [sum_sz_sq_real hq] at h
  rw [lam]
  have : (1 - 1 / (q : ℝ)) * (Fintype.card B : ℝ) ^ 2 = (Fintype.card B : ℝ) ^ 2 -
    (Fintype.card B : ℝ) ^ 2 / q := by ring
  rw [this]
  linarith

theorem adj_of_miss_eq_zero {G : SimpleGraph B} {c : B → Fin q} {x y : B} (h : miss G c x = 0)
    (hxy : c x ≠ c y) : G.Adj x y := by
  by_contra hno
  rw [miss, card_eq_zero] at h
  exact notMem_empty y (h ▸ mem_filter.2 ⟨mem_univ _, hxy, hno⟩)

/-- Representatives of large pieces of parts can be chosen pairwise adjacent. -/
theorem greedy {G : SimpleGraph B} {c : B → Fin q} {R : ℝ} (hR : 0 ≤ R)
    [Nonempty B] (hm : ∀ x, (miss G c x : ℝ) ≤ R) (Z : Fin q → Finset B) (J : Finset (Fin q))
    (hZ : ∀ j ∈ J, ∀ x ∈ Z j, c x = j) (hc : ∀ j ∈ J, ((q : ℝ) - 1) * R < (Z j).card) :
    ∃ y : Fin q → B, ∀ j ∈ J, y j ∈ Z j ∧ ∀ i ∈ J, i ≠ j → G.Adj (y i) (y j) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary B, by simp⟩
  | insert j J hj ih =>
    obtain ⟨y, hy⟩ := ih (fun i hi => hZ i (mem_insert_of_mem hi))
      (fun i hi => hc i (mem_insert_of_mem hi))
    let Bad : Finset B := J.biUnion fun i => univ.filter fun x => c (y i) ≠ c x ∧ ¬ G.Adj (y i) x
    have hJ : J.card + 1 ≤ q := by
      rw [← card_insert_of_notMem hj]; simpa using card_le_univ (insert j J)
    have hbad : (Bad.card : ℝ) ≤ ((q : ℝ) - 1) * R := by
      calc (Bad.card : ℝ) ≤ ∑ i ∈ J, (miss G c (y i) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _i ∈ J, R := sum_le_sum fun i _ => hm _
        _ = J.card * R := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hR
          have : (J.card : ℝ) + 1 ≤ q := by exact_mod_cast hJ
          linarith
    have hlt : Bad.card < (Z j).card := by
      exact_mod_cast hbad.trans_lt (hc j (mem_insert_self _ _))
    obtain ⟨x, hx, hxB⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hadj : ∀ i ∈ J, G.Adj (y i) x := by
      intro i hi
      by_contra hno
      refine hxB (mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, ?_, hno⟩⟩)
      rw [hZ i (mem_insert_of_mem hi) _ (hy i hi).1, hZ j (mem_insert_self _ _) _ hx]
      rintro rfl; exact hj hi
    refine ⟨Function.update y j x, fun i hi => ?_⟩
    have hne : ∀ k ∈ J, k ≠ j := fun k hk h => hj (h ▸ hk)
    rcases mem_insert.1 hi with rfl | hi'
    · refine ⟨by simpa using hx, fun k hk hki => ?_⟩
      rcases mem_insert.1 hk with rfl | hk'
      · exact absurd rfl hki
      · simpa [Function.update_of_ne hki] using hadj k hk'
    · rw [Function.update_of_ne (hne i hi')]
      refine ⟨(hy i hi').1, fun k hk hki => ?_⟩
      rcases mem_insert.1 hk with rfl | hk'
      · simpa using (hadj i hi').symm
      · rw [Function.update_of_ne (hne k hk')]
        exact (hy i hi').2 k hk' hki

end FullStarMatching
