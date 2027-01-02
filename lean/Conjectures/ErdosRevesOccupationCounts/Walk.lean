import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

/-! # The simple random walk on the line, its local times and the counts `f_r(n)`

A path is a sequence of signs `ω : ℕ → Bool` (`true` is a step `+1`). The position is
`S_n = ξ_0 + ⋯ + ξ_{n-1}`, so `S_0 = 0`. Visits are counted at the times `0, 1, …, n`, as in
Erdős and Révész (1987), p. 59:

* `L ω n x = #{0 ≤ t ≤ n : S_t = x}`,
* `f ω r n = #{x ∈ ℤ : L ω n x = r}` (a `Set.ncard`; for `r ≥ 1` this set is finite).

This file proves the deterministic facts used in the written note: the range bound, parity,
conservation of visits `∑ r f_r(n) = n + 1`, the fact that no site is visited `n + 1` times once
`n ≥ 1`, the bound on the least populated level below a cap (REVIEW, "A limit on the size of the
cap"), the worked example of the README, and the change of visit convention (PROOF §11,
CRITERION §1). -/

open Finset

namespace ErdosRevesOccupationCounts

/-- A path: the sequence of signs, `true` meaning a step `+1`. -/
abbrev Steps := ℕ → Bool

/-- The increment `±1` of a sign. -/
def step (b : Bool) : ℤ := if b then 1 else -1

/-- The position `S_n` after `n` steps, with `S_0 = 0`. -/
def S (ω : Steps) (n : ℕ) : ℤ := ∑ i ∈ range n, step (ω i)

/-- The local time `L_n(x) = #{0 ≤ t ≤ n : S_t = x}`. -/
def L (ω : Steps) (n : ℕ) (x : ℤ) : ℕ := ((range (n + 1)).filter fun t => S ω t = x).card

/-- `f_r(n) = #{x ∈ ℤ : L_n(x) = r}`, the number of sites visited exactly `r` times. -/
noncomputable def f (ω : Steps) (r n : ℕ) : ℕ := {x : ℤ | L ω n x = r}.ncard

/-- The sites `[-n, n]` that the walk can reach by time `n`. -/
def sites (n : ℕ) : Finset ℤ := Icc (-(n : ℤ)) n

@[simp] lemma S_zero (ω : Steps) : S ω 0 = 0 := by simp [S]

lemma S_succ (ω : Steps) (n : ℕ) : S ω (n + 1) = S ω n + step (ω n) := by
  simp [S, sum_range_succ]

lemma step_eq (b : Bool) : step b = 1 ∨ step b = -1 := by cases b <;> simp [step]

lemma S_succ_cases (ω : Steps) (n : ℕ) : S ω (n + 1) = S ω n + 1 ∨ S ω (n + 1) = S ω n - 1 := by
  rcases step_eq (ω n) with h | h <;> simp [S_succ, h, sub_eq_add_neg]

lemma abs_S_le (ω : Steps) (n : ℕ) : |S ω n| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases S_succ_cases ω n with h | h <;> rw [h] <;> push_cast <;> rw [abs_le] at ih ⊢ <;>
      constructor <;> linarith [ih.1, ih.2]

lemma S_mem_sites (ω : Steps) {t n : ℕ} (h : t ≤ n) : S ω t ∈ sites n := by
  have := abs_S_le ω t
  rw [abs_le] at this
  simp only [sites, mem_Icc]
  constructor <;> omega

/-- The position has the parity of the time. -/
lemma S_parity (ω : Steps) (n : ℕ) : (S ω n - n) % 2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rcases S_succ_cases ω n with h | h <;> rw [h] <;> push_cast <;> omega

/-- Positions and local times depend only on the signs used. -/
lemma S_congr {ω ω' : Steps} {n : ℕ} (h : ∀ i < n, ω i = ω' i) : S ω n = S ω' n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

lemma L_congr {ω ω' : Steps} {n : ℕ} (h : ∀ i < n, ω i = ω' i) (x : ℤ) : L ω n x = L ω' n x := by
  unfold L
  congr 1
  refine filter_congr fun t ht => ?_
  rw [S_congr fun i hi => h i (by simp at ht; omega)]

lemma f_congr {ω ω' : Steps} {n : ℕ} (h : ∀ i < n, ω i = ω' i) (r : ℕ) : f ω r n = f ω' r n := by
  simp only [f, L_congr h]

lemma L_eq_zero_of_not_mem (ω : Steps) {n : ℕ} {x : ℤ} (hx : x ∉ sites n) : L ω n x = 0 := by
  rw [L, card_eq_zero, filter_eq_empty_iff]
  intro t ht h
  exact hx (h ▸ S_mem_sites ω (by simp at ht; omega))

/-- The set of sites with exactly `r ≥ 1` visits is the displayed finite filter. -/
lemma setOf_L_eq (ω : Steps) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    {x : ℤ | L ω n x = r} = ((sites n).filter fun x => L ω n x = r : Finset ℤ) := by
  ext x
  rw [coe_filter]
  change L ω n x = r ↔ x ∈ sites n ∧ L ω n x = r
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_contra hx
  have := L_eq_zero_of_not_mem ω hx
  omega

lemma f_eq_card (ω : Steps) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    f ω r n = ((sites n).filter fun x => L ω n x = r).card := by
  rw [f, setOf_L_eq ω hr, Set.ncard_coe_finset]

lemma sum_L (ω : Steps) (n : ℕ) : ∑ x ∈ sites n, L ω n x = n + 1 := by
  unfold L
  rw [← card_eq_sum_card_fiberwise (fun t ht => S_mem_sites ω (by simp at ht; omega))]
  simp

/-- Two visits to the same site are at times of equal parity, so `L_n(x) ≤ ⌊n/2⌋ + 1`. -/
lemma L_le (ω : Steps) (n : ℕ) (x : ℤ) : L ω n x ≤ n / 2 + 1 := by
  unfold L
  have hinj : Set.InjOn (fun t => t / 2) ((range (n + 1)).filter fun t => S ω t = x : Finset ℕ) := by
    intro a ha b hb hab
    rw [coe_filter] at ha hb
    obtain ⟨-, ha2⟩ := ha
    obtain ⟨-, hb2⟩ := hb
    have h1 := S_parity ω a
    have h2 := S_parity ω b
    rw [ha2] at h1
    rw [hb2] at h2
    simp only at hab
    omega
  calc _ ≤ (range (n / 2 + 1)).card := card_le_card_of_injOn _ (fun t ht => by
          rw [coe_filter] at ht
          obtain ⟨ht1, -⟩ := ht
          have := mem_range.1 ht1
          simp only [coe_range, Set.mem_Iio]; omega) hinj
    _ = n / 2 + 1 := card_range _

lemma L_le_self (ω : Steps) (n : ℕ) (x : ℤ) : L ω n x ≤ n + 1 :=
  (L_le ω n x).trans (by omega)

/-- No level above `n + 1` is populated. -/
lemma f_eq_zero_of_lt (ω : Steps) {r n : ℕ} (h : n + 1 < r) : f ω r n = 0 := by
  rw [f_eq_card ω (by omega), card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  have := L_le_self ω n x
  omega

/-- For `n ≥ 1` no site has `n + 1` visits (CRITERION §5, REVIEW). -/
lemma f_succ_eq_zero (ω : Steps) {n : ℕ} (hn : 1 ≤ n) : f ω (n + 1) n = 0 := by
  rw [f_eq_card ω (by omega), card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  have := L_le ω n x
  omega

/-- **Conservation of visits**: `∑_{r ≥ 1} r f_r(n) = n + 1` (the sum is finite, `r ≤ n + 1`). -/
theorem sum_mul_f (ω : Steps) (n : ℕ) : ∑ r ∈ Icc 1 (n + 1), r * f ω r n = n + 1 := by
  conv_rhs => rw [← sum_L ω n]
  have hmap : ∀ x ∈ (sites n).filter (fun x => L ω n x ≠ 0), L ω n x ∈ Icc 1 (n + 1) := by
    intro x hx
    simp only [mem_filter] at hx
    simp only [mem_Icc]
    exact ⟨Nat.pos_of_ne_zero hx.2, L_le_self ω n x⟩
  rw [(sum_filter_ne_zero (sites n)).symm, ← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun r hr => ?_
  simp only [mem_Icc] at hr
  have hf : (sites n).filter (fun x => L ω n x ≠ 0 ∧ L ω n x = r) =
      (sites n).filter (fun x => L ω n x = r) :=
    filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [f_eq_card ω hr.1, filter_filter, hf, mul_comm,
    sum_const_nat (fun x hx => (mem_filter.1 hx).2)]

/-- The partial sums of `r f_r(n)` are at most `n + 1`. -/
lemma sum_mul_f_le (ω : Steps) (n R : ℕ) : ∑ r ∈ Icc 1 R, r * f ω r n ≤ n + 1 := by
  calc ∑ r ∈ Icc 1 R, r * f ω r n = ∑ r ∈ Icc 1 (min R (n + 1)), r * f ω r n := by
        refine (sum_subset (Icc_subset_Icc le_rfl (min_le_left _ _)) fun r hr hr' => ?_).symm
        simp only [mem_Icc] at hr hr'
        rw [f_eq_zero_of_lt ω (by omega), mul_zero]
    _ ≤ ∑ r ∈ Icc 1 (n + 1), r * f ω r n :=
        sum_le_sum_of_subset (Icc_subset_Icc le_rfl (min_le_right _ _))
    _ = n + 1 := sum_mul_f ω n

lemma sum_Icc_id_mul_two (R : ℕ) : (∑ k ∈ Icc 1 R, k) * 2 = R * (R + 1) := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_Icc_succ_top (by omega), add_mul, ih]; ring

/-- **A limit on the size of the cap** (REVIEW): some level `1 ≤ r ≤ R` has
`f_r(n) ≤ 2(n+1)/(R(R+1))`, i.e. `f_r(n) · R(R+1) ≤ 2(n+1)`. -/
theorem exists_small_level (ω : Steps) (n : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ∃ r ∈ Icc 1 R, f ω r n * (R * (R + 1)) ≤ 2 * (n + 1) := by
  obtain ⟨r, hr, hmin⟩ := exists_min_image (Icc 1 R) (fun r => f ω r n) ⟨1, by simp [hR]⟩
  refine ⟨r, hr, ?_⟩
  have h1 : ∑ k ∈ Icc 1 R, k * f ω r n ≤ n + 1 :=
    (sum_le_sum fun k hk => Nat.mul_le_mul_left k (hmin k hk)).trans (sum_mul_f_le ω n R)
  rw [← sum_mul] at h1
  have h2 := sum_Icc_id_mul_two R
  calc f ω r n * (R * (R + 1)) = (∑ k ∈ Icc 1 R, k) * f ω r n * 2 := by rw [← h2]; ring
    _ ≤ (n + 1) * 2 := Nat.mul_le_mul_right 2 h1
    _ = 2 * (n + 1) := by ring

/-! ## The worked example of the README -/

/-- Steps `+, +, -, +, +, …`: positions `0, 1, 2, 1, 2, …`. -/
def examplePath : Steps := fun i => decide (i ≠ 2)

lemma examplePath_S : (S examplePath 0, S examplePath 1, S examplePath 2, S examplePath 3,
    S examplePath 4) = (0, 1, 2, 1, 2) := by decide

/-- Along `0, 1, 2, 1, 2`: `f_1(2) = 3`, `f_2(2) = 0`, `f_1(4) = 1`, `f_2(4) = 2`. -/
theorem readme_example :
    f examplePath 1 2 = 3 ∧ f examplePath 2 2 = 0 ∧ f examplePath 1 4 = 1 ∧
      f examplePath 2 4 = 2 := by
  simp only [f_eq_card examplePath (by norm_num : 1 ≤ 1), f_eq_card examplePath (by norm_num : 1 ≤ 2)]
  decide

/-! ## Changing the visit convention -/

/-- The walk restarted after its first step: `S'_t = S_{t+1} - S_1`. -/
def shift (ω : Steps) : Steps := fun i => ω (i + 1)

lemma S_shift (ω : Steps) (t : ℕ) : S (shift ω) t = S ω (t + 1) - S ω 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [S_succ, ih, S_succ ω (t + 1)]; simp [shift]; ring

/-- Visits at the times `1, …, n` of the original walk are the visits at the times `0, …, n-1` of the
walk `S_{t+1} - S_1`, translated by `S_1` (PROOF §11, CRITERION §1). -/
lemma card_visits_from_one (ω : Steps) {n : ℕ} (hn : 1 ≤ n) (x : ℤ) :
    ((Icc 1 n).filter fun t => S ω t = x).card = L (shift ω) (n - 1) (x - S ω 1) := by
  unfold L
  refine (card_bij (fun t _ => t + 1) (fun t ht => ?_) (fun a _ b _ h => by omega)
    (fun t ht => ⟨t - 1, ?_, ?_⟩)).symm
  · simp only [mem_filter, mem_range, S_shift] at ht
    simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, by linarith [ht.2]⟩
  · simp only [mem_filter, mem_Icc] at ht
    simp only [mem_filter, mem_range, S_shift, Nat.sub_add_cancel ht.1.1]
    exact ⟨by omega, by rw [ht.2]⟩
  · simp only [mem_filter, mem_Icc] at ht; omega

/-- Hence the number of sites visited exactly `r` times during the times `1, …, n` equals
`f_r(n-1)` for the restarted walk. -/
theorem count_from_one (ω : Steps) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    {x : ℤ | ((Icc 1 n).filter fun t => S ω t = x).card = r}.ncard = f (shift ω) r (n - 1) := by
  rw [f]
  simp_rw [card_visits_from_one ω hn]
  refine Set.ncard_congr (fun x _ => x - S ω 1) (fun x hx => hx) (fun a b _ _ h => by simpa using h)
    fun y hy => ⟨y + S ω 1, by simpa using hy, by ring⟩

end ErdosRevesOccupationCounts
