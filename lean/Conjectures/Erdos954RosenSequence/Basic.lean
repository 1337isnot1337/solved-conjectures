import Conjectures.Erdos954RosenSequence.Digits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Rosen's greedy sequence

The sequence is defined by its greedy rule, in the form used by the Formal Conjectures statement
of Erdős problem 954. This file proves that the rule determines it, that it increases strictly,
and the two facts that everything else uses: the pair count is at least its argument, with
equality at every term.
-/

namespace Erdos954RosenSequence

open Finset

/-- The number of pairs `(i, j)` with `0 ≤ i ≤ j ≤ m`, `1 ≤ j` and `a i + a j ≤ n`. -/
def pairCount (a : ℕ → ℕ) (m n : ℕ) : ℕ :=
  #{p ∈ range (m + 1) ×ˢ range (m + 1) | p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n}

/-- Stage `k` of the construction: `rosenAux k i` is the `i`-th term for `i ≤ k + 1`. Stage `0`
holds the terms `0` and `1`. Stage `k + 1` appends the least `n` for which fewer than `n` pairs of
the terms so far have sum at most `n`. -/
noncomputable def rosenAux : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 0 then 0 else 1
  | k + 1 => fun i =>
      if i = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} else rosenAux k i

/-- Rosen's sequence `0, 1, 3, 5, 9, 13, 17, 24, …`. -/
noncomputable def rosen (k : ℕ) : ℕ := rosenAux k k

/-- `R n` is the number of pairs `0 ≤ i ≤ j`, `1 ≤ j`, in the whole sequence with
`rosen i + rosen j ≤ n`. -/
noncomputable def R (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ n}.ncard

/-- The greedy rule. -/
def IsGreedy (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ k, 1 ≤ k → IsLeast {n : ℕ | pairCount a k n < n} (a (k + 1))

theorem pairCount_congr {a b : ℕ → ℕ} {m : ℕ} (h : ∀ i ≤ m, a i = b i) (n : ℕ) :
    pairCount a m n = pairCount b m n := by
  unfold pairCount
  congr 1
  refine filter_congr fun p hp => ?_
  simp only [mem_product, mem_range] at hp
  rw [h p.1 (by omega), h p.2 (by omega)]

theorem pairCount_le (a : ℕ → ℕ) (m n : ℕ) : pairCount a m n ≤ (m + 1) * (m + 1) :=
  (card_filter_le _ _).trans (by simp)

theorem rosenAux_eq {i k : ℕ} (h : i ≤ k + 1) : rosenAux k i = rosen i := by
  induction k with
  | zero =>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · simp [rosen, rosenAux]
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 2) with h' | h'
    · rw [← ih (by omega), rosenAux]
      exact ite_eq_right (by omega)
    · obtain rfl : i = k + 2 := by omega
      simp [rosen, rosenAux]

/-- The sequence obeys the greedy rule. -/
theorem rosen_isGreedy : IsGreedy rosen := by
  refine ⟨rfl, by simp [rosen, rosenAux], fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have e : rosen (k + 1 + 1) = sInf {n : ℕ | pairCount rosen (k + 1) n < n} := by
    rw [← rosenAux_eq (k := k + 1) le_rfl, rosenAux]
    refine (ite_eq_left rfl).trans ?_
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    rw [pairCount_congr (b := rosen) (fun i hi => rosenAux_eq hi)]
  have ne : {n : ℕ | pairCount rosen (k + 1) n < n}.Nonempty :=
    ⟨(k + 1 + 1) * (k + 1 + 1) + 1, Nat.lt_succ_of_le (pairCount_le _ _ _)⟩
  rw [e]
  exact ⟨Nat.sInf_mem ne, fun n hn => Nat.sInf_le hn⟩

/-- The greedy rule has no other solution. -/
theorem IsGreedy.eq_rosen {a : ℕ → ℕ} (h : IsGreedy a) : a = rosen := by
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    obtain rfl | rfl | ⟨k, rfl⟩ : i = 0 ∨ i = 1 ∨ ∃ k, i = k + 1 + 1 := by
      rcases i with _ | _ | k
      · simp
      · simp
      · exact Or.inr (Or.inr ⟨k, rfl⟩)
    · exact h.1
    · exact h.2.1.trans rosen_isGreedy.2.1.symm
    · refine (h.2.2 (k + 1) (by omega)).unique ?_
      have := rosen_isGreedy.2.2 (k + 1) (by omega)
      simp only [pairCount_congr (a := a) (b := rosen) (m := k + 1) fun i hi => ih i (by omega)]
      exact this

theorem rosen_zero : rosen 0 = 0 := rosen_isGreedy.1

theorem rosen_one : rosen 1 = 1 := rosen_isGreedy.2.1

/-! ### The pair count of a finite set of terms -/

theorem pairCount_succ (a : ℕ → ℕ) (m n : ℕ) : pairCount a (m + 1) n =
    pairCount a m n + #{i ∈ range (m + 2) | a i + a (m + 1) ≤ n} := by
  have e : ({p ∈ range (m + 1 + 1) ×ˢ range (m + 1 + 1) |
      p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n} : Finset (ℕ × ℕ)) =
      {p ∈ range (m + 1) ×ˢ range (m + 1) | p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n} ∪
        ({i ∈ range (m + 2) | a i + a (m + 1) ≤ n} : Finset ℕ).image fun i => (i, m + 1) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_range, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      rcases Nat.lt_or_ge j (m + 1) with h | h
      · exact Or.inl ⟨⟨by omega, h⟩, h3, h4, h5⟩
      · obtain rfl : j = m + 1 := by omega
        exact Or.inr ⟨i, ⟨h1, h5⟩, rfl, rfl⟩
    · rintro (⟨⟨h1, h2⟩, h3, h4, h5⟩ | ⟨i, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, h3, h4, h5⟩
      · exact ⟨⟨h1, by omega⟩, by omega, by omega, h2⟩
  unfold pairCount
  rw [e, card_union_of_disjoint, card_image_of_injective _ (Prod.mk_left_injective _)]
  rw [disjoint_left]
  rintro ⟨i, j⟩ h1 h2
  simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq] at h1 h2
  obtain ⟨_, _, _, rfl⟩ := h2
  omega

theorem cnt2_insert {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) (n : ℕ) :
    cnt2 (insert x S) n = cnt2 S n + 2 * #{y ∈ S | y + x ≤ n} +
      2 * (if 2 * x ≤ n then 1 else 0) + 2 * (if x ≤ n then 1 else 0) := by
  simp only [cnt2, card_filter, sum_product, sum_insert hx, sum_add_distrib]
  have : ∀ y, (x + y ≤ n) = (y + x ≤ n) := fun y => by rw [add_comm]
  simp only [this, ← two_mul]
  ring

theorem two_mul_pairCount {a : ℕ → ℕ} (h0 : a 0 = 0) {m : ℕ}
    (ha : Set.InjOn a (Set.Icc 0 m)) (n : ℕ) :
    2 * pairCount a m n = cnt2 ((Icc 1 m).image a) n := by
  induction m with
  | zero => simp [pairCount, cnt2]
  | succ m ih =>
    have hs : Set.InjOn a (Set.Icc 1 m) := ha.mono (Set.Icc_subset_Icc (by omega) (by omega))
    have hx : a (m + 1) ∉ (Icc 1 m).image a := by
      simp only [mem_image, mem_Icc, not_exists, not_and]
      intro i hi e
      have := ha ⟨Nat.zero_le i, by omega⟩ ⟨Nat.zero_le (m + 1), le_rfl⟩ e
      omega
    have hI : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [hI, image_insert, cnt2_insert hx,
      ← ih (ha.mono (Set.Icc_subset_Icc le_rfl (by omega))), pairCount_succ]
    have e : #{i ∈ range (m + 2) | a i + a (m + 1) ≤ n} =
        #{y ∈ (Icc 1 m).image a | y + a (m + 1) ≤ n} +
          (if 2 * a (m + 1) ≤ n then 1 else 0) + (if a (m + 1) ≤ n then 1 else 0) := by
      simp only [card_filter]
      rw [sum_range_succ, sum_range_succ', sum_image (by simpa using hs), h0, zero_add, ← two_mul]
      have : ∑ i ∈ Icc 1 m, (if a i + a (m + 1) ≤ n then 1 else 0) =
          ∑ i ∈ range m, if a (i + 1) + a (m + 1) ≤ n then 1 else 0 := by
        rw [range_eq_Ico, sum_Ico_add' (fun i => if a i + a (m + 1) ≤ n then 1 else 0) 0 m 1]
        rfl
      rw [this]; ring
    rw [e]; ring

/-! ### Growth of the sequence -/

theorem pairCount_mono (a : ℕ → ℕ) (m : ℕ) {n n' : ℕ} (h : n ≤ n') :
    pairCount a m n ≤ pairCount a m n' :=
  card_le_card (monotone_filter_right _ fun _ _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans h⟩)

theorem le_pairCount_of_lt {k n : ℕ} (hk : 1 ≤ k) (h : n < rosen (k + 1)) :
    n ≤ pairCount rosen k n := by
  by_contra h'
  exact absurd ((rosen_isGreedy.2.2 k hk).2 (not_le.mp h')) (by omega)

theorem le_pairCount {k : ℕ} (hk : 1 ≤ k) : ∀ n ≤ rosen k, n ≤ pairCount rosen k n := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro n hn
    rw [rosen_one] at hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact Nat.zero_le _
    · exact card_pos.mpr ⟨(0, 1), by simp [rosen_zero, rosen_one]⟩
  | succ k hk ih =>
    intro n hn
    rw [pairCount_succ]
    rcases hn.eq_or_lt with rfl | hn
    · have h1 : 0 < #{i ∈ range (k + 2) | rosen i + rosen (k + 1) ≤ rosen (k + 1)} :=
        card_pos.mpr ⟨0, by simp [rosen_zero]⟩
      rcases Nat.eq_zero_or_pos (rosen (k + 1)) with h | h
      · omega
      · have h2 := le_pairCount_of_lt hk (n := rosen (k + 1) - 1) (by omega)
        have h3 := pairCount_mono rosen k (Nat.sub_le (rosen (k + 1)) 1)
        omega
    · have := le_pairCount_of_lt hk hn
      omega

theorem rosen_strictMono : StrictMono rosen := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [rosen_zero, zero_add, rosen_one]; exact one_pos
  · by_contra h
    have h1 := le_pairCount hk _ (not_lt.mp h)
    have h2 := (rosen_isGreedy.2.2 k hk).1
    simp only [Set.mem_ofPred_eq] at h2
    omega

theorem rosen_pos {k : ℕ} (hk : 1 ≤ k) : 0 < rosen k := by
  have := rosen_strictMono (show 0 < k by omega)
  rwa [rosen_zero] at this

/-! ### The positive terms up to `n` -/

open Classical in
/-- The positive terms up to `n`. -/
noncomputable def T (n : ℕ) : Finset ℕ := {x ∈ Icc 1 n | ∃ k, rosen k = x}

/-- The number of positive terms up to `n`. -/
noncomputable def A (n : ℕ) : ℕ := #(T n)

theorem mem_T {n x : ℕ} : x ∈ T n ↔ ∃ k, 1 ≤ k ∧ rosen k = x ∧ x ≤ n := by
  simp only [T, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, rfl⟩
    refine ⟨k, ?_, rfl, h2⟩
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [rosen_zero] at h1; omega
    · exact h
  · rintro ⟨k, hk, rfl, h⟩
    exact ⟨⟨rosen_pos hk, h⟩, k, rfl⟩

theorem T_eq_image {k n : ℕ} (h1 : rosen k ≤ n) (h2 : n < rosen (k + 1)) :
    T n = (Icc 1 k).image rosen := by
  ext x
  simp only [mem_T, mem_image, mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl, h⟩
    have := rosen_strictMono.lt_iff_lt.mp (h.trans_lt h2)
    exact ⟨j, ⟨hj, by omega⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hj'⟩, rfl⟩
    exact ⟨j, hj, rfl, (rosen_strictMono.monotone hj').trans h1⟩

theorem T_rosen (k : ℕ) : T (rosen k) = (Icc 1 k).image rosen :=
  T_eq_image le_rfl (rosen_strictMono (Nat.lt_succ_self k))

theorem A_rosen (k : ℕ) : A (rosen k) = k := by
  rw [A, T_rosen, card_image_of_injective _ rosen_strictMono.injective]; simp

/-- The last term up to `n`. -/
theorem exists_last (n : ℕ) : ∃ k, rosen k ≤ n ∧ n < rosen (k + 1) := by
  have h : ∃ k, n < rosen (k + 1) := ⟨n, (Nat.lt_succ_self n).trans_le rosen_strictMono.le_apply⟩
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  rcases hk : Nat.find h with _ | k
  · rw [rosen_zero]; exact Nat.zero_le _
  · exact not_lt.mp (Nat.find_min h (m := k) (by omega))

theorem two_mul_pairCount_rosen (k n : ℕ) :
    2 * pairCount rosen k n = cnt2 ((Icc 1 k).image rosen) n :=
  two_mul_pairCount rosen_zero rosen_strictMono.injective.injOn n

/-- The infinite count is the count over the terms up to `n`. -/
theorem R_eq {k n : ℕ} (h : n < rosen (k + 1)) : R n = pairCount rosen k n := by
  rw [R, pairCount, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨i, j⟩
  simp only [Set.mem_ofPred_eq, coe_filter, mem_product, mem_range]
  refine ⟨fun hp => ⟨?_, hp⟩, fun hp => hp.2⟩
  have : j < k + 1 := rosen_strictMono.lt_iff_lt.mp (by omega)
  exact ⟨by omega, this⟩

theorem two_mul_R (n : ℕ) : 2 * R n = cnt2 (T n) n := by
  obtain ⟨k, h1, h2⟩ := exists_last n
  rw [R_eq h2, T_eq_image h1 h2, two_mul_pairCount_rosen]

/-- The count never falls below its argument. -/
theorem le_R (n : ℕ) : n ≤ R n := by
  obtain ⟨k, h1, h2⟩ := exists_last n
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [zero_add, rosen_one] at h2; omega
  · rw [R_eq h2]; exact le_pairCount_of_lt hk h2

theorem T_succ_of_mem {n : ℕ} (h : n + 1 ∈ T (n + 1)) : T (n + 1) = insert (n + 1) (T n) := by
  ext x
  simp only [mem_insert, mem_T] at h ⊢
  constructor
  · rintro ⟨k, hk, rfl, h'⟩
    rcases h'.eq_or_lt with e | e
    · exact Or.inl e
    · exact Or.inr ⟨k, hk, rfl, by omega⟩
  · rintro (rfl | ⟨k, hk, rfl, h'⟩)
    · exact h
    · exact ⟨k, hk, rfl, by omega⟩

theorem T_succ_of_notMem {n : ℕ} (h : n + 1 ∉ T (n + 1)) : T (n + 1) = T n := by
  ext x
  simp only [mem_T] at h ⊢
  constructor
  · rintro ⟨k, hk, rfl, h'⟩
    rcases h'.eq_or_lt with e | e
    · exact absurd ⟨k, hk, e, le_rfl⟩ h
    · exact ⟨k, hk, rfl, by omega⟩
  · rintro ⟨k, hk, rfl, h'⟩
    exact ⟨k, hk, rfl, by omega⟩

/-- Adding the new term `n + 1` to a set of smaller positive numbers adds one pair at `n + 1`. -/
theorem cnt2_insert_top {S : Finset ℕ} {n : ℕ} (h : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n) :
    cnt2 (insert (n + 1) S) (n + 1) = cnt2 S (n + 1) + 2 := by
  rw [cnt2_insert (fun hx => by have := h _ hx; omega)]
  have : #{y ∈ S | y + (n + 1) ≤ n + 1} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy; have := h y hy; omega
  rw [this, ite_eq_right (by omega), ite_eq_left le_rfl]

theorem T_bounds {n x : ℕ} (h : x ∈ T n) : 1 ≤ x ∧ x ≤ n := by
  obtain ⟨k, hk, rfl, h⟩ := mem_T.mp h
  exact ⟨rosen_pos hk, h⟩

/-- Every term is its own pair count. -/
theorem R_rosen (k : ℕ) : R (rosen k) = rosen k := by
  refine le_antisymm ?_ (le_R _)
  rcases k with _ | _ | k
  · rw [R_eq (k := 0) (rosen_strictMono (by omega)), rosen_zero]; decide
  · rw [zero_add, R_eq (k := 1) (rosen_strictMono (by omega)), rosen_one, pairCount]
    have e : ({p ∈ range (1 + 1) ×ˢ range (1 + 1) | p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧
        rosen p.1 + rosen p.2 ≤ 1} : Finset (ℕ × ℕ)) ⊆ {(0, 1)} := by
      rintro ⟨i, j⟩ h
      simp only [mem_filter, mem_product, mem_range] at h
      obtain rfl : j = 1 := by omega
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · have := rosen_pos hi; rw [rosen_one] at h; omega
    exact (card_le_card e).trans (by simp)
  · have hlt := (rosen_isGreedy.2.2 (k + 1) (by omega)).1
    simp only [Set.mem_ofPred_eq] at hlt
    have h2 := two_mul_R (rosen (k + 1 + 1))
    have h3 := two_mul_pairCount_rosen (k + 1) (rosen (k + 1 + 1))
    obtain ⟨n, hn⟩ : ∃ n, rosen (k + 1 + 1) = n + 1 :=
      ⟨rosen (k + 1 + 1) - 1, by have := rosen_pos (show 1 ≤ k + 1 + 1 by omega); omega⟩
    have hT : T n = (Icc 1 (k + 1)).image rosen :=
      T_eq_image (by have := rosen_strictMono (show k + 1 < k + 1 + 1 by omega); omega) (by omega)
    rw [← hT] at h3
    rw [hn] at h2 h3 hlt ⊢
    rw [T_succ_of_mem (mem_T.mpr ⟨k + 1 + 1, by omega, hn, le_rfl⟩),
      cnt2_insert_top fun x hx => T_bounds hx] at h2
    omega

end Erdos954RosenSequence
