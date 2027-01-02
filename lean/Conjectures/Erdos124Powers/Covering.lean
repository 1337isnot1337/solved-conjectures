import Conjectures.Erdos124Powers.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Covering by translates and bounded gaps for general sequences

* `cover_of_overshoot` — the tiling step of `prefix-density.md`: if every label of the block
  `[m, n)` is at most `L` plus the earlier labels of the block, the translates of `[0, L)` by the
  subset sums of the block cover `[0, L + ∑_{[m,n)} a)`.
* `boundedGaps_iff_overshoot` — `quadratic-growth.md`: for positive nondecreasing labels, the
  condition `a_{n+1} ≤ S_n + c` eventually is equivalent to bounded gaps of the subset sums.
-/

namespace Erdos124Powers

open Finset

lemma mem_idxSums {a : ℕ → ℕ} {I : Finset ℕ} {z : ℕ} :
    z ∈ idxSums a I ↔ ∃ J ⊆ I, ∑ i ∈ J, a i = z := by
  simp [idxSums]

lemma zero_mem_idxSums (a : ℕ → ℕ) (I : Finset ℕ) : 0 ∈ idxSums a I :=
  mem_idxSums.2 ⟨∅, empty_subset _, by simp⟩

lemma idxSums_mono {a : ℕ → ℕ} {I I' : Finset ℕ} (h : I ⊆ I') : idxSums a I ⊆ idxSums a I' := by
  intro z hz
  obtain ⟨J, hJ, rfl⟩ := mem_idxSums.1 hz
  exact mem_idxSums.2 ⟨J, hJ.trans h, rfl⟩

lemma idxSums_subset_allSums (a : ℕ → ℕ) (I : Finset ℕ) : ↑(idxSums a I) ⊆ allSums a := by
  intro z hz
  obtain ⟨J, -, rfl⟩ := mem_idxSums.1 hz
  exact ⟨J, rfl⟩

/-- **Tiling step.** If `a k ≤ L + ∑_{i ∈ [m,k)} a i` for every `k ∈ [m, n)`, then every
`y < L + ∑_{i ∈ [m,n)} a i` lies in `[z, z + L)` for some subset sum `z` of the block. -/
theorem cover_of_overshoot (a : ℕ → ℕ) (m L : ℕ) :
    ∀ n, m ≤ n → (∀ k, m ≤ k → k < n → a k ≤ L + ∑ i ∈ Ico m k, a i) →
      ∀ y, y < L + ∑ i ∈ Ico m n, a i → ∃ z ∈ idxSums a (Ico m n), z ≤ y ∧ y < z + L := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base =>
    intro _ y hy
    exact ⟨0, zero_mem_idxSums _ _, Nat.zero_le _, by simpa using hy⟩
  | succ n hmn ih =>
    intro hk y hy
    have hk' : ∀ k, m ≤ k → k < n → a k ≤ L + ∑ i ∈ Ico m k, a i :=
      fun k h1 h2 => hk k h1 (by omega)
    have hsum : ∑ i ∈ Ico m (n + 1), a i = ∑ i ∈ Ico m n, a i + a n :=
      Finset.sum_Ico_succ_top hmn _
    by_cases hlt : y < L + ∑ i ∈ Ico m n, a i
    · obtain ⟨z, hz, h1, h2⟩ := ih hk' y hlt
      exact ⟨z, idxSums_mono (Ico_subset_Ico_right (Nat.le_succ n)) hz, h1, h2⟩
    · push Not at hlt
      have han := hk n hmn (Nat.lt_succ_self n)
      obtain ⟨z, hz, h1, h2⟩ := ih hk' (y - a n) (by omega)
      obtain ⟨J, hJ, rfl⟩ := mem_idxSums.1 hz
      have hnJ : n ∉ J := fun h => by simpa using hJ h
      refine ⟨∑ i ∈ insert n J, a i, mem_idxSums.2 ⟨insert n J, ?_, rfl⟩, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · simp; omega
        · have := hJ hi; simp at this ⊢; omega
      · rw [sum_insert hnJ]; omega
      · rw [sum_insert hnJ]; omega

lemma S_eq_sum_Ico (a : ℕ → ℕ) (n : ℕ) : S a n = ∑ i ∈ Ico 0 n, a i := by
  rw [S, Nat.Ico_zero_eq_range]

/-- The always-form of the overshoot condition gives covering of every initial interval. -/
theorem cover_prefix (a : ℕ → ℕ) (c : ℕ) (h : ∀ k, a k ≤ S a k + c) (n y : ℕ)
    (hy : y < c + S a n) : ∃ z ∈ prefixSums a n, z ≤ y ∧ y < z + c := by
  have := cover_of_overshoot a 0 c n (Nat.zero_le _)
    (fun k _ _ => by rw [← S_eq_sum_Ico]; have := h k; omega) y
    (by rw [← S_eq_sum_Ico]; exact hy)
  rw [prefixSums, ← Nat.Ico_zero_eq_range]
  exact this

lemma le_S_of_lt {a : ℕ → ℕ} {k N : ℕ} (hk : k < N) : a k ≤ S a N :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.2 hk)

/-- An eventual overshoot bound can be made global by enlarging the constant. -/
lemma overshoot_global {a : ℕ → ℕ} {c N : ℕ} (h : ∀ n, N ≤ n → a n ≤ S a n + c) :
    ∀ n, a n ≤ S a n + (c + S a N) := by
  intro n
  rcases lt_or_ge n N with hn | hn
  · have := le_S_of_lt (a := a) hn; omega
  · have := h n hn; omega

lemma n_le_S {a : ℕ → ℕ} (hpos : ∀ n, 0 < a n) (n : ℕ) : n ≤ S a n := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S, sum_range_succ]; have := hpos n; rw [S] at ih; omega

/-- A subset sum below `a n` uses only indices below `n`, hence is at most `S a n`. -/
lemma sum_le_S_of_lt {a : ℕ → ℕ} (hmono : Monotone a) {n : ℕ} {I : Finset ℕ}
    (h : ∑ i ∈ I, a i < a n) : ∑ i ∈ I, a i ≤ S a n := by
  have hsub : I ⊆ range n := by
    intro i hi
    by_contra hin
    have : a n ≤ a i := hmono (by simpa using hin)
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
    omega
  exact sum_le_sum_of_subset hsub

/-- **Bounded overshoot is equivalent to bounded gaps** (`quadratic-growth.md`). -/
theorem boundedGaps_iff_overshoot {a : ℕ → ℕ} (hpos : ∀ n, 0 < a n) (hmono : Monotone a) :
    (∃ c N : ℕ, ∀ n, N ≤ n → a n ≤ S a n + c) ↔ BoundedGaps (allSums a) := by
  constructor
  · rintro ⟨c, N, h⟩
    have hg := overshoot_global h
    refine ⟨c + S a N, fun y => ?_⟩
    obtain ⟨z, hz, h1, h2⟩ := cover_prefix a _ hg (y + 1) y
      (by have := n_le_S hpos (y + 1); omega)
    exact ⟨z, idxSums_subset_allSums a _ hz, h1, h2⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, 0, fun n _ => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨z, ⟨I, rfl⟩, h1, h2⟩ := hg (S a n + g)
    have := sum_le_S_of_lt hmono (n := n) (I := I) (by omega)
    omega

end Erdos124Powers
