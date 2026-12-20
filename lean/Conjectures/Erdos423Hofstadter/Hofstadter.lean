import Conjectures.Erdos423Hofstadter.Main
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Erdős 423: Hofstadter's consecutive-sum sequence (OEIS A005243)

Start with `1, 2`; each later term is the least integer exceeding the previous term that is a
sum of two or more consecutive earlier terms.  We define the sequence concretely, prove that its
set of values satisfies the hypothesis of the omission theorem, and deduce
`a_n - n ≥ log n / (600 log log n)` for all large `n`, conditional on `ShortIntervalPrimes 23`.
-/

open Finset
open scoped Classical

namespace Erdos423Hofstadter

/-- One step of the recursion: given the earlier terms `g 0, …, g (n-1)` (0-indexed), the least
integer exceeding `g (n-1)` that equals `g i + ⋯ + g j` for some `i < j < n`. -/
noncomputable def hofNext (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  sInf {m | g (n - 1) < m ∧ ∃ i j, i < j ∧ j < n ∧ m = ∑ k ∈ Icc i j, g k}

/-- `hofPre n` holds correct values at indices `0, …, n + 1`. -/
noncomputable def hofPre : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 0 then 1 else 2
  | n + 1 => Function.update (hofPre n) (n + 2) (hofNext (hofPre n) (n + 2))

/-- Hofstadter's sequence, 0-indexed: `hof 0 = 1`, `hof 1 = 2`, `hof 2 = 3`, `hof 3 = 5`, …
(so `hof n = a_{n+1}` in the 1-indexed notation of OEIS A005243). -/
noncomputable def hof (n : ℕ) : ℕ := hofPre n n

/-- The 1-indexed sequence `a_1 = 1, a_2 = 2, a_3 = 3, a_4 = 5, …` of OEIS A005243. -/
noncomputable def hofstadterA (n : ℕ) : ℕ := hof (n - 1)

lemma hofPre_stable (n : ℕ) : ∀ m, n ≤ m → ∀ i ≤ n + 1, hofPre m i = hofPre n i := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro i _; rfl
  | succ m hnm ih =>
    intro i hi
    show Function.update (hofPre m) (m + 2) _ i = _
    rw [Function.update_of_ne (by omega)]
    exact ih i hi

lemma hofPre_eq_hof (n i : ℕ) (hi : i ≤ n + 1) : hofPre n i = hof i := by
  rcases Nat.lt_or_ge i (n + 1) with h | h
  · exact hofPre_stable i n (by omega) i (by omega)
  · have hi' : i = n + 1 := by omega
    subst hi'
    exact (hofPre_stable n (n + 1) (by omega) (n + 1) le_rfl).symm

lemma hof_zero : hof 0 = 1 := rfl

lemma hof_one : hof 1 = 2 := by
  show hofPre 1 1 = 2
  rw [hofPre_stable 0 1 (by omega) 1 (by omega)]
  rfl

lemma hofNext_congr (g g' : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, g i = g' i) (hn : 1 ≤ n) :
    hofNext g n = hofNext g' n := by
  unfold hofNext
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  rw [h (n - 1) (by omega)]
  constructor
  · rintro ⟨h1, i, j, hij, hjn, hm⟩
    refine ⟨h1, i, j, hij, hjn, ?_⟩
    rw [hm]
    exact Finset.sum_congr rfl (fun k hk => h k (by rw [mem_Icc] at hk; omega))
  · rintro ⟨h1, i, j, hij, hjn, hm⟩
    refine ⟨h1, i, j, hij, hjn, ?_⟩
    rw [hm]
    exact Finset.sum_congr rfl (fun k hk => (h k (by rw [mem_Icc] at hk; omega)).symm)

lemma hof_succ_succ (n : ℕ) : hof (n + 2) = hofNext hof (n + 2) := by
  have h1 : hof (n + 2) = hofPre (n + 1) (n + 2) :=
    (hofPre_eq_hof (n + 1) (n + 2) (by omega)).symm
  rw [h1]
  show Function.update (hofPre n) (n + 2) _ (n + 2) = _
  rw [Function.update_self]
  exact hofNext_congr _ _ _ (fun i hi => hofPre_eq_hof n i (by omega)) (by omega)

lemma hof_step (n : ℕ) (hpos : 1 ≤ hof n) :
    hof (n + 1) < hof (n + 2) ∧
      ∃ i j, i < j ∧ j < n + 2 ∧ hof (n + 2) = ∑ k ∈ Icc i j, hof k := by
  rw [hof_succ_succ]
  have hne : (∑ k ∈ Icc n (n + 1), hof k) ∈
      {m | hof (n + 2 - 1) < m ∧ ∃ i j, i < j ∧ j < n + 2 ∧ m = ∑ k ∈ Icc i j, hof k} := by
    refine ⟨?_, n, n + 1, by omega, by omega, rfl⟩
    have e : Icc n (n + 1) = {n, n + 1} := by
      ext x; simp only [mem_Icc, mem_insert, mem_singleton]; omega
    rw [e, sum_pair (by omega)]
    show hof (n + 1) < _
    omega
  have := Nat.sInf_mem ⟨_, hne⟩
  exact this

lemma hof_facts (n : ℕ) : 1 ≤ hof n ∧ hof n < hof (n + 1) := by
  induction n with
  | zero => rw [hof_zero, hof_one]; omega
  | succ n ih =>
    have := (hof_step n ih.1).1
    exact ⟨by omega, this⟩

lemma hof_strictMono : StrictMono hof := strictMono_nat_of_lt_succ (fun n => (hof_facts n).2)

lemma hof_pos (n : ℕ) : 1 ≤ hof n := (hof_facts n).1

lemma le_hof (n : ℕ) : n + 1 ≤ hof n := by
  induction n with
  | zero => rw [hof_zero]
  | succ n ih => have := (hof_facts n).2; omega

lemma hof_rep (n : ℕ) :
    ∃ i j, i < j ∧ j < n + 2 ∧ hof (n + 2) = ∑ k ∈ Icc i j, hof k :=
  (hof_step n (hof_pos n)).2

/-- The first terms, as a sanity check: `1, 2, 3, 5`. -/
lemma hof_two : hof 2 = 3 := by
  have h1 : hof 1 < hof 2 := (hof_step 0 (hof_pos 0)).1
  rw [hof_one] at h1
  have hle : hof 2 ≤ ∑ k ∈ Icc 0 1, hof k := by
    rw [hof_succ_succ]
    apply Nat.sInf_le
    refine ⟨?_, 0, 1, by omega, by omega, rfl⟩
    show hof 1 < _
    rw [show Icc 0 1 = {0, 1} by rfl, sum_pair (by omega), hof_zero, hof_one]
    omega
  rw [show Icc 0 1 = {0, 1} by rfl, sum_pair (by omega), hof_zero, hof_one] at hle
  omega

/-- The set of values of Hofstadter's sequence. -/
def hofSet : Set ℕ := Set.range hof

lemma image_Icc_hof (i j : ℕ) :
    (Icc i j).image hof = (Icc (hof i) (hof j)).filter (· ∈ hofSet) := by
  ext x
  simp only [mem_image, mem_filter, mem_Icc, hofSet, Set.mem_range]
  constructor
  · rintro ⟨k, ⟨hik, hkj⟩, rfl⟩
    exact ⟨⟨hof_strictMono.monotone hik, hof_strictMono.monotone hkj⟩, k, rfl⟩
  · rintro ⟨⟨h1, h2⟩, k, rfl⟩
    exact ⟨k, ⟨hof_strictMono.le_iff_le.mp h1, hof_strictMono.le_iff_le.mp h2⟩, rfl⟩

lemma sum_Icc_hof (i j : ℕ) :
    ∑ k ∈ Icc i j, hof k = ∑ x ∈ (Icc (hof i) (hof j)).filter (· ∈ hofSet), x := by
  rw [← image_Icc_hof, sum_image (fun a _ b _ h => hof_strictMono.injective h)]

lemma zero_not_mem_hofSet : (0 : ℕ) ∉ hofSet := by
  rintro ⟨n, hn⟩
  have := hof_pos n
  omega

/-- Every element of `hofSet` that is at least `3` is the sum of at least two consecutive
smaller elements of `hofSet`. -/
lemma hofSet_represented : ∀ n ∈ hofSet, 3 ≤ n → Represented hofSet n := by
  rintro n ⟨t, rfl⟩ ht
  have ht2 : 2 ≤ t := by
    by_contra hc
    interval_cases t
    · rw [hof_zero] at ht; omega
    · rw [hof_one] at ht; omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  obtain ⟨i, j, hij, _, he⟩ := hof_rep s
  exact ⟨hof i, hof j, hof_strictMono hij, ⟨i, rfl⟩, ⟨j, rfl⟩, by rw [he, sum_Icc_hof]⟩

lemma holeCount_hof (n : ℕ) : holeCount hofSet (hof n) + (n + 1) = hof n := by
  have himg : (Icc 1 (hof n)).filter (· ∈ hofSet) = (range (n + 1)).image hof := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image, mem_range, hofSet, Set.mem_range]
    constructor
    · rintro ⟨⟨_, hx⟩, k, rfl⟩
      exact ⟨k, Nat.lt_succ_of_le (hof_strictMono.le_iff_le.mp hx), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨hof_pos k, hof_strictMono.monotone (by omega)⟩, k, rfl⟩
  have hc := card_filter_add_card_filter_not (s := Icc 1 (hof n)) (· ∈ hofSet)
  rw [himg, card_image_of_injective _ hof_strictMono.injective, card_range,
    Nat.card_Icc] at hc
  unfold holeCount
  omega

/-- `t ↦ t / log t` is monotone on `[e, ∞)`. -/
lemma div_log_mono {s t : ℝ} (hs : Real.exp 1 ≤ s) (hst : s ≤ t) :
    s / Real.log s ≤ t / Real.log t := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hlogs : 0 < Real.log s := by
    rw [Real.log_pos_iff (by linarith)]
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogs (Real.log_le_log (by linarith) hst)
  have h := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr hs)
    (Set.mem_Ici.mpr (le_trans hs hst)) hst
  simp only at h
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  rw [div_le_div_iff₀ ht0 hs0] at h
  rw [div_le_div_iff₀ hlogs hlogt]
  linarith

/-- **Erdős 423, omission bound for Hofstadter's sequence (conditional on
`ShortIntervalPrimes 23`).**  For all large `n`, `a_n - n ≥ log n / (600 log log n)`, where
`a_n = hofstadterA n` is the `n`-th term of OEIS A005243. -/
theorem hofstadter_sub_self_lower_bound_of_shortIntervalPrimes (hP : ShortIntervalPrimes 23) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log n / Real.log (Real.log n) / 600 ≤ (hofstadterA n : ℝ) - n := by
  obtain ⟨X0, hX0⟩ := omission_lower_bound_of_shortIntervalPrimes hP hofSet zero_not_mem_hofSet
    ⟨3, hofSet_represented⟩
  refine ⟨X0 + ⌈Real.exp (Real.exp 1)⌉₊ + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hA : hofstadterA (m + 1) = hof m := rfl
  rw [hA]
  have hle := le_hof m
  have hX := hX0 (hof m) (by omega)
  have hhc := holeCount_hof m
  have hcount : (holeCount hofSet (hof m) : ℝ) = (hof m : ℝ) - ((m + 1 : ℕ) : ℝ) := by
    have : ((holeCount hofSet (hof m) + (m + 1) : ℕ) : ℝ) = (hof m : ℝ) := by exact_mod_cast hhc
    push_cast at this ⊢
    linarith
  rw [hcount] at hX
  -- monotonicity of `log x / log log x`
  have hee : Real.exp (Real.exp 1) ≤ ((m + 1 : ℕ) : ℝ) := by
    have h1 : Real.exp (Real.exp 1) ≤ (⌈Real.exp (Real.exp 1)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (Real.exp 1)⌉₊ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show ⌈Real.exp (Real.exp 1)⌉₊ ≤ m + 1 by omega)
    linarith
  have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hee
  have hlog1 : Real.exp 1 ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hee
  have hlog2 : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (hof m : ℝ) :=
    Real.log_le_log hnpos (by exact_mod_cast hle)
  have hmono := div_log_mono hlog1 hlog2
  have : Real.log ((m + 1 : ℕ) : ℝ) / Real.log (Real.log ((m + 1 : ℕ) : ℝ)) / 600 ≤
      Real.log (hof m : ℝ) / Real.log (Real.log (hof m : ℝ)) / 600 := by
    linarith
  linarith

end Erdos423Hofstadter
