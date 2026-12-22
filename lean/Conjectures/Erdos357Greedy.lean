import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The greedy sequence with distinct consecutive sums (Erdős 357)

The sequence starts at `1`; each later term is the least integer above the previous one for
which all sums over nonempty intervals of indices remain different.
-/

namespace Erdos357Greedy

open Finset

/-! ## Definitions -/

/-- The sums of `f` over the nonempty index intervals `(i,j]` inside `{1, ..., t}` are pairwise
different. -/
def DistinctSums (f : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ i j k l : ℕ, i < j → j ≤ t → k < l → l ≤ t →
    ∑ r ∈ Ioc i j, f r = ∑ r ∈ Ioc k l, f r → i = k ∧ j = l

/-- The values `x` above `f n` that may be placed in position `n + 1` after `f 1, ..., f n`. -/
def Admissible (f : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {x | f n < x ∧ DistinctSums (Function.update f (n + 1) x) (n + 1)}

/-- The first `n` greedy choices, stored as a function vanishing off `{1, ..., n}`. -/
noncomputable def greedyPrefix : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n + 1 => Function.update (greedyPrefix n) (n + 1) (sInf (Admissible (greedyPrefix n) n))

/-- The greedy sequence `a_n`, with the convention `a_0 = 0`. -/
noncomputable def greedy (n : ℕ) : ℕ := greedyPrefix n n

/-- The partial sum `f 1 + ... + f n`. -/
def mark (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ r ∈ Ioc 0 n, f r

/-- The partial sums `B_n` of the greedy sequence. -/
noncomputable def B (n : ℕ) : ℕ := mark greedy n

/-- `s(N) = max {t ≤ N : B_{t-1} ≤ 2 N^3}`. -/
noncomputable def crossing (N : ℕ) : ℕ :=
  Nat.findGreatest (fun t => B (t - 1) ≤ 2 * N ^ 3) N

/-! ## Collisions and well-definedness -/

lemma mark_zero (f : ℕ → ℕ) : mark f 0 = 0 := by simp [mark]

lemma mark_succ (f : ℕ → ℕ) (n : ℕ) : mark f (n + 1) = mark f n + f (n + 1) := by
  unfold mark; rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]

lemma block_add_mark (f : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    ∑ r ∈ Ioc i j, f r + mark f i = mark f j := by
  unfold mark
  rw [add_comm, Finset.sum_Ioc_consecutive _ (Nat.zero_le i) h]

lemma mark_mono (f : ℕ → ℕ) : Monotone (mark f) :=
  monotone_nat_of_le_succ fun n => by rw [mark_succ]; omega

lemma mark_congr {f g : ℕ → ℕ} {t : ℕ} (h : ∀ r, 1 ≤ r → r ≤ t → f r = g r) :
    mark f t = mark g t := by
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Ioc] at hr
  exact h r hr.1 hr.2

lemma distinctSums_congr {f g : ℕ → ℕ} {t : ℕ} (h : ∀ r, 1 ≤ r → r ≤ t → f r = g r)
    (hf : DistinctSums f t) : DistinctSums g t := by
  intro i j k l hij hj hkl hl he
  apply hf i j k l hij hj hkl hl
  have e : ∀ u v, v ≤ t → ∑ r ∈ Ioc u v, f r = ∑ r ∈ Ioc u v, g r := by
    intro u v hv
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Ioc] at hr
    exact h r (by omega) (by omega)
  rw [e i j hj, e k l hl, he]

/-- A failed new term yields two old blocks explaining the failure. -/
lemma collision {f : ℕ → ℕ} {n x : ℕ} (hf : DistinctSums f n)
    (hpos : ∀ r, 1 ≤ r → r ≤ n → 0 < f r) (hx : 0 < x)
    (hbad : ¬ DistinctSums (Function.update f (n + 1) x) (n + 1)) :
    ∃ i j k, i < j ∧ j ≤ k ∧ k ≤ n ∧ mark f n + x + mark f i = mark f j + mark f k := by
  set g := Function.update f (n + 1) x with hg
  have hgf : ∀ r, 1 ≤ r → r ≤ n → f r = g r := by
    intro r _ hr
    rw [hg, Function.update_of_ne (by omega)]
  have hm : ∀ r, r ≤ n → mark g r = mark f r := fun r hr =>
    (mark_congr fun u hu hur => hgf u hu (by omega)).symm
  have hgn : mark g (n + 1) = mark f n + x := by
    rw [mark_succ, hm n le_rfl, hg, Function.update_self]
  have hgood : DistinctSums g n := distinctSums_congr hgf hf
  have hmono : ∀ u v, u < v → v ≤ n → mark f u < mark f v := by
    intro u v huv hv
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have := hpos (w + 1) (by omega) hv
    have h2 : mark f u ≤ mark f w := mark_mono f (by omega)
    rw [mark_succ]; omega
  -- a block ending at the new position against an old block
  have key : ∀ i j k, i < j → j ≤ n → k ≤ n →
      ∑ r ∈ Ioc i j, g r = ∑ r ∈ Ioc k (n + 1), g r →
      ∃ i j k, i < j ∧ j ≤ k ∧ k ≤ n ∧ mark f n + x + mark f i = mark f j + mark f k := by
    intro i j k hij hj hk he
    have h1 := block_add_mark g hij.le
    have h2 := block_add_mark g (show k ≤ n + 1 by omega)
    rw [hm _ (by omega), hm _ hj] at h1
    rw [hm _ hk, hgn] at h2
    have h3 : mark f n + x + mark f i = mark f j + mark f k := by omega
    rcases le_total j k with h | h
    · exact ⟨i, j, k, hij, h, hk, h3⟩
    · refine ⟨i, k, j, ?_, h, hj, by omega⟩
      by_contra hc
      have h4 : mark f k ≤ mark f i := mark_mono f (by omega)
      have h5 : mark f j ≤ mark f n := mark_mono f hj
      omega
  unfold DistinctSums at hbad
  push Not at hbad
  obtain ⟨i, j, k, l, hij, hj, hkl, hl, he, hne⟩ := hbad
  rcases Nat.lt_or_ge n j with h1 | h1
  · obtain rfl : j = n + 1 := by omega
    rcases Nat.lt_or_ge n l with h2 | h2
    · obtain rfl : l = n + 1 := by omega
      exfalso
      have e1 := block_add_mark g hij.le
      have e2 := block_add_mark g hkl.le
      rw [hm _ (by omega)] at e1 e2
      have hik : i ≠ k := fun h => hne h rfl
      rcases lt_or_gt_of_ne hik with h | h
      · have := hmono i k h (by omega); omega
      · have := hmono k i h (by omega); omega
    · exact key k l i hkl h2 (by omega) he.symm
  · rcases Nat.lt_or_ge n l with h2 | h2
    · obtain rfl : l = n + 1 := by omega
      exact key i j k hij h1 (by omega) he
    · obtain ⟨rfl, rfl⟩ := hgood i j k l hij h1 hkl h2 he
      exact absurd rfl (hne rfl)

/-- At every step there is an admissible choice. -/
lemma admissible_nonempty {f : ℕ → ℕ} {n : ℕ} (hf : DistinctSums f n)
    (hpos : ∀ r, 1 ≤ r → r ≤ n → 0 < f r) (h0 : f 0 = 0) : (Admissible f n).Nonempty := by
  refine ⟨mark f n + 1, ?_, ?_⟩
  · rcases n with _ | n
    · omega
    · rw [mark_succ]; omega
  · by_contra hbad
    obtain ⟨i, j, k, hij, hjk, hk, he⟩ := collision hf hpos (Nat.succ_pos _) hbad
    have h1 : mark f j ≤ mark f n := mark_mono f (by omega)
    have h2 : mark f k ≤ mark f n := mark_mono f hk
    omega

lemma greedyPrefix_eq {n r : ℕ} (h : r ≤ n) : greedyPrefix n r = greedy r := by
  induction n with
  | zero => obtain rfl : r = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge n r with h1 | h1
    · obtain rfl : r = n + 1 := by omega
      rfl
    · rw [greedyPrefix, Function.update_of_ne (by omega), ih h1]

lemma admissible_prefix (n : ℕ) : Admissible (greedyPrefix n) n = Admissible greedy n := by
  have hc : ∀ x r, 1 ≤ r → r ≤ n + 1 →
      Function.update (greedyPrefix n) (n + 1) x r = Function.update greedy (n + 1) x r := by
    intro x r _ hr
    rcases Nat.lt_or_ge n r with h1 | h1
    · obtain rfl : r = n + 1 := by omega
      simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), greedyPrefix_eq h1]
  ext x
  simp only [Admissible, Set.mem_ofPred_eq, greedyPrefix_eq le_rfl]
  exact and_congr_right fun _ =>
    ⟨distinctSums_congr (hc x), distinctSums_congr fun r h1 h2 => (hc x r h1 h2).symm⟩

lemma greedy_zero : greedy 0 = 0 := rfl

lemma greedy_succ (n : ℕ) : greedy (n + 1) = sInf (Admissible greedy n) := by
  rw [← admissible_prefix]
  simp [greedy, greedyPrefix]

lemma greedy_inv (n : ℕ) : DistinctSums greedy n ∧ ∀ r, 1 ≤ r → r ≤ n → 0 < greedy r := by
  induction n with
  | zero => exact ⟨fun i j k l h1 h2 => by omega, fun r h1 h2 => by omega⟩
  | succ n ih =>
    have hmem : greedy (n + 1) ∈ Admissible greedy n := by
      rw [greedy_succ]
      exact Nat.sInf_mem (admissible_nonempty ih.1 ih.2 greedy_zero)
    refine ⟨?_, fun r h1 h2 => ?_⟩
    · have := hmem.2
      rwa [Function.update_eq_self] at this
    · rcases Nat.lt_or_ge n r with h | h
      · obtain rfl : r = n + 1 := by omega
        exact lt_of_le_of_lt (Nat.zero_le _) hmem.1
      · exact ih.2 r h1 h

/-- The recursion is well defined: at each step the greedy term is the least element of the
nonempty set of admissible values. -/
theorem greedy_isLeast (n : ℕ) : IsLeast (Admissible greedy n) (greedy (n + 1)) := by
  rw [greedy_succ]
  exact ⟨Nat.sInf_mem (admissible_nonempty (greedy_inv n).1 (greedy_inv n).2 greedy_zero),
    fun x hx => Nat.sInf_le hx⟩

theorem greedy_distinctSums (n : ℕ) : DistinctSums greedy n := (greedy_inv n).1

theorem greedy_strictMono : StrictMono greedy :=
  strictMono_nat_of_lt_succ fun n => (greedy_isLeast n).1.1

theorem greedy_one : greedy 1 = 1 := by
  have h1 : 0 < greedy 1 := greedy_strictMono Nat.zero_lt_one
  have h2 : (1 : ℕ) ∈ Admissible greedy 0 := by
    refine ⟨by rw [greedy_zero]; omega, ?_⟩
    intro i j k l h1 h2 h3 h4 _
    omega
  have := (greedy_isLeast 0).2 h2
  simp only [zero_add] at this
  omega

/-- The greedy sequence is the only sequence with `a_0 = 0` obeying the greedy rule. -/
theorem greedy_unique (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hf : ∀ n, IsLeast (Admissible f n) (f (n + 1))) : f = greedy := by
  have key : ∀ n, ∀ r ≤ n, f r = greedy r := by
    intro n
    induction n with
    | zero => intro r hr; obtain rfl : r = 0 := by omega
              rw [h0, greedy_zero]
    | succ n ih =>
      intro r hr
      rcases Nat.lt_or_ge n r with h1 | h1
      · obtain rfl : r = n + 1 := by omega
        have : Admissible f n = Admissible greedy n := by
          have hc : ∀ x r, 1 ≤ r → r ≤ n + 1 →
              Function.update f (n + 1) x r = Function.update greedy (n + 1) x r := by
            intro x r _ hr
            rcases Nat.lt_or_ge n r with h1 | h1
            · obtain rfl : r = n + 1 := by omega
              simp
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), ih r h1]
          ext x
          simp only [Admissible, Set.mem_ofPred_eq, ih n le_rfl]
          exact and_congr_right fun _ =>
            ⟨distinctSums_congr (hc x), distinctSums_congr fun r h1 h2 => (hc x r h1 h2).symm⟩
        have h2 := hf n
        rw [this] at h2
        exact h2.unique (greedy_isLeast n)
      · exact ih r h1
  exact funext fun n => key n n le_rfl

/-! ## Elementary facts on the marks -/

/-- Below, `a n` abbreviates `greedy n`. -/
local notation "a" => greedy

lemma B_zero : B 0 = 0 := mark_zero _
lemma B_succ (n : ℕ) : B (n + 1) = B n + a (n + 1) := mark_succ _ _
lemma a_mono {m n : ℕ} (h : m ≤ n) : a m ≤ a n := greedy_strictMono.monotone h
lemma a_lt {m n : ℕ} (h : m < n) : a m < a n := greedy_strictMono h
lemma a_ge (n : ℕ) : n ≤ a n := greedy_strictMono.le_apply
lemma B_mono {m n : ℕ} (h : m ≤ n) : B m ≤ B n := mark_mono _ h

lemma B_lower (n p : ℕ) : B n + p * a (n + 1) ≤ B (n + p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 : a (n + 1) ≤ a (n + p + 1) := a_mono (by omega)
    rw [← add_assoc, B_succ]; nlinarith

lemma B_upper (n p : ℕ) : B (n + p) ≤ B n + p * a (n + p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 : a (n + p) ≤ a (n + p + 1) := a_mono (by omega)
    have h2 := Nat.mul_le_mul_left p h1
    rw [← add_assoc, B_succ]; nlinarith

lemma B_le_mul (n : ℕ) : B n ≤ n * a n := by
  have := B_upper 0 n
  rw [B_zero] at this; simpa using this

lemma B_shift {z n : ℕ} (h : z ≤ n) (q : ℕ) : B (z + q) + B n ≤ B (n + q) + B z := by
  induction q with
  | zero => simp [add_comm]
  | succ q ih =>
    have h1 : a (z + q + 1) ≤ a (n + q + 1) := a_mono (by omega)
    rw [← add_assoc, ← add_assoc, B_succ, B_succ]; omega

/-! ## Rejection witnesses -/

/-- The integer `x` is skipped between `a_n` and `a_{n+1}`, because of the marks `i < j ≤ k`. -/
structure Witness (x n i j k : ℕ) : Prop where
  lo : a n < x
  hi : x < a (n + 1)
  ij : i < j
  jk : j ≤ k
  kn : k ≤ n
  eq : B n + x + B i = B j + B k

lemma witness_exists {x n : ℕ} (h1 : a n < x) (h2 : x < a (n + 1)) :
    ∃ i j k, Witness x n i j k := by
  have hbad : ¬ DistinctSums (Function.update greedy (n + 1) x) (n + 1) := by
    intro h
    exact absurd ((greedy_isLeast n).2 ⟨h1, h⟩) (by omega)
  obtain ⟨i, j, k, hij, hjk, hk, he⟩ :=
    collision (greedy_inv n).1 (greedy_inv n).2 (by omega) hbad
  exact ⟨i, j, k, h1, h2, hij, hjk, hk, he⟩

lemma step_exists {x : ℕ} (hx : x ∉ Set.range greedy) : ∃ n, a n < x ∧ x < a (n + 1) := by
  classical
  have hex : ∃ m, x < a m := ⟨x + 1, a_ge (x + 1)⟩
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h; rw [h, greedy_zero] at h1; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨n, ?_, by rw [hn] at h1; exact h1⟩
  have h2 := Nat.find_min hex (show n < Nat.find hex by omega)
  exact lt_of_le_of_ne (by omega) fun h => hx ⟨n, h⟩

lemma rejected_witness {x : ℕ} (hx : x ∉ Set.range greedy) : ∃ n i j k, Witness x n i j k := by
  obtain ⟨n, h1, h2⟩ := step_exists hx
  obtain ⟨i, j, k, h⟩ := witness_exists h1 h2
  exact ⟨n, i, j, k, h⟩

lemma step_le {x x' n n' : ℕ} (h : x ≤ x') (h1 : a n < x) (h2 : x' < a (n' + 1)) : n ≤ n' := by
  by_contra hc
  have : a (n' + 1) ≤ a n := a_mono (by omega)
  omega

lemma witness_unique {x x' n n' i j k : ℕ} (h : Witness x n i j k) (h' : Witness x' n' i j k) :
    x = x' := by
  have key : ∀ {x x' n n'}, Witness x n i j k → Witness x' n' i j k → ¬ x < x' := by
    intro x x' n n' h h' hlt
    have h1 := B_mono (step_le hlt.le h.lo h'.hi)
    have h2 := h.eq
    have h3 := h'.eq
    omega
  have h1 := key h h'
  have h2 := key h' h
  omega

/-- The elementary cubic bound `a_N ≤ N + N^3`. -/
theorem greedy_le_cubic (N : ℕ) : a N ≤ N + N ^ 3 := by
  classical
  choose! n i j k hW using fun x (hx : x ∉ Set.range greedy) => rejected_witness hx
  have h1 : range (a N) ⊆ (range N).image greedy ∪
      (range (a N)).filter (fun x => x ∉ Set.range greedy) := by
    intro x hx
    by_cases h : x ∈ Set.range greedy
    · obtain ⟨m, rfl⟩ := h
      have := greedy_strictMono.lt_iff_lt.1 (mem_range.1 hx)
      exact mem_union_left _ (mem_image_of_mem _ (mem_range.2 this))
    · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
  have h2 : #((range (a N)).filter (fun x => x ∉ Set.range greedy)) ≤
      #(range N ×ˢ range N ×ˢ range N) := by
    apply card_le_card_of_injOn (fun x => (i x, j x, k x))
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
      have h := hW x hx.2
      have h3 : n x < N := greedy_strictMono.lt_iff_lt.1 (h.lo.trans hx.1)
      have := h.ij; have := h.jk; have := h.kn
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      omega
    · intro x hx y hy hxy
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
      simp only [Prod.mk.injEq] at hxy
      have h := hW x hx.2
      rw [hxy.1, hxy.2.1, hxy.2.2] at h
      exact witness_unique h (hW y hy.2)
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 : #((range N).image greedy) ≤ N := card_image_le.trans (by simp)
  simp only [card_product, card_range] at h2 h3
  calc a N ≤ _ := h3
    _ ≤ N + N * (N * N) := by omega
    _ = N + N ^ 3 := by ring

/-! ## Jumps after the crossing -/

lemma big_term {N k : ℕ} (hk : k ≤ N) (h : N ^ 3 < B k) : N ^ 2 < a k := by
  by_contra hc
  have h1 := B_le_mul k
  have h2 : k * a k ≤ N * N ^ 2 := Nat.mul_le_mul hk (by omega)
  have : N * N ^ 2 = N ^ 3 := by ring
  omega

/-- After the partial sum exceeds `2 N^3`, every jump up to index `N` is at most `N^2`. -/
lemma jump_le {N n : ℕ} (hn : n + 1 ≤ N) (hB : 2 * N ^ 3 < B n) : a (n + 1) ≤ a n + N ^ 2 := by
  classical
  by_contra hc
  have hw : ∀ x ∈ Ioc (a n) (a n + N ^ 2), ∃ i j k, Witness x n i j k := by
    intro x hx
    rw [mem_Ioc] at hx
    exact witness_exists hx.1 (by omega)
  choose! i j k hW using hw
  have hk : ∀ x ∈ Ioc (a n) (a n + N ^ 2), N ^ 2 < a (k x) := by
    intro x hx
    have h := hW x hx
    have h1 := h.eq
    have h2 := B_mono h.jk
    have h3 := h.kn
    exact big_term (by omega) (by omega)
  have aux : ∀ x ∈ Ioc (a n) (a n + N ^ 2), ∀ y ∈ Ioc (a n) (a n + N ^ 2),
      i x = i y → j x = j y → ¬ x < y := by
    intro x hx y hy hi hj hlt
    have h1 := (hW x hx).eq
    have h2 := (hW y hy).eq
    rw [hi, hj] at h1
    have h3 : k x < k y := by
      by_contra h
      have := B_mono (show k y ≤ k x by omega)
      omega
    obtain ⟨m, hm⟩ : ∃ m, k y = m + 1 := ⟨k y - 1, by omega⟩
    have h4 := hk y hy
    have h5 := B_succ m
    have h6 := B_mono (show k x ≤ m by omega)
    rw [hm] at h2 h4
    rw [mem_Ioc] at hx hy
    omega
  have h1 : #(Ioc (a n) (a n + N ^ 2)) ≤ #((range N).offDiag) := by
    apply card_le_card_of_injOn (fun x => (i x, j x))
    · intro x hx
      have h := hW x hx
      have := h.ij; have := h.jk; have := h.kn
      simp only [mem_coe, mem_offDiag, mem_range]
      omega
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      have h1 := aux x hx y hy hxy.1 hxy.2
      have h2 := aux y hy x hx hxy.1.symm hxy.2.symm
      omega
  rw [offDiag_card, Nat.card_Ioc, card_range] at h1
  have : N ^ 2 = N * N := by ring
  have : 0 < N * N := Nat.mul_pos (by omega) (by omega)
  omega

/-- Every jump `d_n > n^2` forces `B_{n-1} ≤ 2 n^3`. -/
theorem large_jump_forces_small_prefix (n : ℕ) (h : n ^ 2 < a n - a (n - 1)) :
    B (n - 1) ≤ 2 * n ^ 3 := by
  rcases n with _ | n
  · simp [B_zero]
  · by_contra hc
    have := jump_le (N := n + 1) (n := n) le_rfl (by simpa using hc)
    simp only [Nat.add_sub_cancel] at h
    omega

lemma jumps_le {N n : ℕ} (hB : 2 * N ^ 3 < B n) (p : ℕ) (hp : n + p ≤ N) :
    a (n + p) ≤ a n + p * N ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h1 := ih (by omega)
    have h2 := jump_le (N := N) (n := n + p) (by omega)
      (lt_of_lt_of_le hB (B_mono (by omega)))
    rw [← add_assoc]
    calc _ ≤ _ := h2
      _ ≤ a n + p * N ^ 2 + N ^ 2 := by omega
      _ = _ := by ring

lemma crossing_le (N : ℕ) : crossing N ≤ N := Nat.findGreatest_le _

lemma B_crossing (N : ℕ) : B (crossing N - 1) ≤ 2 * N ^ 3 := by
  have := @Nat.findGreatest_spec 0 (fun t => B (t - 1) ≤ 2 * N ^ 3) _ N (Nat.zero_le _)
    (by simp [B_zero])
  exact this

lemma lt_of_crossing_lt {N t : ℕ} (h : crossing N < t) (ht : t ≤ N) : 2 * N ^ 3 < B (t - 1) := by
  have := Nat.findGreatest_is_greatest (P := fun t => B (t - 1) ≤ 2 * N ^ 3) h ht
  exact not_le.1 this

lemma one_le_crossing {N : ℕ} (h : 1 ≤ N) : 1 ≤ crossing N :=
  Nat.le_findGreatest h (by simp [B_zero])

/-- `s(N)` is the greatest element of the set in its definition. -/
theorem crossing_isGreatest {N : ℕ} (h : 1 ≤ N) :
    IsGreatest {t : ℕ | 1 ≤ t ∧ t ≤ N ∧ B (t - 1) ≤ 2 * N ^ 3} (crossing N) :=
  ⟨⟨one_le_crossing h, crossing_le N, B_crossing N⟩,
    fun _ ht => Nat.le_findGreatest ht.2.1 ht.2.2⟩

/-! ## Neighboring witnesses -/

lemma neighbor {N H x n x' n' z q : ℕ} (h1 : a n < x) (h2 : x < a (n + 1))
    (h1' : a n' < x') (h2' : x' < a (n' + 1)) (hB : 2 * N ^ 3 < B n) (hn' : n' + 1 ≤ N)
    (hnN : n + 1 ≤ N)
    (hz : z ≤ n) (hq : 1 ≤ q) (hqH : q ≤ H) (hbig : N ^ 2 < a (z + q))
    (he : B n' + x' + B z = B n + x + B (z + q)) :
    ∃ p, 1 ≤ p ∧ p ≤ H ∧ x ≤ (B (z + q) - B z) / p ∧
      (B (z + q) - B z) / p < x + 3 * H * N ^ 2 := by
  have hstep : B z + N ^ 2 < B (z + q) := by
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    have := B_succ (z + m)
    have h3 := B_mono (show z ≤ z + m by omega)
    rw [← add_assoc] at hbig ⊢
    omega
  have hlt : n < n' := by
    by_contra hc
    rcases Nat.lt_or_ge n' n with h | h
    · have h3 := B_succ n'
      have h4 := B_mono (show n' + 1 ≤ n by omega)
      omega
    · obtain rfl : n = n' := by omega
      have := jump_le hnN hB
      omega
  obtain ⟨p, rfl⟩ : ∃ p, n' = n + p := ⟨n' - n, by omega⟩
  have hpq : p ≤ q := by
    by_contra hc
    have h3 := B_shift (show z ≤ n + 1 by omega) q
    have h4 := B_mono (show n + 1 + q ≤ n + p by omega)
    have h5 := B_succ n
    omega
  have hp : 1 ≤ p := by omega
  have hpH : p ≤ H := hpq.trans hqH
  have l1 := B_lower n p
  have l2 := B_upper n p
  have j1 := jumps_le hB p (by omega)
  have j2 := jumps_le hB (p + 1) (by omega)
  rw [← add_assoc] at j2
  have x1 : x < x' := lt_of_lt_of_le h2 ((a_mono (show n + 1 ≤ n + p by omega)).trans h1'.le)
  have m1 : p * x ≤ p * a (n + 1) := Nat.mul_le_mul_left p h2.le
  have m2 : p * a (n + p) ≤ p * (a n + p * N ^ 2) := Nat.mul_le_mul_left p j1
  have m3 : p * a n ≤ p * x := Nat.mul_le_mul_left p h1.le
  refine ⟨p, hp, hpH, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le hp, mul_comm]
    omega
  · rw [Nat.div_lt_iff_lt_mul hp]
    have c : p * p + p + 1 ≤ 3 * H * p := by
      have c1 : p * p ≤ H * p := Nat.mul_le_mul_right p hpH
      have c2 : 1 * p ≤ H * p := Nat.mul_le_mul_right p (hp.trans hpH)
      have c3 : 3 * H * p = 3 * (H * p) := by ring
      omega
    have c2 := Nat.mul_le_mul_right (N ^ 2) c
    have e1 : p * (a n + p * N ^ 2) = p * a n + p * p * N ^ 2 := by ring
    have e2 : (p * p + p + 1) * N ^ 2 = p * p * N ^ 2 + (p + 1) * N ^ 2 := by ring
    have e3 : (x + 3 * H * N ^ 2) * p = p * x + 3 * H * p * N ^ 2 := by ring
    rw [e3]
    omega

/-! ## Counting the rejected integers -/

/-- Every element of `S` carries a witness at a step after the crossing and up to `N`. -/
def Late (N : ℕ) (S : Finset ℕ) (n i j k : ℕ → ℕ) : Prop :=
  ∀ x ∈ S, Witness x (n x) (i x) (j x) (k x) ∧ n x + 1 ≤ N ∧ 2 * N ^ 3 < B (n x)

lemma Late.mono {N : ℕ} {S T : Finset ℕ} {n i j k : ℕ → ℕ} (h : Late N S n i j k) (hT : T ⊆ S) :
    Late N T n i j k := fun x hx => h x (hT hx)

lemma short_len {N H L : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (hNH : N ≤ H ^ 7)
    (h : L * (N ^ 2 * H ^ 3) ≤ N ^ 3) : L ≤ H ^ 4 := by
  have h1 : N ^ 2 * (L * H ^ 3) ≤ N ^ 2 * H ^ 7 := by
    calc N ^ 2 * (L * H ^ 3) = L * (N ^ 2 * H ^ 3) := by ring
      _ ≤ N ^ 3 := h
      _ = N ^ 2 * N := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hNH
  have h2 := Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h3 : L * H ^ 3 ≤ H ^ 4 * H ^ 3 := by rw [← pow_add]; exact h2
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

lemma tail_small {N x n i j k : ℕ} (h : Witness x n i j k) (hn : n + 1 ≤ N)
    (hj : a j ≤ N ^ 2) : B n < B k + N ^ 3 := by
  have h1 := h.eq
  have h2 := B_le_mul j
  have h3 : j * a j ≤ N * N ^ 2 := Nat.mul_le_mul (by have := h.jk; have := h.kn; omega) hj
  have h4 : N * N ^ 2 = N ^ 3 := by ring
  have := h.lo
  omega

lemma card_small_j_far {N H : ℕ} {S : Finset ℕ} {n i j k : ℕ → ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hNH : N ≤ H ^ 7) (hS : Late N S n i j k)
    (h : ∀ x ∈ S, a (j x) ≤ N ^ 2 ∧ N ^ 2 * H ^ 3 ≤ a (k x + 1)) :
    #S ≤ N ^ 2 * (H ^ 4 + 1) := by
  have h1 : #S ≤ #(range N ×ˢ range N ×ˢ range (H ^ 4 + 1)) := by
    apply card_le_card_of_injOn (fun x => (i x, j x, n x - k x))
    · intro x hx
      obtain ⟨hw, hn, _⟩ := hS x hx
      obtain ⟨hj, hk⟩ := h x hx
      have h2 := tail_small hw hn hj
      have h3 := B_lower (k x) (n x - k x)
      rw [Nat.add_sub_cancel' hw.kn] at h3
      have h4 := Nat.mul_le_mul_left (n x - k x) hk
      have h5 := short_len (L := n x - k x) hN hH hNH (by omega)
      have := hw.ij; have := hw.jk; have := hw.kn
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      omega
    · have aux : ∀ x ∈ S, ∀ y ∈ S, i x = i y → j x = j y → n x - k x = n y - k y → ¬ x < y := by
        intro x hx y hy hi hj hL hlt
        obtain ⟨hw, -, -⟩ := hS x hx
        obtain ⟨hw', -, -⟩ := hS y hy
        have h2 := step_le hlt.le hw.lo hw'.hi
        have k1 := hw.kn
        have k2 := hw'.kn
        have h3 := B_shift (show k x ≤ k y by omega) (n x - k x)
        rw [Nat.add_sub_cancel' k1, hL, Nat.add_sub_cancel' k2] at h3
        have e1 := hw.eq
        have e2 := hw'.eq
        rw [hi, hj] at e1
        omega
      intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      have h1 := aux x hx y hy hxy.1 hxy.2.1 hxy.2.2
      have h2 := aux y hy x hx hxy.1.symm hxy.2.1.symm hxy.2.2.symm
      omega
  simp only [card_product, card_range] at h1
  calc #S ≤ _ := h1
    _ = _ := by ring

lemma card_small_j_near {N H : ℕ} {S : Finset ℕ} {n i j k : ℕ → ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hNH : N ≤ H ^ 7) (hS : Late N S n i j k)
    (h : ∀ x ∈ S, a (j x) ≤ N ^ 2 ∧ a (k x + 1) < N ^ 2 * H ^ 3 ∧ N ^ 2 * H ^ 3 < x) :
    #S ≤ N ^ 2 * (H ^ 4 + 1) := by
  classical
  set U := N ^ 2 * H ^ 3 with hU
  have hUpos : 0 < U := by positivity
  have hex : ∃ r, U ≤ a r := ⟨U, a_ge U⟩
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro h0
    have := Nat.find_spec hex
    rw [h0, greedy_zero] at this
    omega
  have hr1 : U ≤ a (r + 1) := by rw [← hr]; exact Nat.find_spec hex
  have hr2 : a r < U := not_le.1 (Nat.find_min hex (by omega))
  have h1 : #S ≤ #(range (H ^ 4 + 1) ×ˢ range (N ^ 2)) := by
    have hrn : ∀ x ∈ S, r ≤ n x := by
      intro x hx
      obtain ⟨hw, -, -⟩ := hS x hx
      have := greedy_strictMono.lt_iff_lt.1 ((hr2.trans (h x hx).2.2).trans hw.hi)
      omega
    apply card_le_card_of_injOn (fun x => (n x - r, x - a (n x) - 1))
    · intro x hx
      obtain ⟨hw, hn, hB⟩ := hS x hx
      obtain ⟨hj, hk, hx'⟩ := h x hx
      have h2 := tail_small hw hn hj
      have h3 := B_lower r (n x - r)
      rw [Nat.add_sub_cancel' (hrn x hx)] at h3
      have h4 := Nat.mul_le_mul_left (n x - r) hr1
      have hkr : k x < r + 1 := greedy_strictMono.lt_iff_lt.1
        (lt_of_lt_of_le ((a_lt (Nat.lt_succ_self _)).trans hk) hr1)
      have h6 := B_mono (show k x ≤ r by omega)
      have h5 := short_len (L := n x - r) hN hH hNH (by rw [← hU]; omega)
      have h7 := jump_le hn hB
      have := hw.lo; have := hw.hi
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      omega
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      have h1 := hrn x hx
      have h2 := hrn y hy
      have h3 : n x = n y := by omega
      have h4 := (hS x hx).1.lo
      have h5 := (hS y hy).1.lo
      rw [h3] at hxy h4
      omega
  simp only [card_product, card_range] at h1
  calc #S ≤ _ := h1
    _ = _ := by ring

/-- Points whose moving coordinate `m` has no successor within `H` are few. -/
lemma card_exceptional {N H : ℕ} (hH : 1 ≤ H) (hNH : N ≤ H ^ 7) {S E : Finset ℕ}
    (hES : E ⊆ S) (u : ℕ → ℕ × ℕ) (m : ℕ → ℕ)
    (hu : ∀ x ∈ S, (u x).1 < N ∧ (u x).2 < N ∧ m x < N)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, u x = u y → m x = m y → x = y)
    (hex : ∀ x ∈ E, ¬ ∃ y ∈ S, u y = u x ∧ m x < m y ∧ m y ≤ m x + H) :
    #E ≤ N ^ 2 * (H ^ 6 + 1) := by
  have h1 : #E ≤ #((range N ×ˢ range N) ×ˢ range (H ^ 6 + 1)) := by
    apply card_le_card_of_injOn (fun x => (u x, m x / H))
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := hu x (hES hx)
      have h4 : m x / H ≤ H ^ 6 := by
        apply Nat.div_le_of_le_mul
        calc m x ≤ H ^ 7 := by omega
          _ = H * H ^ 6 := by ring
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      omega
    · have aux : ∀ x ∈ E, ∀ y ∈ E, u x = u y → m x / H = m y / H → ¬ m x < m y := by
        intro x hx y hy h1 h2 h3
        refine hex x hx ⟨y, hES hy, h1.symm, h3, ?_⟩
        have h4 := Nat.div_add_mod (m x) H
        have h5 := Nat.div_add_mod (m y) H
        have h6 := Nat.mod_lt (m y) hH
        rw [h2] at h4
        omega
      intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      have h1 := aux x hx y hy hxy.1 hxy.2
      have h2 := aux y hy x hx hxy.1.symm hxy.2.symm
      exact hinj x (hES hx) y (hES hy) hxy.1 (by omega)
  simp only [card_product, card_range] at h1
  calc #E ≤ _ := h1
    _ = _ := by ring

/-- The list of centers `(B_{z+q} - B_z) / p`, rounded down. -/
noncomputable def center (e : ℕ × ℕ × ℕ) : ℕ := (B (e.1 + e.2.1) - B e.1) / e.2.2

/-- Double counting of common locations. -/
lemma card_common {N H W K : ℕ} (hW : 0 < W) (hK : W * N ≤ K ^ 2) (G : Finset ℕ)
    (i : ℕ → ℕ) (e e' : ℕ → ℕ × ℕ × ℕ) (hi : ∀ x ∈ G, i x < N)
    (he : ∀ x ∈ G, e x ∈ range N ×ˢ Icc 1 H ×ˢ Icc 1 H ∧ x ≤ center (e x) ∧ center (e x) < x + W)
    (he' : ∀ x ∈ G, e' x ∈ range N ×ˢ Icc 1 H ×ˢ Icc 1 H ∧
      x ≤ center (e' x) ∧ center (e' x) < x + W)
    (hinj : ∀ x ∈ G, ∀ y ∈ G, i x = i y → (e x).1 = (e y).1 → (e' x).1 = (e' y).1 → x = y) :
    #G ≤ K * (2 * (N * H ^ 2)) := by
  classical
  set T := range N ×ˢ Icc 1 H ×ˢ Icc 1 H with hT
  set M := G.image (· / W) with hM
  let r : ℕ → ℕ × ℕ × ℕ → Prop := fun b t => center t / W = b ∨ center t / W = b + 1
  have hcenter : ∀ x c, x ≤ c → c < x + W → c / W = x / W ∨ c / W = x / W + 1 := by
    intro x c h1 h2
    have h3 : x / W ≤ c / W := Nat.div_le_div_right h1
    have h4 : c / W ≤ (x + W) / W := Nat.div_le_div_right h2.le
    rw [Nat.add_div_right _ hW] at h4
    omega
  have hbin : ∀ b ∈ M, #{x ∈ G | x / W = b} ≤ K * #(T.filter (r b)) := by
    intro b _
    have c1 : #{x ∈ G | x / W = b} ≤ W := by
      have : {x ∈ G | x / W = b} ⊆ Ico (b * W) (b * W + W) := by
        intro x hx
        rw [mem_filter] at hx
        rw [mem_Ico]
        have h4 := Nat.div_add_mod x W
        have h6 := Nat.mod_lt x hW
        rw [hx.2, mul_comm] at h4
        omega
      simpa using card_le_card this
    have c2 : #{x ∈ G | x / W = b} ≤ N * (#(T.filter (r b)) * #(T.filter (r b))) := by
      have : #{x ∈ G | x / W = b} ≤
          #(range N ×ˢ T.filter (r b) ×ˢ T.filter (r b)) := by
        apply card_le_card_of_injOn (fun x => (i x, e x, e' x))
        · intro x hx
          rw [mem_coe, mem_filter] at hx
          obtain ⟨hx, hb⟩ := hx
          have h1 := he x hx
          have h2 := he' x hx
          have h3 := hcenter x _ h1.2.1 h1.2.2
          have h4 := hcenter x _ h2.2.1 h2.2.2
          rw [hb] at h3 h4
          rw [mem_coe, mem_product, mem_product]
          exact ⟨mem_range.2 (hi x hx), mem_filter.2 ⟨h1.1, h3⟩, mem_filter.2 ⟨h2.1, h4⟩⟩
        · intro x hx y hy hxy
          rw [mem_coe, mem_filter] at hx hy
          simp only [Prod.mk.injEq] at hxy
          exact hinj x hx.1 y hy.1 hxy.1 (by rw [hxy.2.1]) (by rw [hxy.2.2])
      simpa only [card_product, card_range] using this
    set L := #(T.filter (r b))
    set g := #{x ∈ G | x / W = b}
    by_contra hc
    have hc : K * L < g := not_le.1 hc
    have h1 : K * L < N * (L * L) := hc.trans_le c2
    have h2 : K < N * L := by
      by_contra h
      have := Nat.mul_le_mul_right L (not_lt.1 h)
      have e1 : N * L * L = N * (L * L) := by ring
      omega
    have h3 : K * K ≤ K * (N * L) := Nat.mul_le_mul_left K h2.le
    have h4 : K * (N * L) = N * (K * L) := by ring
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h] at h2; omega
      · exact h
    have h5 : N * (K * L) < N * W := Nat.mul_lt_mul_of_pos_left (by omega) hNpos
    have h6 : K ^ 2 = K * K := by ring
    have h7 : W * N = N * W := by ring
    omega
  have h1 : #G = ∑ b ∈ M, #{x ∈ G | x / W = b} :=
    card_eq_sum_card_fiberwise fun x hx => mem_coe.2 (mem_image_of_mem _ hx)
  have h2 : ∑ b ∈ M, #(T.filter (r b)) ≤ 2 * #T := by
    have h3 : ∑ b ∈ M, #(T.filter (r b)) = ∑ t ∈ T, #(M.filter fun b => r b t) :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    rw [h3]
    calc _ ≤ ∑ t ∈ T, 2 := by
          apply sum_le_sum
          intro t _
          have : (M.filter fun b => r b t) ⊆ {center t / W, center t / W - 1} := by
            intro b hb
            have := (mem_filter.1 hb).2
            simp only [mem_insert, mem_singleton]
            rcases this with h | h <;> omega
          exact (card_le_card this).trans card_le_two
      _ = 2 * #T := by rw [sum_const, smul_eq_mul, mul_comm]
  have h4 : #T = N * H ^ 2 := by
    rw [hT]; simp only [card_product, card_range, Nat.card_Icc]
    rw [Nat.add_sub_cancel]; ring
  rw [h1]
  calc _ ≤ ∑ b ∈ M, K * #(T.filter (r b)) := sum_le_sum hbin
    _ = K * ∑ b ∈ M, #(T.filter (r b)) := by rw [mul_sum]
    _ ≤ K * (2 * #T) := Nat.mul_le_mul_left K h2
    _ = _ := by rw [h4]

lemma card_large_j {N H : ℕ} {S : Finset ℕ} {n i j k : ℕ → ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H)
    (hNH : N ≤ H ^ 7) (hS : Late N S n i j k) (h : ∀ x ∈ S, N ^ 2 < a (j x)) :
    #S ≤ 2 * (N ^ 2 * (H ^ 6 + 1)) + 2 * H ^ 11 * (2 * (N * H ^ 2)) := by
  classical
  let P1 : ℕ → Prop := fun x => ∃ y ∈ S, (i y, k y) = (i x, k x) ∧ j x < j y ∧ j y ≤ j x + H
  let P2 : ℕ → Prop := fun x => ∃ y ∈ S, (i y, j y) = (i x, j x) ∧ k x < k y ∧ k y ≤ k x + H
  have hlt : ∀ x ∈ S, i x < N ∧ j x < N ∧ k x < N := by
    intro x hx
    obtain ⟨hw, hn, -⟩ := hS x hx
    have := hw.ij; have := hw.jk; have := hw.kn
    omega
  have huniq : ∀ x ∈ S, ∀ y ∈ S, i x = i y → j x = j y → k x = k y → x = y := by
    intro x hx y hy h1 h2 h3
    have hw := (hS x hx).1
    rw [h1, h2, h3] at hw
    exact witness_unique hw (hS y hy).1
  have e1 : #(S.filter fun x => ¬ P1 x) ≤ N ^ 2 * (H ^ 6 + 1) := by
    apply card_exceptional hH hNH (filter_subset _ _) (fun x => (i x, k x)) j
    · intro x hx
      have := hlt x hx
      exact ⟨this.1, this.2.2, this.2.1⟩
    · intro x hx y hy h1 h2
      simp only [Prod.mk.injEq] at h1
      exact huniq x hx y hy h1.1 h2 h1.2
    · intro x hx
      exact (mem_filter.1 hx).2
  have e2 : #(S.filter fun x => ¬ P2 x) ≤ N ^ 2 * (H ^ 6 + 1) := by
    apply card_exceptional hH hNH (filter_subset _ _) (fun x => (i x, j x)) k
    · intro x hx
      exact hlt x hx
    · intro x hx y hy h1 h2
      simp only [Prod.mk.injEq] at h1
      exact huniq x hx y hy h1.1 h1.2 h2
    · intro x hx
      exact (mem_filter.1 hx).2
  have e3 : #(S.filter fun x => P1 x ∧ P2 x) ≤ 2 * H ^ 11 * (2 * (N * H ^ 2)) := by
    have c1 : ∀ x ∈ S.filter (fun x => P1 x ∧ P2 x), ∃ e : ℕ × ℕ × ℕ, e.1 = j x ∧
        e ∈ range N ×ˢ Icc 1 H ×ˢ Icc 1 H ∧ x ≤ center e ∧ center e < x + 3 * H * N ^ 2 := by
      intro x hx
      obtain ⟨hx, ⟨y, hy, h1, h2, h3⟩, -⟩ := mem_filter.1 hx
      simp only [Prod.mk.injEq] at h1
      obtain ⟨hw, hn, hB⟩ := hS x hx
      obtain ⟨hw', hn', hB'⟩ := hS y hy
      have e1 := hw.eq
      have e2 := hw'.eq
      rw [h1.1, h1.2] at e2
      have hjy : j x + (j y - j x) = j y := by omega
      obtain ⟨p, p1, p2, p3, p4⟩ := neighbor (N := N) (H := H) (z := j x) (q := j y - j x)
        hw.lo hw.hi hw'.lo hw'.hi hB hn' hn (hw.jk.trans hw.kn) (by omega) (by omega)
        (by rw [hjy]; exact h y hy) (by rw [hjy]; omega)
      refine ⟨(j x, j y - j x, p), rfl, ?_, p3, p4⟩
      have := hlt x hx
      simp only [mem_product, mem_range, mem_Icc]
      omega
    have c2 : ∀ x ∈ S.filter (fun x => P1 x ∧ P2 x), ∃ e : ℕ × ℕ × ℕ, e.1 = k x ∧
        e ∈ range N ×ˢ Icc 1 H ×ˢ Icc 1 H ∧ x ≤ center e ∧ center e < x + 3 * H * N ^ 2 := by
      intro x hx
      obtain ⟨hx, -, ⟨y, hy, h1, h2, h3⟩⟩ := mem_filter.1 hx
      simp only [Prod.mk.injEq] at h1
      obtain ⟨hw, hn, hB⟩ := hS x hx
      obtain ⟨hw', hn', hB'⟩ := hS y hy
      have e1 := hw.eq
      have e2 := hw'.eq
      rw [h1.1, h1.2] at e2
      have hjy : k x + (k y - k x) = k y := by omega
      obtain ⟨p, p1, p2, p3, p4⟩ := neighbor (N := N) (H := H) (z := k x) (q := k y - k x)
        hw.lo hw.hi hw'.lo hw'.hi hB hn' hn hw.kn (by omega) (by omega)
        (by rw [hjy]; exact (h y hy).trans_le (a_mono hw'.jk)) (by rw [hjy]; omega)
      refine ⟨(k x, k y - k x, p), rfl, ?_, p3, p4⟩
      have := hlt x hx
      simp only [mem_product, mem_range, mem_Icc]
      omega
    choose! e he using c1
    choose! e' he' using c2
    have hK : 3 * H * N ^ 2 * N ≤ (2 * H ^ 11) ^ 2 := by
      calc 3 * H * N ^ 2 * N = 3 * H * N ^ 3 := by ring
        _ ≤ 3 * H * (H ^ 7) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNH 3)
        _ = 3 * H ^ 22 := by ring
        _ ≤ 4 * H ^ 22 := by omega
        _ = _ := by ring
    apply card_common (by positivity) hK _ i e e'
    · intro x hx
      exact (hlt x (mem_filter.1 hx).1).1
    · intro x hx
      exact (he x hx).2
    · intro x hx
      exact (he' x hx).2
    · intro x hx y hy h1 h2 h3
      rw [(he x hx).1, (he y hy).1] at h2
      rw [(he' x hx).1, (he' y hy).1] at h3
      exact huniq x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h1 h2 h3
  have hcov : S ⊆ (S.filter fun x => ¬ P1 x) ∪ ((S.filter fun x => ¬ P2 x) ∪
      (S.filter fun x => P1 x ∧ P2 x)) := by
    intro x hx
    simp only [mem_union, mem_filter, hx, true_and]
    by_cases h1 : P1 x
    · by_cases h2 : P2 x
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  have h1 := card_le_card hcov
  have h2 := card_union_le (S.filter fun x => ¬ P1 x) ((S.filter fun x => ¬ P2 x) ∪
      (S.filter fun x => P1 x ∧ P2 x))
  have h3 := card_union_le (S.filter fun x => ¬ P2 x) (S.filter fun x => P1 x ∧ P2 x)
  omega

/-- The main estimate in integer form: if `1 ≤ N ≤ H^7` then `a_N ≤ a_{s(N)} + 14 H^20`. -/
theorem greedy_after_crossing_nat {N H : ℕ} (hN : 1 ≤ N) (hNH : N ≤ H ^ 7) :
    a N ≤ a (crossing N) + 14 * H ^ 20 := by
  classical
  have hH : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h | h
    · rw [h] at hNH; simp at hNH; omega
    · exact h
  choose! n i j k hW using fun x (hx : x ∉ Set.range greedy) => rejected_witness hx
  set R := (Ioo (a (crossing N)) (a N)).filter (fun x => x ∉ Set.range greedy) with hR
  have hlate : Late N R n i j k := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    rw [mem_Ioo] at hx1
    have hw := hW x hx2
    have h1 : n x < N := greedy_strictMono.lt_iff_lt.1 (hw.lo.trans hx1.2)
    have h2 : crossing N < n x + 1 := greedy_strictMono.lt_iff_lt.1 (hx1.1.trans hw.hi)
    exact ⟨hw, h1, by simpa using lt_of_crossing_lt h2 h1⟩
  have h1 : Ioo (a (crossing N)) (a N) ⊆ (Ico 1 N).image greedy ∪ R := by
    intro x hx
    by_cases h : x ∈ Set.range greedy
    · obtain ⟨m, rfl⟩ := h
      have h1 := greedy_strictMono.lt_iff_lt.1 (mem_Ioo.1 hx).2
      have h2 := greedy_strictMono.lt_iff_lt.1 (mem_Ioo.1 hx).1
      exact mem_union_left _ (mem_image_of_mem _ (mem_Ico.2 ⟨by omega, h1⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : #((Ico 1 N).image greedy) ≤ N - 1 := card_image_le.trans (by simp)
  rw [Nat.card_Ioo] at h2
  set U := N ^ 2 * H ^ 3 with hU
  set R2 := R.filter fun x => a (j x) ≤ N ^ 2 ∧ U ≤ a (k x + 1) with hR2
  set R3 := R.filter fun x => a (j x) ≤ N ^ 2 ∧ a (k x + 1) < U ∧ U < x with hR3
  set R4 := R.filter fun x => N ^ 2 < a (j x) with hR4
  have hcov : R ⊆ Icc 1 U ∪ (R2 ∪ (R3 ∪ R4)) := by
    intro x hx
    have h5 := (mem_Ioo.1 (mem_filter.1 hx).1).1
    simp only [mem_union, mem_Icc, hR2, hR3, hR4, mem_filter, hx, true_and]
    omega
  have g1 := card_le_card hcov
  have g2 := card_union_le (Icc 1 U) (R2 ∪ (R3 ∪ R4))
  have g3 := card_union_le R2 (R3 ∪ R4)
  have g4 := card_union_le R3 R4
  have f2 : #R2 ≤ N ^ 2 * (H ^ 4 + 1) :=
    card_small_j_far hN hH hNH (hlate.mono (filter_subset _ _)) fun x hx => (mem_filter.1 hx).2
  have f3 : #R3 ≤ N ^ 2 * (H ^ 4 + 1) :=
    card_small_j_near hN hH hNH (hlate.mono (filter_subset _ _)) fun x hx => (mem_filter.1 hx).2
  have f4 := card_large_j hN hH hNH (S := R4) (hlate.mono (filter_subset _ _))
    fun x hx => (mem_filter.1 hx).2
  rw [Nat.card_Icc] at g2
  have q0 : N ^ 2 ≤ H ^ 14 := by
    calc N ^ 2 ≤ (H ^ 7) ^ 2 := Nat.pow_le_pow_left hNH 2
      _ = _ := by ring
  have pw : ∀ m, m ≤ 20 → H ^ m ≤ H ^ 20 := fun m hm => Nat.pow_le_pow_right hH hm
  have q1 : U ≤ H ^ 20 := by
    calc U ≤ H ^ 14 * H ^ 3 := Nat.mul_le_mul_right _ q0
      _ = H ^ 17 := by ring
      _ ≤ _ := pw _ (by norm_num)
  have q2 : N ^ 2 * (H ^ 4 + 1) ≤ 2 * H ^ 20 := by
    calc N ^ 2 * (H ^ 4 + 1) ≤ H ^ 14 * (H ^ 4 + 1) := Nat.mul_le_mul_right _ q0
      _ = H ^ 18 + H ^ 14 := by ring
      _ ≤ _ := by have := pw 18 (by norm_num); have := pw 14 (by norm_num); omega
  have q3 : N ^ 2 * (H ^ 6 + 1) ≤ 2 * H ^ 20 := by
    calc N ^ 2 * (H ^ 6 + 1) ≤ H ^ 14 * (H ^ 6 + 1) := Nat.mul_le_mul_right _ q0
      _ = H ^ 20 + H ^ 14 := by ring
      _ ≤ _ := by have := pw 14 (by norm_num); omega
  have q4 : 2 * H ^ 11 * (2 * (N * H ^ 2)) ≤ 4 * H ^ 20 := by
    calc 2 * H ^ 11 * (2 * (N * H ^ 2)) = N * (4 * H ^ 13) := by ring
      _ ≤ H ^ 7 * (4 * H ^ 13) := Nat.mul_le_mul_right _ hNH
      _ = _ := by ring
  have q5 : N ≤ H ^ 20 := hNH.trans (pw 7 (by norm_num))
  have q6 : 1 ≤ H ^ 20 := Nat.one_le_pow _ _ hH
  -- the case split gives `1 + 1 + 4 + 8` multiples of `H^20`
  omega

/-! ## The main estimate -/

/-- **Main estimate (1).** `a_N - a_{s(N)} ≤ 14 * 2^20 * N^{20/7}` for every `N`. -/
theorem greedy_after_crossing (N : ℕ) :
    (a N : ℝ) - a (crossing N) ≤ 14 * 2 ^ 20 * (N : ℝ) ^ (20 / 7 : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    have : crossing 0 = 0 := Nat.le_zero.1 (crossing_le 0)
    rw [this]; simp
  · have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    set u : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with hu
    have hu1 : 1 ≤ u := Real.one_le_rpow hNr (by norm_num)
    have hu7 : u ^ 7 = N := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hu20 : u ^ 20 = (N : ℝ) ^ (20 / 7 : ℝ) := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    set H := ⌈u⌉₊ with hH
    have h1 : u ≤ H := Nat.le_ceil u
    have h2 : (H : ℝ) ≤ 2 * u := by
      have := Nat.ceil_lt_add_one (show 0 ≤ u by linarith)
      linarith
    have h3 : N ≤ H ^ 7 := by
      have : (N : ℝ) ≤ (H : ℝ) ^ 7 := by
        rw [← hu7]; exact pow_le_pow_left₀ (by linarith) h1 7
      exact_mod_cast this
    have h4 : (a N : ℝ) ≤ a (crossing N) + 14 * (H : ℝ) ^ 20 := by
      exact_mod_cast greedy_after_crossing_nat hN h3
    have h5 : (H : ℝ) ^ 20 ≤ 2 ^ 20 * u ^ 20 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 20
    rw [← hu20]
    linarith

/-! ## The subsequence bound -/

open Filter Topology Asymptotics

lemma crossing_half (h : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) atTop atTop) :
    ∀ᶠ N : ℕ in atTop, crossing N ≤ N / 2 := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h.eventually_ge_atTop 1000)
  refine eventually_atTop.2 ⟨4 * M + 8, fun N hN => ?_⟩
  by_contra hc
  have h1 := B_crossing N
  set m := N / 4 with hm
  have h2 : B (m + m) ≤ B (crossing N - 1) := B_mono (by omega)
  have h3 := B_lower m m
  have h4 : 1000 * (m + 1) ^ 2 ≤ a (m + 1) := by
    have h5 := hM (m + 1) (by omega)
    rw [le_div_iff₀ (by positivity)] at h5
    exact_mod_cast h5
  have h5 : N ^ 3 ≤ (4 * (m + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h6 : m * (1000 * (m + 1) ^ 2) ≤ m * a (m + 1) := Nat.mul_le_mul_left m h4
  have h7 : (m + 1) * (500 * (m + 1) ^ 2) ≤ (2 * m) * (500 * (m + 1) ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h8 : (4 * (m + 1)) ^ 3 = 64 * ((m + 1) * (m + 1) ^ 2) := by ring
  have h9 : (m + 1) * (500 * (m + 1) ^ 2) = 500 * ((m + 1) * (m + 1) ^ 2) := by ring
  have h10 : (2 * m) * (500 * (m + 1) ^ 2) = m * (1000 * (m + 1) ^ 2) := by ring
  have h11 : 0 < (m + 1) * (m + 1) ^ 2 := by positivity
  omega

/-- If `a_n / n^2 → ∞` then `a_n = O(n^{20/7})` at every index. -/
theorem greedy_isBigO_of_superquadratic
    (h : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) atTop atTop) :
    (fun n : ℕ => (a n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (20 / 7 : ℝ) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (crossing_half h)
  set C : ℝ := 14 * 2 ^ 20 with hC
  have key : ∀ N : ℕ, (a N : ℝ) ≤ a (M + 1) + 2 * C * (N : ℝ) ^ (20 / 7 : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have hpos : 0 ≤ (N : ℝ) ^ (20 / 7 : ℝ) := by positivity
      rcases Nat.lt_or_ge N (M + 1) with h1 | h1
      · have : (a N : ℝ) ≤ a (M + 1) := by exact_mod_cast a_mono h1.le
        have : 0 ≤ 2 * C * (N : ℝ) ^ (20 / 7 : ℝ) := by positivity
        linarith
      · have h2 := greedy_after_crossing N
        have h3 : (a (crossing N) : ℝ) ≤ a (N / 2) := by exact_mod_cast a_mono (hM N (by omega))
        have h4 := ih (N / 2) (by omega)
        have h5 : ((N / 2 : ℕ) : ℝ) ^ (20 / 7 : ℝ) ≤ (N : ℝ) ^ (20 / 7 : ℝ) / 2 := by
          calc ((N / 2 : ℕ) : ℝ) ^ (20 / 7 : ℝ) ≤ ((N : ℝ) * (1 / 2)) ^ (20 / 7 : ℝ) := by
                apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
                have := @Nat.cast_div_le ℝ _ _ _ N 2
                push_cast at this; linarith
            _ = (N : ℝ) ^ (20 / 7 : ℝ) * (1 / 2 : ℝ) ^ (20 / 7 : ℝ) :=
                Real.mul_rpow (by positivity) (by norm_num)
            _ ≤ (N : ℝ) ^ (20 / 7 : ℝ) * (1 / 2 : ℝ) ^ (1 : ℝ) := by
                apply mul_le_mul_of_nonneg_left _ hpos
                exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
            _ = _ := by rw [Real.rpow_one]; ring
        have h6 : 2 * C * ((N / 2 : ℕ) : ℝ) ^ (20 / 7 : ℝ) ≤ 2 * C * ((N : ℝ) ^ (20 / 7 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        linarith
  apply IsBigO.of_bound (a (M + 1) + 2 * C)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (20 / 7 : ℝ) := Real.one_le_rpow hn' (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h2 := key n
  have h3 : (a (M + 1) : ℝ) * 1 ≤ a (M + 1) * (n : ℝ) ^ (20 / 7 : ℝ) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- Along some infinite subsequence of indices, `a_n = O(n^{20/7})`. -/
theorem greedy_subsequence_bound :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (fun m : ℕ => (a (φ m) : ℝ)) =O[atTop] fun m : ℕ => (φ m : ℝ) ^ (20 / 7 : ℝ) := by
  by_cases h : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) atTop atTop
  · exact ⟨id, strictMono_id, greedy_isBigO_of_superquadratic h⟩
  · rw [tendsto_atTop] at h
    push Not at h
    obtain ⟨M, hM⟩ := h
    have h2 := hM.and_eventually (eventually_ge_atTop 1)
    obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop h2
    refine ⟨φ, hφ, IsBigO.of_bound M (Eventually.of_forall fun m => ?_)⟩
    obtain ⟨h3, h4⟩ := hb m
    have h5 : (1 : ℝ) ≤ φ m := by exact_mod_cast h4
    have h6 : (a (φ m) : ℝ) < M * (φ m : ℝ) ^ 2 := by
      rw [← div_lt_iff₀ (by positivity)]; exact h3
    have hM0 : 0 < M := by
      by_contra hc
      have : M * (φ m : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)
      have : (0 : ℝ) ≤ a (φ m) := by positivity
      linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    refine h6.le.trans (mul_le_mul_of_nonneg_left ?_ hM0.le)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h5 (by norm_num)

/-! ## Terms and jumps -/

/-- `a_n = o(n^3)` if and only if `d_n = a_n - a_{n-1} = o(n^3)`. -/
theorem greedy_isLittleO_cubic_iff :
    (fun n : ℕ => (a n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 3) ↔
      (fun n : ℕ => (a n : ℝ) - a (n - 1)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 3) := by
  have hd : ∀ n : ℕ, (a (n - 1) : ℝ) ≤ a n := fun n => by exact_mod_cast a_mono (Nat.sub_le n 1)
  constructor
  · intro h
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) h
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hd n)), Real.norm_of_nonneg (by positivity)]
    have : (0 : ℝ) ≤ a (n - 1) := by positivity
    linarith
  · intro h
    rw [isLittleO_iff] at h ⊢
    intro η hη
    set K : ℝ := 8 / η + 1 with hK
    have hKpos : 0 < K := by positivity
    set ε : ℝ := η / (8 * K) with hε
    have hεpos : 0 < ε := by positivity
    have hεK : K * ε = η / 8 := by rw [hε]; field_simp
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h hεpos)
    have t1 : Tendsto (fun N : ℕ => (N : ℝ) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have t2 : ∀ᶠ N : ℕ in atTop, 14 * 2 ^ 20 * (N : ℝ) ^ (20 / 7 : ℝ) ≤ η / 2 * (N : ℝ) ^ 3 := by
      have h1 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 7 by norm_num)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (14 * 2 ^ 20 / (η / 2))
      filter_upwards [h1, eventually_ge_atTop 1] with N hN hN1
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
      have hN : 14 * 2 ^ 20 / (η / 2) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := hN
      rw [div_le_iff₀ (by positivity)] at hN
      have e : (N : ℝ) ^ (1 / 7 : ℝ) * (N : ℝ) ^ (20 / 7 : ℝ) = (N : ℝ) ^ 3 := by
        rw [← Real.rpow_add hN0, ← Real.rpow_natCast]; norm_num
      calc 14 * 2 ^ 20 * (N : ℝ) ^ (20 / 7 : ℝ)
          ≤ (N : ℝ) ^ (1 / 7 : ℝ) * (η / 2) * (N : ℝ) ^ (20 / 7 : ℝ) :=
            mul_le_mul_of_nonneg_right hN (by positivity)
        _ = η / 2 * ((N : ℝ) ^ (1 / 7 : ℝ) * (N : ℝ) ^ (20 / 7 : ℝ)) := by ring
        _ = _ := by rw [e]
    have t3 : ∀ᶠ N : ℕ in atTop, (a n₀ : ℝ) ≤ ε * (N : ℝ) ^ 3 :=
      (t1.const_mul_atTop hεpos).eventually_ge_atTop _
    filter_upwards [t2, t3, eventually_ge_atTop 1] with N h1 h2 h3
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    by_contra hc
    have hc : η * (N : ℝ) ^ 3 < a N := not_le.1 hc
    have hNpos : (0 : ℝ) < N := by exact_mod_cast h3
    set Q : ℝ := (N : ℝ) ^ 3 with hQ
    have hQpos : 0 < Q := by positivity
    have hjump : ∀ t, t + 1 ≤ N → (a (t + 1) : ℝ) ≤ a t + ε * Q := by
      intro t ht
      rcases Nat.lt_or_ge (t + 1) n₀ with h4 | h4
      · have h5 : (a (t + 1) : ℝ) ≤ a n₀ := by exact_mod_cast a_mono h4.le
        have : (0 : ℝ) ≤ a t := by positivity
        linarith
      · have h5 := hn₀ (t + 1) h4
        rw [Real.norm_of_nonneg (sub_nonneg.2 (hd _)), Real.norm_of_nonneg (by positivity),
          Nat.add_sub_cancel] at h5
        have h6 : ((t + 1 : ℕ) : ℝ) ^ 3 ≤ Q :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) 3
        have h7 := mul_le_mul_of_nonneg_left h6 hεpos.le
        linarith
    set s := crossing N with hs
    have hsN : s ≤ N := crossing_le N
    have h4 := greedy_after_crossing N
    have h5 : η / 2 * Q < a s := by linarith
    classical
    have hex : ∃ r, η / 4 * Q ≤ a r := ⟨s, by nlinarith⟩
    have hle : Nat.find hex ≤ s := Nat.find_min' hex (by nlinarith)
    obtain ⟨g, hg⟩ : ∃ g, Nat.find hex = g + 1 := by
      apply Nat.exists_eq_succ_of_ne_zero
      intro h0
      have h6 := Nat.find_spec hex
      rw [h0, greedy_zero] at h6
      have : 0 < η / 4 * Q := by positivity
      simp at h6; linarith
    have g1 : η / 4 * Q ≤ a (g + 1) := by rw [← hg]; exact Nat.find_spec hex
    have g2 : (a g : ℝ) < η / 4 * Q := not_le.1 (Nat.find_min hex (by omega))
    obtain ⟨v, hv⟩ : ∃ v, s = g + v + 1 := ⟨s - g - 1, by omega⟩
    have g3 : v * a (g + 1) ≤ 2 * N ^ 3 := by
      have h6 := B_lower g v
      have h7 := B_crossing N
      rw [← hs, hv, Nat.add_sub_cancel] at h7
      omega
    have g4 : (v : ℝ) * a (g + 1) ≤ 2 * Q := by rw [hQ]; exact_mod_cast g3
    have g5 : (v : ℝ) ≤ 8 / η := by
      have h6 : (v : ℝ) * (η / 4 * Q) ≤ 2 * Q :=
        (mul_le_mul_of_nonneg_left g1 (by positivity)).trans g4
      rw [le_div_iff₀ hη]
      have h7 : ((v : ℝ) * η) * Q ≤ 8 * Q := by nlinarith
      exact le_of_mul_le_mul_right h7 hQpos
    have g6 : ∀ w, g + w ≤ N → (a (g + w) : ℝ) ≤ a g + w * (ε * Q) := by
      intro w
      induction w with
      | zero => intro _; simp
      | succ w ih =>
        intro hw
        have h6 := ih (by omega)
        have h7 := hjump (g + w) (by omega)
        rw [← add_assoc]; push_cast; linarith
    have g7 := g6 (v + 1) (by omega)
    rw [← add_assoc, ← hv] at g7
    have g8 : ((v + 1 : ℕ) : ℝ) * (ε * Q) ≤ K * (ε * Q) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast; linarith
    have g9 : K * (ε * Q) = η / 8 * Q := by rw [← mul_assoc, hεK]
    have : 0 < η * Q := by positivity
    linarith

/-! ## The logarithmic average -/

/-- The value `a_N / N^3` at `N = 2^m`. -/
noncomputable def dyadicRatio (m : ℕ) : ℝ := (a (2 ^ m) : ℝ) / ((2 : ℝ) ^ m) ^ 3

lemma dyadicRatio_nonneg (m : ℕ) : 0 ≤ dyadicRatio m := by unfold dyadicRatio; positivity

/-- Bound for `a_{s(N)}` at `N = 2^m` when a large value has appeared at `P = 2^p`. -/
lemma dyadic_crossing {p m q : ℕ} (hpm : p ≤ m) (hmq : m ≤ q) (hq : 4 * q ≤ 5 * p)
    (hbig : 2 ^ (5 * p) ≤ a (2 ^ p) ^ 2) :
    ∃ X Y : ℕ, a (crossing (2 ^ m)) ≤ X + Y ∧ X * 2 ^ (m - p) ≤ 8 * (2 ^ m) ^ 3 ∧
      Y * 2 ^ (q - m) ≤ 64 * (2 ^ m) ^ 3 := by
  set P := 2 ^ p with hP
  set N := 2 ^ m with hN
  set s := crossing N with hs
  set y := s - P with hy
  have hPpos : 0 < P := by positivity
  have hNpos : 0 < N := by positivity
  have h1 : y * a P ≤ 2 * N ^ 3 := by
    rcases Nat.lt_or_ge P s with h | h
    · have h2 := B_lower (P - 1) (s - P)
      have h3 := B_crossing N
      rw [Nat.sub_add_cancel hPpos, show P - 1 + (s - P) = s - 1 by omega] at h2
      rw [← hs] at h3
      rw [← hy] at h2
      omega
    · have : y = 0 := by omega
      rw [this]; omega
  have h2 : y ^ 2 * 2 ^ (5 * p) ≤ 4 * 2 ^ (6 * m) := by
    calc y ^ 2 * 2 ^ (5 * p) ≤ y ^ 2 * a P ^ 2 := Nat.mul_le_mul_left _ hbig
      _ = (y * a P) ^ 2 := by ring
      _ ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = _ := by rw [hN]; ring
  -- cube, then take square roots
  have h3 : y ^ 3 * 2 ^ (6 * q) ≤ 8 * 2 ^ (9 * m) := by
    have h4 : (y ^ 3 * 2 ^ (6 * q)) ^ 2 ≤ (8 * 2 ^ (9 * m)) ^ 2 := by
      calc (y ^ 3 * 2 ^ (6 * q)) ^ 2 = y ^ 6 * 2 ^ (12 * q) := by ring
        _ ≤ y ^ 6 * 2 ^ (15 * p) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = (y ^ 2 * 2 ^ (5 * p)) ^ 3 := by ring
        _ ≤ (4 * 2 ^ (6 * m)) ^ 3 := Nat.pow_le_pow_left h2 3
        _ = _ := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h4
  have h5 : y ^ 3 * 2 ^ (q - m) ≤ 8 * N ^ 3 := by
    have h6 : 2 ^ (6 * m) * (y ^ 3 * 2 ^ (6 * (q - m))) ≤ 2 ^ (6 * m) * (8 * N ^ 3) := by
      calc 2 ^ (6 * m) * (y ^ 3 * 2 ^ (6 * (q - m)))
          = y ^ 3 * 2 ^ (6 * m + 6 * (q - m)) := by rw [pow_add]; ring
        _ = y ^ 3 * 2 ^ (6 * q) := by rw [show 6 * m + 6 * (q - m) = 6 * q by omega]
        _ ≤ _ := h3
        _ = _ := by rw [hN]; ring
    have h7 := Nat.le_of_mul_le_mul_left h6 (by positivity)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))).trans h7
  have h6 : P ^ 3 * 2 ^ (m - p) ≤ N ^ 3 := by
    calc P ^ 3 * 2 ^ (m - p) ≤ P ^ 3 * 2 ^ (3 * (m - p)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ (3 * p + 3 * (m - p)) := by rw [pow_add, hP]; ring
      _ = 2 ^ (3 * m) := by rw [show 3 * p + 3 * (m - p) = 3 * m by omega]
      _ = _ := by rw [hN]; ring
  refine ⟨8 * P ^ 3, 8 * y ^ 3, ?_, ?_, ?_⟩
  · have h7 := greedy_le_cubic s
    have h8 : s ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
    have h9 : s ^ 3 ≤ (P + y) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h10 := add_pow_le (Nat.zero_le P) (Nat.zero_le y) 3
    norm_num at h10
    omega
  · calc 8 * P ^ 3 * 2 ^ (m - p) = 8 * (P ^ 3 * 2 ^ (m - p)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 8 h6
  · calc 8 * y ^ 3 * 2 ^ (q - m) = 8 * (y ^ 3 * 2 ^ (q - m)) := by ring
      _ ≤ 8 * (8 * N ^ 3) := Nat.mul_le_mul_left 8 h5
      _ = _ := by ring

/-- The ratio `2^{-1/7}`. -/
noncomputable def tau : ℝ := (2 : ℝ) ^ (-(1 / 7) : ℝ)

lemma tau_pos : 0 < tau := by unfold tau; positivity
lemma tau_lt_one : tau < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma tau_seven : tau ^ 7 = 1 / 2 := by
  unfold tau
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma tau_sq : 1 / 2 ≤ tau ^ 2 := by
  rw [← tau_seven]
  exact pow_le_pow_of_le_one tau_pos.le tau_lt_one.le (by norm_num)

lemma rpow_dyadic (m : ℕ) :
    (((2 ^ m : ℕ) : ℝ)) ^ (20 / 7 : ℝ) = tau ^ m * ((2 : ℝ) ^ m) ^ 3 := by
  unfold tau
  push_cast
  rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast _ 3,
    ← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

lemma sum_geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f S) : ∑ m ∈ S, r ^ f m ≤ (1 - r)⁻¹ := by
  classical
  rw [← Finset.sum_image (f := fun m => r ^ m) (g := f) hf, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => pow_nonneg h0 _

lemma small_ratio {m : ℕ} (h : a (2 ^ m) ^ 2 < 2 ^ (5 * m)) : dyadicRatio m ≤ tau ^ m := by
  have h1 : (a (2 ^ m) : ℝ) ^ 2 ≤ 2 ^ (5 * m) := by exact_mod_cast h.le
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  apply (pow_le_pow_iff_left₀ (dyadicRatio_nonneg m) (pow_nonneg tau_pos.le m)
    (two_ne_zero)).1
  calc dyadicRatio m ^ 2 = (a (2 ^ m) : ℝ) ^ 2 / ((2 : ℝ) ^ m) ^ 6 := by
        unfold dyadicRatio; rw [div_pow]; ring
    _ ≤ 2 ^ (5 * m) / ((2 : ℝ) ^ m) ^ 6 := by gcongr
    _ = (1 / 2) ^ m := by
        rw [div_eq_iff (by positivity), one_div, inv_pow, eq_comm, inv_mul_eq_iff_eq_mul₀ hp.ne']
        ring
    _ ≤ (tau ^ 2) ^ m := pow_le_pow_left₀ (by norm_num) tau_sq m
    _ = _ := by ring

lemma large_ratio {p m q : ℕ} (hpm : p ≤ m) (hmq : m ≤ q) (hq : 4 * q ≤ 5 * p)
    (hbig : 2 ^ (5 * p) ≤ a (2 ^ p) ^ 2) :
    dyadicRatio m ≤ 14 * 2 ^ 20 * tau ^ m + 8 * (1 / 2) ^ (m - p) + 64 * (1 / 2) ^ (q - m) := by
  obtain ⟨X, Y, h1, h2, h3⟩ := dyadic_crossing hpm hmq hq hbig
  have h4 := greedy_after_crossing (2 ^ m)
  rw [rpow_dyadic] at h4
  have h1' : (a (crossing (2 ^ m)) : ℝ) ≤ X + Y := by exact_mod_cast h1
  have h2' : (X : ℝ) * 2 ^ (m - p) ≤ 8 * ((2 : ℝ) ^ m) ^ 3 := by exact_mod_cast h2
  have h3' : (Y : ℝ) * 2 ^ (q - m) ≤ 64 * ((2 : ℝ) ^ m) ^ 3 := by exact_mod_cast h3
  have h5 : (X : ℝ) ≤ 8 * (1 / 2) ^ (m - p) * ((2 : ℝ) ^ m) ^ 3 := by
    rw [← le_div_iff₀ (by positivity)] at h2'
    refine h2'.trans (le_of_eq ?_)
    rw [one_div, inv_pow]; ring
  have h6 : (Y : ℝ) ≤ 64 * (1 / 2) ^ (q - m) * ((2 : ℝ) ^ m) ^ 3 := by
    rw [← le_div_iff₀ (by positivity)] at h3'
    refine h3'.trans (le_of_eq ?_)
    rw [one_div, inv_pow]; ring
  unfold dyadicRatio
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The constant bounding one group of dyadic indices. -/
noncomputable def groupConst : ℝ := (1 + 14 * 2 ^ 20) * (1 - tau)⁻¹ + 144

lemma groupConst_pos : 0 < groupConst := by
  have := sub_pos.2 tau_lt_one
  unfold groupConst; positivity

/-- The dyadic ratios over `P ≤ N ≤ P^{5/4}` have bounded sum. -/
lemma group_sum {p q : ℕ} (hq : 4 * q ≤ 5 * p) :
    ∑ m ∈ Icc p q, dyadicRatio m ≤ groupConst := by
  classical
  have htau : ∑ m ∈ Icc p q, tau ^ m ≤ (1 - tau)⁻¹ :=
    sum_geom_le tau_pos.le tau_lt_one _ (fun m => m) (fun _ _ _ _ h => h)
  have hinv := inv_pos.2 (sub_pos.2 tau_lt_one)
  by_cases hex : ∃ r, p ≤ r ∧ 2 ^ (5 * r) ≤ a (2 ^ r) ^ 2
  · set r := Nat.find hex with hr
    obtain ⟨hpr, hbig⟩ := Nat.find_spec hex
    rw [← hr] at hpr hbig
    have hterm : ∀ m ∈ Icc p q, dyadicRatio m ≤ (1 + 14 * 2 ^ 20) * tau ^ m +
        (if r ≤ m then 8 * (1 / 2 : ℝ) ^ (m - r) else 0) + 64 * (1 / 2) ^ (q - m) := by
      intro m hm
      rw [mem_Icc] at hm
      have ht := pow_nonneg tau_pos.le m
      have hh : (0 : ℝ) ≤ 64 * (1 / 2) ^ (q - m) := by positivity
      split_ifs with hrm
      · have := large_ratio hrm hm.2 (by omega) hbig
        linarith
      · have h1 := Nat.find_min hex (show m < Nat.find hex by omega)
        have := small_ratio (m := m) (not_le.1 fun h => h1 ⟨hm.1, h⟩)
        linarith
    have s1 : ∑ m ∈ Icc p q, (if r ≤ m then 8 * (1 / 2 : ℝ) ^ (m - r) else 0) ≤ 16 := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have := sum_geom_le (r := 1 / 2) (by norm_num) (by norm_num)
        ((Icc p q).filter fun m => r ≤ m) (fun m => m - r) (by
          intro x hx y hy hxy
          simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
          simp only at hxy
          omega)
      norm_num at this ⊢
      linarith
    have s2 : ∑ m ∈ Icc p q, 64 * (1 / 2 : ℝ) ^ (q - m) ≤ 128 := by
      rw [← Finset.mul_sum]
      have := sum_geom_le (r := 1 / 2) (by norm_num) (by norm_num) (Icc p q) (fun m => q - m) (by
          intro x hx y hy hxy
          simp only [coe_Icc, Set.mem_Icc] at hx hy
          simp only at hxy
          omega)
      norm_num at this ⊢
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left htau (show (0 : ℝ) ≤ 1 + 14 * 2 ^ 20 by norm_num)
    unfold groupConst
    linarith
  · push Not at hex
    have : ∑ m ∈ Icc p q, dyadicRatio m ≤ ∑ m ∈ Icc p q, tau ^ m :=
      Finset.sum_le_sum fun m hm => small_ratio (hex m (mem_Icc.1 hm).1)
    unfold groupConst
    linarith

/-- The dyadic ratios up to `2^M` have sum `O(1 + log M)`. -/
lemma dyadic_sum : ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 1 ≤ M →
    ∑ m ∈ Icc 1 M, dyadicRatio m ≤ D * (1 + Real.log M) := by
  have hl : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have hG := groupConst_pos
  set A := groupConst with hA
  set D := A / Real.log (5 / 4) with hD
  have hDpos : 0 < D := by positivity
  have hDl : D * Real.log (5 / 4) = A := by rw [hD]; field_simp
  have key : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Icc 1 M, dyadicRatio m ≤ A + D * Real.log M := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro hM
      rcases Nat.lt_or_ge 1 M with h1 | h1
      · obtain ⟨p, hp⟩ : ∃ p, M - M / 5 = p + 1 := ⟨M - M / 5 - 1, by omega⟩
        have h2 := ih p (by omega) (by omega)
        have h3 := group_sum (p := p + 1) (q := M) (by omega)
        have h4 : Icc 1 M = Icc 1 p ∪ Icc (p + 1) M := by
          ext x; simp only [mem_union, mem_Icc]; omega
        have h5 : Disjoint (Icc 1 p) (Icc (p + 1) M) := by
          rw [Finset.disjoint_left]; intro x; simp only [mem_Icc]; omega
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
        have h6 : Real.log p + Real.log (5 / 4) ≤ Real.log M := by
          rw [← Real.log_mul hp0.ne' (by norm_num)]
          apply Real.log_le_log (by positivity)
          have : 5 * (p : ℝ) ≤ 4 * M := by exact_mod_cast (show 5 * p ≤ 4 * M by omega)
          linarith
        rw [h4, Finset.sum_union h5]
        have h7 := mul_le_mul_of_nonneg_left h6 hDpos.le
        rw [mul_add, hDl] at h7
        linarith
      · obtain rfl : M = 1 := by omega
        have := group_sum (p := 1) (q := 1) (by norm_num)
        simpa using this
  refine ⟨A + D, by positivity, fun M hM => (key M hM).trans ?_⟩
  have : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  nlinarith

lemma sum_le_dyadic (K : ℕ) :
    ∑ n ∈ Ico 1 (2 ^ K), (a n : ℝ) / (n : ℝ) ^ 4 ≤ 8 * ∑ m ∈ Icc 1 K, dyadicRatio m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.one_le_two_pow) (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_succ K)), Finset.sum_Icc_succ_top (by omega), mul_add]
    apply add_le_add ih
    have h1 : ∀ n ∈ Ico (2 ^ K) (2 ^ (K + 1)), (a n : ℝ) / (n : ℝ) ^ 4 ≤
        a (2 ^ (K + 1)) / ((2 : ℝ) ^ K) ^ 4 := by
      intro n hn
      rw [mem_Ico] at hn
      have h2 : (a n : ℝ) ≤ a (2 ^ (K + 1)) := by exact_mod_cast a_mono hn.2.le
      have h3 : (2 : ℝ) ^ K ≤ n := by exact_mod_cast hn.1
      gcongr
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [Nat.card_Ico, nsmul_eq_mul, show 2 ^ (K + 1) - 2 ^ K = 2 ^ K by rw [pow_succ]; omega]
    unfold dyadicRatio
    push_cast
    field_simp
    ring

/-- `∑_{n ≤ X} a_n / n^4 = O(log log X)`, for every integer `X ≥ 3` with one constant. -/
theorem greedy_log_sum_bound : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ∑ n ∈ Icc 1 X, (a n : ℝ) / (n : ℝ) ^ 4 ≤ C * Real.log (Real.log X) := by
  obtain ⟨D, hD, h⟩ := dyadic_sum
  have l3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have ll3 : 0 < Real.log (Real.log 3) := Real.log_pos l3
  refine ⟨8 * D * ((1 + Real.log 3) / Real.log (Real.log 3) + 1), by positivity, fun X hX => ?_⟩
  have hX' : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have lX : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) hX'
  have llX : Real.log (Real.log 3) ≤ Real.log (Real.log X) := Real.log_le_log (by linarith) lX
  set M := Nat.log 2 X with hM
  have h1 : X < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have h2 : ∑ n ∈ Icc 1 X, (a n : ℝ) / (n : ℝ) ^ 4 ≤
      ∑ n ∈ Ico 1 (2 ^ (M + 1)), (a n : ℝ) / (n : ℝ) ^ 4 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [mem_Icc] at hx
      rw [mem_Ico]; omega
    · intro n _ _; positivity
  have h3 : ((M + 1 : ℕ) : ℝ) ≤ 3 * Real.log X := by
    have h4 : (2 : ℝ) ^ M ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have h5 : (M : ℝ) * Real.log 2 ≤ Real.log X := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h4
    have h6 := Real.log_two_gt_d9
    have h7 : (0 : ℝ) ≤ M := by positivity
    push_cast
    nlinarith
  have h4 : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log 3 + Real.log (Real.log X) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by positivity) h3
  have h5 := (h2.trans (sum_le_dyadic (M + 1))).trans
    (mul_le_mul_of_nonneg_left (h (M + 1) (by omega)) (by norm_num))
  have h6 : 1 + Real.log 3 ≤
      (1 + Real.log 3) / Real.log (Real.log 3) * Real.log (Real.log X) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ll3]
    exact mul_le_mul_of_nonneg_left llX (by linarith)
  calc _ ≤ 8 * (D * (1 + Real.log ((M + 1 : ℕ) : ℝ))) := h5
    _ = 8 * D * (1 + Real.log ((M + 1 : ℕ) : ℝ)) := by ring
    _ ≤ 8 * D * (((1 + Real.log 3) / Real.log (Real.log 3) + 1) * Real.log (Real.log X)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = _ := by ring

/-- **Logarithmic average.** `∑_{n ≤ X} a_n / n^4 = O(log log X)` as the real `X → ∞`. -/
theorem greedy_log_sum_isBigO :
    (fun X : ℝ => ∑ n ∈ Icc 1 ⌊X⌋₊, (a n : ℝ) / (n : ℝ) ^ 4) =O[atTop]
      fun X : ℝ => Real.log (Real.log X) := by
  obtain ⟨C, hC, h⟩ := greedy_log_sum_bound
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop 3] with X hX
  have h1 : 3 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have h2 : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le (by linarith)
  have h3 : (3 : ℝ) ≤ (⌊X⌋₊ : ℕ) := by exact_mod_cast h1
  have l3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have h4 : Real.log 3 ≤ Real.log (⌊X⌋₊ : ℕ) := Real.log_le_log (by norm_num) h3
  have h5 : Real.log (Real.log (⌊X⌋₊ : ℕ)) ≤ Real.log (Real.log X) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by linarith) h2)
  have h6 : 0 ≤ Real.log (Real.log (⌊X⌋₊ : ℕ)) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => by positivity),
    Real.norm_of_nonneg (h6.trans h5)]
  exact (h _ h1).trans (mul_le_mul_of_nonneg_left h5 hC.le)

/-- For every `η > 0` the indices with `a_n ≥ η n^3` have logarithmic density zero. -/
theorem greedy_large_indices_log_density_zero (η : ℝ) (hη : 0 < η) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => η * (n : ℝ) ^ 3 ≤ a n), (1 : ℝ) / n) / Real.log X)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := greedy_log_sum_bound
  have t1 : Tendsto (fun X : ℕ => C / η * (Real.log (Real.log X) / Real.log X)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 := h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h3 := h2.const_mul (C / η)
    simpa [Function.comp_def] using h3
  refine squeeze_zero' (Eventually.of_forall fun X => ?_) ?_ t1
  · exact div_nonneg (Finset.sum_nonneg fun n _ => by positivity) (Real.log_natCast_nonneg X)
  · filter_upwards [eventually_ge_atTop 3] with X hX
    have hlog : 0 ≤ Real.log X := Real.log_natCast_nonneg X
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hlog
    calc ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => η * (n : ℝ) ^ 3 ≤ a n), (1 : ℝ) / n
        ≤ ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => η * (n : ℝ) ^ 3 ≤ a n),
            1 / η * ((a n : ℝ) / (n : ℝ) ^ 4) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [mem_filter, mem_Icc] at hn
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1.1
          have e : (1 : ℝ) / n = 1 / η * ((η * (n : ℝ) ^ 3) / (n : ℝ) ^ 4) := by field_simp
          rw [e]
          have := hn.2
          gcongr
      _ ≤ ∑ n ∈ Icc 1 X, 1 / η * ((a n : ℝ) / (n : ℝ) ^ 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => by positivity
      _ = 1 / η * ∑ n ∈ Icc 1 X, (a n : ℝ) / (n : ℝ) ^ 4 := by rw [Finset.mul_sum]
      _ ≤ 1 / η * (C * Real.log (Real.log X)) :=
          mul_le_mul_of_nonneg_left (h X hX) (by positivity)
      _ = _ := by ring

end Erdos357Greedy

