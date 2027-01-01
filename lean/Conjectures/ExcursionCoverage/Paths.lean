import Conjectures.ExcursionCoverage.Defs
import Conjectures.ExcursionCoverage.Resid

/-! # Deterministic facts about the pieces of a path -/

namespace ExcursionCoverage

/-- The path started afresh at time `t`. -/
def shift (t : ℕ) (x : ℕ → ℤ) : ℕ → ℤ := fun i => x (t + i)

variable {x : ℕ → ℤ}

@[simp] lemma S_zero : S x 0 = 0 := by simp [S]

lemma S_add (t m : ℕ) : S x (t + m) = S x t + S (shift t x) m := by
  simp [S, shift, Finset.sum_range_add]

lemma S_succ (n : ℕ) : S x (n + 1) = S x n + x n := Finset.sum_range_succ _ _

lemma last_le (n : ℕ) : last x n ≤ n := Nat.findGreatest_le n

lemma last_of_zero {n : ℕ} (h : S x n = 0) : last x n = n := by
  cases n with
  | zero => simp [last]
  | succ n => exact Nat.findGreatest_eq h

lemma last_succ {n : ℕ} (h : S x (n + 1) ≠ 0) : last x (n + 1) = last x n :=
  Nat.findGreatest_of_not h

@[simp] lemma comp_zero : comp x 0 = 0 := by simp [comp, zeros]

@[simp] lemma last_zero : last x 0 = 0 := by simp [last]

lemma comp_succ_of_zero {n : ℕ} (h : S x (n + 1) = 0) :
    comp x (n + 1) = (n + 1 - last x n) ::ₘ comp x n := by
  have : zeros x (n + 1) = insert (n + 1) (zeros x n) := by
    ext t; simp only [zeros, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases Nat.lt_or_ge t (n + 1) with h | h
      · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
      · exact Or.inl (by omega)
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨by omega, le_rfl⟩, h⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  rw [comp, this, Finset.insert_val_of_notMem (by simp [zeros]), Multiset.map_cons]
  rfl

lemma comp_succ_of_ne {n : ℕ} (h : S x (n + 1) ≠ 0) : comp x (n + 1) = comp x n := by
  have : zeros x (n + 1) = zeros x n := by
    ext t; simp only [zeros, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases Nat.lt_or_ge t (n + 1) with h' | h'
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · have : t = n + 1 := by omega
        subst this; exact absurd h3 h
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  rw [comp, this]; rfl

lemma comp_sum (n : ℕ) : (comp x n).sum = last x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : S x (n + 1) = 0
    · rw [comp_succ_of_zero h, last_of_zero h, Multiset.sum_cons, ih]
      have := last_le (x := x) n; omega
    · rw [comp_succ_of_ne h, last_succ h, ih]

lemma pieces_sum (n : ℕ) : (pieces x n).sum = n := by
  rw [pieces, Multiset.sum_cons, comp_sum]
  have := last_le (x := x) n; omega

lemma last_add {t : ℕ} (h : S x t = 0) (m : ℕ) : last x (t + m) = t + last (shift t x) m := by
  induction m with
  | zero => simp [last_of_zero h]
  | succ m ih =>
    have e := S_add (x := x) t (m + 1)
    rw [h, zero_add] at e
    by_cases h' : S (shift t x) (m + 1) = 0
    · rw [last_of_zero h', last_of_zero (by rw [e, h'])]
    · rw [last_succ h', ← ih, ← add_assoc, last_succ (by rw [add_assoc, e]; exact h')]

lemma comp_add {t : ℕ} (h : S x t = 0) (m : ℕ) :
    comp x (t + m) = comp x t + comp (shift t x) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e := S_add (x := x) t (m + 1)
    rw [h, zero_add] at e
    by_cases h' : S (shift t x) (m + 1) = 0
    · rw [comp_succ_of_zero h', ← add_assoc, comp_succ_of_zero (by rw [add_assoc, e, h']), ih,
        last_add h, Multiset.add_cons]
      congr 1; omega
    · rw [comp_succ_of_ne h', ← add_assoc, comp_succ_of_ne (by rw [add_assoc, e]; exact h'), ih]

/-- After a return at `t` the pieces are those completed before, and those of the fresh path. -/
lemma pieces_add {t : ℕ} (h : S x t = 0) (m : ℕ) :
    pieces x (t + m) = comp x t + pieces (shift t x) m := by
  rw [pieces, pieces, comp_add h, last_add h, Multiset.add_cons]
  congr 1; omega

lemma comp_last_of_ne {n t : ℕ} (hnt : n ≤ t) (h : ∀ i, n < i → i ≤ t → S x i ≠ 0) :
    comp x t = comp x n ∧ last x t = last x n := by
  induction t, hnt using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t ht ih =>
    have h1 := h (t + 1) (by omega) le_rfl
    rw [comp_succ_of_ne h1, last_succ h1]
    exact ih fun i hi hi' => h i hi (by omega)

/-- `t` is the first return to zero. -/
def FirstRet (x : ℕ → ℤ) (t : ℕ) : Prop := 1 ≤ t ∧ S x t = 0 ∧ ∀ i, 1 ≤ i → i < t → S x i ≠ 0

/-- There is no return to zero in `[1, n]`. -/
def NoRet (x : ℕ → ℤ) (n : ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ n → S x i ≠ 0

lemma pieces_of_noRet {n : ℕ} (h : NoRet x n) : pieces x n = {n} := by
  obtain ⟨h1, h2⟩ := comp_last_of_ne (x := x) (Nat.zero_le n) fun i hi hi' => h i hi hi'
  rw [pieces, h1, h2]; simp

lemma comp_of_firstRet {t : ℕ} (h : FirstRet x t) : comp x t = {t} := by
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by have := h.1; omega⟩
  obtain ⟨h1, h2⟩ := comp_last_of_ne (x := x) (Nat.zero_le t) fun i hi hi' => h.2.2 i hi (by omega)
  rw [comp_succ_of_zero h.2.1, h1, h2]; simp

lemma pieces_of_firstRet {t : ℕ} (h : FirstRet x t) (m : ℕ) :
    pieces x (t + m) = t ::ₘ pieces (shift t x) m := by
  rw [pieces_add h.2.1, comp_of_firstRet h]; rfl

/-- The residual as a natural number. -/
def Rn (x : ℕ → ℤ) (k n : ℕ) : ℕ := resid k (pieces x n)

lemma resid_cons_mono {k a b : ℕ} (hab : a ≤ b) (s : Multiset ℕ) :
    resid k (a ::ₘ s) ≤ resid k (b ::ₘ s) ∧ resid k (b ::ₘ s) ≤ resid k (a ::ₘ s) + (b - a) := by
  constructor
  · obtain ⟨t, r, h, ht, hr⟩ := exists_resid k (b ::ₘ s)
    rw [← hr]
    have : b ∈ t + r := by rw [h]; simp
    rcases Multiset.mem_add.1 this with hb | hb
    · obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.cons_add, Multiset.cons_inj_right] at h
      exact resid_le (t := a ::ₘ t') (by simp) (by rw [Multiset.cons_add, h]) (by simpa using ht)
    · obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.add_cons, Multiset.cons_inj_right] at h
      refine (resid_le (t := t) (r := a ::ₘ r') (by simp) (by rw [Multiset.add_cons, h]) ht).trans ?_
      simp [hab]
  · obtain ⟨t, r, h, ht, hr⟩ := exists_resid k (a ::ₘ s)
    rw [← hr]
    have : a ∈ t + r := by rw [h]; simp
    rcases Multiset.mem_add.1 this with hb | hb
    · obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.cons_add, Multiset.cons_inj_right] at h
      refine (resid_le (t := b ::ₘ t') (by simp) (by rw [Multiset.cons_add, h])
        (by simpa using ht)).trans (by omega)
    · obtain ⟨r', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.add_cons, Multiset.cons_inj_right] at h
      refine (resid_le (t := t) (r := b ::ₘ r') (by simp) (by rw [Multiset.add_cons, h]) ht).trans ?_
      simp only [Multiset.sum_cons]; omega

lemma resid_zero_cons (k : ℕ) (s : Multiset ℕ) : resid k (0 ::ₘ s) = resid k s := by
  refine le_antisymm ?_ ?_
  · simpa using resid_cons_le (k := k) (a := 0) (s := s) le_rfl (by simp)
  · have := resid_mono_add (k := k) (s := s) (t := {0}) (by simp) (by simp)
    rwa [Multiset.add_comm, Multiset.singleton_add] at this

lemma Rn_succ (k n : ℕ) : Rn x k n ≤ Rn x k (n + 1) ∧ Rn x k (n + 1) ≤ Rn x k n + 1 := by
  have hl := last_le (x := x) n
  have key := resid_cons_mono (k := k) (show n - last x n ≤ n + 1 - last x n by omega) (comp x n)
  have e : Rn x k (n + 1) = resid k ((n + 1 - last x n) ::ₘ comp x n) := by
    by_cases h : S x (n + 1) = 0
    · rw [Rn, pieces, last_of_zero h, comp_succ_of_zero h, Nat.sub_self, resid_zero_cons]
    · rw [Rn, pieces, last_succ h, comp_succ_of_ne h]
  rw [e, Rn, pieces]
  exact ⟨key.1, key.2.trans (by omega)⟩

lemma Rn_mono (k : ℕ) {n m : ℕ} (h : n ≤ m) : Rn x k n ≤ Rn x k m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (Rn_succ k m).1

lemma Rn_lip (k : ℕ) {n m : ℕ} (h : n ≤ m) : Rn x k m ≤ Rn x k n + (m - n) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih => have := (Rn_succ (x := x) k m).2; omega

lemma Rn_anti {k k' : ℕ} (h : k ≤ k') (n : ℕ) : Rn x k' n ≤ Rn x k n := resid_anti h (by simp)

@[simp] lemma Rn_zero (n : ℕ) : Rn x 0 n = n := by rw [Rn, resid_zero, pieces_sum]

/-- Display (10), when the walk returns to zero in `[n, m]`, first at time `t`. -/
lemma Rn_restart {n t m : ℕ} (i j : ℕ) (hnt : n ≤ t) (htm : t ≤ m) (ht : S x t = 0)
    (h : ∀ u, n ≤ u → u < t → S x u ≠ 0) :
    Rn x (i + j + 1) m ≤ Rn x i n + Rn (shift t x) j (m - t) := by
  have h1 : resid (i + 1) (comp x t) ≤ Rn x i n := by
    have h2 : resid i (comp x n) ≤ Rn x i n := by
      have := resid_mono_add (k := i) (s := comp x n) (t := {n - last x n}) (by simp) (by simp)
      rwa [Multiset.add_comm, Multiset.singleton_add] at this
    refine le_trans ?_ h2
    rcases hnt.eq_or_lt with rfl | hlt
    · exact resid_anti (by omega) (by simp)
    · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      obtain ⟨h3, h4⟩ := comp_last_of_ne (x := x) (show n ≤ t by omega)
        fun u hu hu' => h u (by omega) (by omega)
      rw [comp_succ_of_zero ht, h3]
      exact resid_succ_cons (by simp) (by simp)
  have e : pieces x m = comp x t + pieces (shift t x) (m - t) := by
    rw [← pieces_add ht]; congr 1; omega
  rw [Rn, e, show i + j + 1 = (i + 1) + j by ring]
  exact (resid_add (by simp) (by simp)).trans (by gcongr; exact le_rfl)

/-- Display (10), when the walk does not return to zero in `[n, m]`. -/
lemma Rn_noRestart {n m : ℕ} (i j : ℕ) (hnm : n ≤ m) (h : ∀ u, n ≤ u → u ≤ m → S x u ≠ 0) :
    Rn x (i + j + 1) m ≤ Rn x i n := by
  obtain ⟨h3, h4⟩ := comp_last_of_ne (x := x) hnm fun u hu hu' => h u (by omega) hu'
  refine (Rn_anti (show i + 1 ≤ i + j + 1 by omega) m).trans ?_
  rw [Rn, pieces, h3]
  refine (resid_succ_cons (by simp) (by simp)).trans ?_
  have := resid_mono_add (k := i) (s := comp x n) (t := {n - last x n}) (by simp) (by simp)
  rwa [Multiset.add_comm, Multiset.singleton_add] at this

lemma Rn_shift_le {t : ℕ} (h : S x t = 0) (k m : ℕ) : Rn (shift t x) k m ≤ Rn x k (t + m) := by
  rw [Rn, Rn, pieces_add h, Multiset.add_comm]
  exact resid_mono_add (by simp) (by simp)

lemma H_add_Rn (k n : ℕ) : H x k n + Rn x k n = n := by
  have : ∀ (l : List ℕ) (k : ℕ), ∑ i ∈ Finset.Icc 1 k, l.getD (i - 1) 0 = (l.take k).sum := by
    intro l k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
      by_cases hk : k < l.length
      · rw [List.take_add_one, List.sum_append]; simp [List.getD, hk]
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        simp [List.getD, hk]
  rw [H]
  simp only [L]
  rw [this, Rn, resid, ← List.sum_append, List.take_append_drop, ← Multiset.sum_coe,
    Multiset.sort_eq, pieces_sum]

lemma R_eq (k n : ℕ) : R x k n = Rn x k n := by
  have h : (n : ℝ) = H x k n + Rn x k n := by exact_mod_cast (H_add_Rn k n).symm
  rw [R, h]; ring

lemma S_congr {x y : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, x i = y i) : S x n = S y n :=
  Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)

lemma last_congr {x y : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, x i = y i) : last x n = last y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := S_congr h
    have h2 := ih fun i hi => h i (by omega)
    by_cases h0 : S x (n + 1) = 0
    · rw [last_of_zero h0, last_of_zero (h1 ▸ h0)]
    · rw [last_succ h0, last_succ (h1 ▸ h0), h2]

lemma pieces_congr {x y : ℕ → ℤ} {n : ℕ} (h : ∀ i < n, x i = y i) : pieces x n = pieces y n := by
  have : comp x n = comp y n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := S_congr h
      have h2 := ih fun i hi => h i (by omega)
      have h3 : last x n = last y n := last_congr fun i hi => h i (by omega)
      by_cases h0 : S x (n + 1) = 0
      · rw [comp_succ_of_zero h0, comp_succ_of_zero (h1 ▸ h0), h2, h3]
      · rw [comp_succ_of_ne h0, comp_succ_of_ne (h1 ▸ h0), h2]
  rw [pieces, pieces, this, last_congr h]

end ExcursionCoverage
