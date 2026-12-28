import Conjectures.GorensteinHilbertMinima.Growth
import Mathlib.Order.UpperLower.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Count
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

/-!
# Macaulay's bound for monomials

A finite set of monomials closed under divisors has at most `growth l a` elements of degree `l + 1`
if it has `a` elements of degree `l ≥ 1`. The proof is by induction on the number of variables.
It first moves the set toward the variable with index `0`.
-/

namespace GorensteinHilbertMinima

open Finset

/-- The degree of a monomial. -/
def deg {r : ℕ} (m : Fin r → ℕ) : ℕ := ∑ i, m i

/-- The number of monomials of degree `l` in `O`. -/
def cnt {r : ℕ} (O : Finset (Fin r → ℕ)) (l : ℕ) : ℕ := #{m ∈ O | deg m = l}

/-- Remove one factor from a monomial. -/
def dec {r : ℕ} (m : Fin r → ℕ) (j : Fin r) : Fin r → ℕ := Function.update m j (m j - 1)

lemma dec_le {r : ℕ} (m : Fin r → ℕ) (j : Fin r) : dec m j ≤ m := by
  intro i
  by_cases h : i = j
  · subst h; simp [dec]
  · simp [dec, h]

lemma deg_update {r : ℕ} (m : Fin r → ℕ) (j : Fin r) (x : ℕ) :
    deg (Function.update m j x) + m j = deg m + x := by
  simp only [deg]
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.sum_sdiff (Finset.subset_univ {j}),
    Finset.sum_singleton]
  omega

lemma deg_dec {r : ℕ} {m : Fin r → ℕ} {j : Fin r} (h : 1 ≤ m j) : deg (dec m j) + 1 = deg m := by
  have := deg_update m j (m j - 1)
  rw [dec]
  omega

lemma dec_comm (m : Fin r → ℕ) (a a' : Fin r) : dec (dec m a) a' = dec (dec m a') a := by
  by_cases h : a = a'
  · rw [h]
  · funext i
    by_cases h1 : i = a
    · subst h1; simp [dec, h]
    · by_cases h2 : i = a'
      · subst h2; simp [dec, h1]
      · simp [dec, h1, h2]

/-- It suffices to remove one factor at a time. -/
lemma isLowerSet_of_dec {r : ℕ} {O : Finset (Fin r → ℕ)}
    (h : ∀ m ∈ O, ∀ j, 1 ≤ m j → dec m j ∈ O) : IsLowerSet (O : Set (Fin r → ℕ)) := by
  intro m m' hle hm
  have main : ∀ n, ∀ m ∈ O, m' ≤ m → deg m = deg m' + n → m' ∈ O := by
    intro n
    induction n with
    | zero =>
      intro m hm hle hd
      have : m' = m := by
        funext i
        exact (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 (show deg m' = deg m from hd.symm) i
          (Finset.mem_univ i)
      rwa [this]
    | succ n ih =>
      intro m hm hle hd
      obtain ⟨j, hj⟩ : ∃ j, m' j < m j := by
        by_contra! hge
        have : deg m ≤ deg m' := Finset.sum_le_sum fun i _ ↦ hge i
        omega
      have hj1 : 1 ≤ m j := by omega
      refine ih (dec m j) (h m hm j hj1) (fun i ↦ ?_) (by have := deg_dec hj1; omega)
      by_cases hi : i = j
      · subst hi; simp only [dec, Function.update_self]; omega
      · simpa [dec, hi] using hle i
  have hd : deg m' ≤ deg m := Finset.sum_le_sum fun i _ ↦ hle i
  exact main (deg m - deg m') m hm hle (by omega)

lemma sub_aux₀ {a b s t : ℕ} (ha : 1 ≤ a) (h : s ≤ t + 1) : a - 1 + b - t ≤ a + b - s := by omega

lemma sub_aux₁ (a b t : ℕ) : a + (b - 1) - t ≤ a + b - t := by omega

section Compression

variable {r : ℕ} (O : Finset (Fin (r + 1) → ℕ)) (i : Fin (r + 1))

/-- The monomial on the line through `m` in the variables `0` and `i` with exponent `t` at `i`. -/
def pt (m : Fin (r + 1) → ℕ) (t : ℕ) : Fin (r + 1) → ℕ :=
  Function.update (Function.update m 0 (m 0 + m i - t)) i t

lemma count_exists {p : ℕ → Prop} [DecidablePred p] {N n : ℕ} (h : n < Nat.count p N) :
    ∃ t < N, p t ∧ Nat.count p t = n := by
  induction N with
  | zero => simp at h
  | succ N ih =>
    rw [Nat.count_succ] at h
    by_cases h1 : n < Nat.count p N
    · obtain ⟨t, ht, h2⟩ := ih h1
      exact ⟨t, by omega, h2⟩
    · split_ifs at h with h2
      · exact ⟨N, by omega, h2, by omega⟩
      · omega

lemma count_shift {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {N : ℕ}
    (h : ∀ t < N, q t ∨ q (t + 1) → p t) :
    Nat.count q (N + 1) ≤ Nat.count p N ∨ ∀ t < N, p t := by
  induction N with
  | zero => right; simp
  | succ N ih =>
    rcases ih fun t ht ↦ h t (by omega) with h1 | h1
    · left
      rw [Nat.count_succ q, Nat.count_succ p]
      by_cases h2 : q (N + 1)
      · rw [ite_eq_left h2, ite_eq_left (h N (by omega) (Or.inr h2))]
        omega
      · rw [ite_eq_right h2]
        omega
    · by_cases h2 : p N
      · right
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h3 | rfl
        · exact h1 t h3
        · exact h2
      · left
        have h3 : ¬ q N := fun h' ↦ h2 (h N (by omega) (Or.inl h'))
        have h4 : ¬ q (N + 1) := fun h' ↦ h2 (h N (by omega) (Or.inr h'))
        rw [Nat.count_succ q, Nat.count_succ q, ite_eq_right h3, ite_eq_right h4, Nat.count_succ p, ite_eq_right h2,
          (Nat.count_iff_forall (p := p) (n := N)).2 fun t ht ↦ h1 t ht]
        have := Nat.count_le (p := q) (n := N)
        omega

variable {i} (hi : i ≠ 0)
include hi

lemma pt_zero (m : Fin (r + 1) → ℕ) (t : ℕ) : pt i m t 0 = m 0 + m i - t := by
  simp [pt, Function.update_of_ne hi.symm]

omit hi in
lemma pt_self (m : Fin (r + 1) → ℕ) (t : ℕ) : pt i m t i = t := by simp [pt]

omit hi in
lemma pt_of_ne (m : Fin (r + 1) → ℕ) (t : ℕ) {j : Fin (r + 1)} (h0 : j ≠ 0) (hj : j ≠ i) :
    pt i m t j = m j := by simp [pt, h0, hj]

lemma pt_eq {m : Fin (r + 1) → ℕ} : pt i m (m i) = m := by
  funext j
  by_cases h0 : j = 0
  · subst h0; rw [pt_zero hi]; omega
  by_cases hj : j = i
  · subst hj; rw [pt_self]
  · rw [pt_of_ne _ _ h0 hj]

lemma pt_pt {m : Fin (r + 1) → ℕ} {s : ℕ} (hs : s ≤ m 0 + m i) (t : ℕ) :
    pt i (pt i m s) t = pt i m t := by
  funext j
  by_cases h0 : j = 0
  · subst h0; rw [pt_zero hi, pt_zero hi, pt_zero hi, pt_self]; omega
  by_cases hj : j = i
  · subst hj; rw [pt_self, pt_self]
  · rw [pt_of_ne _ _ h0 hj, pt_of_ne _ _ h0 hj, pt_of_ne _ _ h0 hj]

lemma deg_pt {m : Fin (r + 1) → ℕ} {t : ℕ} (ht : t ≤ m 0 + m i) : deg (pt i m t) = deg m := by
  have h1 := deg_update m 0 (m 0 + m i - t)
  have h2 := deg_update (Function.update m 0 (m 0 + m i - t)) i t
  rw [Function.update_of_ne hi] at h2
  rw [pt]
  omega

omit hi in
/-- The number of monomials of `O` on the line through `m` with smaller exponent at `i`. -/
def rk (i : Fin (r + 1)) (m : Fin (r + 1) → ℕ) : ℕ := Nat.count (fun t ↦ pt i m t ∈ O) (m i)

omit hi in
/-- The number of monomials of `O` on the line through `m`. -/
def lineCount (i : Fin (r + 1)) (m : Fin (r + 1) → ℕ) : ℕ :=
  Nat.count (fun t ↦ pt i m t ∈ O) (m 0 + m i + 1)

omit hi in
/-- Move the monomials of `O` on each line toward the variable `0`. -/
def comp (i : Fin (r + 1)) : Finset (Fin (r + 1) → ℕ) := O.image fun m ↦ pt i m (rk O i m)

omit hi in
lemma rk_le (m : Fin (r + 1) → ℕ) : rk O i m ≤ m i := Nat.count_le _

lemma mem_comp {x : Fin (r + 1) → ℕ} : x ∈ comp O i ↔ x i < lineCount O i x := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
    have h1 : rk O i m ≤ m 0 + m i := (rk_le O m).trans (Nat.le_add_left _ _)
    rw [pt_self, lineCount, pt_zero hi, pt_self, Nat.sub_add_cancel h1]
    simp only [pt_pt hi h1]
    have h2 : Nat.count (fun t ↦ pt i m t ∈ O) (m i + 1) = rk O i m + 1 := by
      rw [Nat.count_succ, ite_eq_left (by rwa [pt_eq hi])]
      rfl
    have h3 := Nat.count_monotone (fun t ↦ pt i m t ∈ O) (show m i + 1 ≤ m 0 + m i + 1 by omega)
    omega
  · intro h
    obtain ⟨t, ht, h1, h2⟩ := count_exists h
    have ht' : t ≤ x 0 + x i := by omega
    refine Finset.mem_image.2 ⟨pt i x t, h1, ?_⟩
    have h3 : rk O i (pt i x t) = x i := by
      rw [rk, pt_self]
      simp only [pt_pt hi ht']
      exact h2
    rw [h3, pt_pt hi ht', pt_eq hi]

lemma comp_injOn : Set.InjOn (fun m ↦ pt i m (rk O i m)) (O : Set (Fin (r + 1) → ℕ)) := by
  intro m hm m' hm' h
  simp only at h
  have h1 : rk O i m ≤ m 0 + m i := (rk_le O m).trans (Nat.le_add_left _ _)
  have h1' : rk O i m' ≤ m' 0 + m' i := (rk_le O m').trans (Nat.le_add_left _ _)
  have hline : ∀ t, pt i m t = pt i m' t := fun t ↦ by rw [← pt_pt hi h1, h, pt_pt hi h1']
  have hrk : rk O i m = rk O i m' := by simpa [pt_self] using congrFun h i
  have hlt : ∀ {a b : Fin (r + 1) → ℕ}, a ∈ O → (∀ t, pt i a t = pt i b t) → a i < b i →
      rk O i a < rk O i b := by
    intro a b ha hab h2
    rw [rk, rk]
    simp only [← hab]
    refine lt_of_lt_of_le ?_ (Nat.count_monotone _ (show a i + 1 ≤ b i from h2))
    rw [Nat.count_succ, ite_eq_left (by rwa [pt_eq hi])]
    omega
  have hi' : m i = m' i := by
    rcases lt_trichotomy (m i) (m' i) with h2 | h2 | h2
    · exact absurd (hlt hm hline h2) (by omega)
    · exact h2
    · exact absurd (hlt hm' (fun t ↦ (hline t).symm) h2) (by omega)
  rw [← pt_eq hi (m := m), ← pt_eq hi (m := m'), hi', hline]

lemma cnt_comp (l : ℕ) : cnt (comp O i) l = cnt O l := by
  symm
  refine Finset.card_bij (fun m _ ↦ pt i m (rk O i m)) (fun m hm ↦ ?_) (fun m hm m' hm' h ↦ ?_)
    fun x hx ↦ ?_
  · rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_image_of_mem _ hm.1,
      by rw [deg_pt hi ((rk_le O m).trans (Nat.le_add_left _ _)), hm.2]⟩
  · exact comp_injOn O hi (Finset.mem_filter.1 hm).1 (Finset.mem_filter.1 hm').1 h
  · rw [Finset.mem_filter] at hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx.1
    refine ⟨m, Finset.mem_filter.2 ⟨hm, ?_⟩, rfl⟩
    rw [← hx.2, deg_pt hi ((rk_le O m).trans (Nat.le_add_left _ _))]

lemma comp_isLowerSet (hO : IsLowerSet (O : Set (Fin (r + 1) → ℕ))) :
    IsLowerSet (comp O i : Set (Fin (r + 1) → ℕ)) := by
  refine isLowerSet_of_dec fun x hx j hj ↦ ?_
  rw [mem_comp O hi] at hx ⊢
  by_cases h0 : j = 0
  · subst h0
    have e0 : dec x 0 0 = x 0 - 1 := by simp [dec]
    have ei : dec x 0 i = x i := by simp [dec, hi]
    rw [lineCount, e0, ei]
    have hT : x 0 - 1 + x i + 1 = x 0 + x i := by omega
    rw [hT]
    have h1 := count_shift (p := fun t ↦ pt i (dec x 0) t ∈ O) (q := fun t ↦ pt i x t ∈ O)
      (N := x 0 + x i) fun t ht h ↦ by
        have hle : ∀ s, t ≤ s → s ≤ t + 1 → pt i (dec x 0) t ≤ pt i x s := by
          intro s h2 h3 a
          by_cases ha0 : a = 0
          · subst ha0; rw [pt_zero hi, pt_zero hi, e0, ei]; exact sub_aux₀ hj h3
          by_cases ha : a = i
          · subst ha; rw [pt_self, pt_self]; exact h2
          · rw [pt_of_ne _ _ ha0 ha, pt_of_ne _ _ ha0 ha]; exact dec_le x 0 a
        rcases h with h | h
        · exact hO (hle t le_rfl (by omega)) h
        · exact hO (hle (t + 1) (by omega) le_rfl) h
    rcases h1 with h1 | h1
    · exact lt_of_lt_of_le hx h1
    · rw [(Nat.count_iff_forall).2 fun t ht ↦ h1 t ht]
      omega
  by_cases hji : j = i
  · subst hji
    have e0 : dec x j 0 = x 0 := by simp [dec, Ne.symm h0]
    have ei : dec x j j = x j - 1 := by simp [dec]
    rw [lineCount, e0, ei]
    have hT : x 0 + (x j - 1) + 1 = x 0 + x j := by omega
    rw [hT]
    have h1 : Nat.count (fun t ↦ pt j x t ∈ O) (x 0 + x j)
        ≤ Nat.count (fun t ↦ pt j (dec x j) t ∈ O) (x 0 + x j) := by
      refine Nat.count_mono_left fun t _ h ↦ hO (fun a ↦ ?_) h
      by_cases ha0 : a = 0
      · subst ha0; rw [pt_zero hi, pt_zero hi, e0, ei]; exact sub_aux₁ _ _ _
      by_cases ha : a = j
      · subst ha; rw [pt_self, pt_self]
      · rw [pt_of_ne _ _ ha0 ha, pt_of_ne _ _ ha0 ha]; exact dec_le x j a
    rw [lineCount, Nat.count_succ] at hx
    split_ifs at hx <;> omega
  · have e0 : dec x j 0 = x 0 := by simp [dec, Ne.symm h0]
    have ei : dec x j i = x i := by simp [dec, Ne.symm hji]
    rw [lineCount, e0, ei]
    refine lt_of_lt_of_le hx (Nat.count_mono_left fun t _ h ↦ hO (fun a ↦ ?_) h)
    by_cases ha0 : a = 0
    · subst ha0; rw [pt_zero hi, pt_zero hi, e0, ei]
    by_cases ha : a = i
    · subst ha; rw [pt_self, pt_self]
    · rw [pt_of_ne _ _ ha0 ha, pt_of_ne _ _ ha0 ha]; exact dec_le x j a

omit hi in
/-- The sum of the degrees in the variables other than `0`. -/
def pot (O : Finset (Fin (r + 1) → ℕ)) : ℕ := ∑ m ∈ O, (deg m - m 0)

lemma pot_comp_lt {m : Fin (r + 1) → ℕ} (hm : m ∈ O) (hrk : rk O i m < m i) :
    pot (comp O i) < pot O := by
  have hle : ∀ m : Fin (r + 1) → ℕ, m 0 + m i ≤ deg m := by
    intro m
    have : ∑ j ∈ ({0, i} : Finset (Fin (r + 1))), m j ≤ deg m :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rwa [Finset.sum_pair hi.symm] at this
  rw [pot, comp, Finset.sum_image (comp_injOn O hi), pot]
  refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨m, hm, ?_⟩
  · have := rk_le O (i := i) m
    rw [deg_pt hi (by omega), pt_zero hi]
    omega
  · have := hle m
    rw [deg_pt hi (by omega), pt_zero hi]
    omega

end Compression

/-- Every finite lower set can be moved toward the variable `0` without changing its counts. -/
theorem exists_stable {r : ℕ} (O : Finset (Fin (r + 1) → ℕ))
    (hO : IsLowerSet (O : Set (Fin (r + 1) → ℕ))) :
    ∃ O' : Finset (Fin (r + 1) → ℕ), IsLowerSet (O' : Set (Fin (r + 1) → ℕ)) ∧
      (∀ l, cnt O' l = cnt O l) ∧
      ∀ m ∈ O', ∀ i ≠ 0, ∀ t < m i, pt i m t ∈ O' := by
  obtain ⟨n, hn⟩ : ∃ n, pot O = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing O with | _ n ih
  by_cases h : ∀ m ∈ O, ∀ i ≠ 0, ∀ t < m i, pt i m t ∈ O
  · exact ⟨O, hO, fun _ ↦ rfl, h⟩
  · push Not at h
    obtain ⟨m, hm, i, hi, t, ht, hmt⟩ := h
    have hrk : rk O i m < m i := by
      refine lt_of_le_of_ne (rk_le O m) fun h ↦ hmt ?_
      exact (Nat.count_iff_forall.1 h) t ht
    obtain ⟨O', h1, h2, h3⟩ := ih _ (hn ▸ pot_comp_lt O hi hm hrk) (comp O i)
      (comp_isLowerSet O hi hO) rfl
    exact ⟨O', h1, fun l ↦ by rw [h2, cnt_comp O hi], h3⟩

lemma deg_cons {r : ℕ} (a : ℕ) (m : Fin r → ℕ) :
    deg (Fin.cons a m : Fin (r + 1) → ℕ) = a + deg m := by
  simp [deg, Fin.sum_univ_succ]

lemma cons_mem_of_stable {r : ℕ} {O : Finset (Fin (r + 1) → ℕ)}
    (hst : ∀ m ∈ O, ∀ i ≠ 0, ∀ t < m i, pt i m t ∈ O) (k : ℕ) :
    ∀ (a : ℕ) (n m : Fin r → ℕ), (Fin.cons a n : Fin (r + 1) → ℕ) ∈ O → m ≤ n →
      deg n = deg m + k → (Fin.cons (a + k) m : Fin (r + 1) → ℕ) ∈ O := by
  induction k with
  | zero =>
    intro a n m hn hle hd
    have : m = n := by
      funext i
      exact (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 (show deg m = deg n from hd.symm) i
        (Finset.mem_univ i)
    rwa [this]
  | succ k ih =>
    intro a n m hn hle hd
    obtain ⟨j, hj⟩ : ∃ j, m j < n j := by
      by_contra! hge
      have : deg n ≤ deg m := Finset.sum_le_sum fun i _ ↦ hge i
      omega
    have hj1 : 1 ≤ n j := by omega
    have h1 := hst _ hn j.succ (Fin.succ_ne_zero j) (n j - 1) (by rw [Fin.cons_succ]; omega)
    have h2 : pt j.succ (Fin.cons a n : Fin (r + 1) → ℕ) (n j - 1)
        = Fin.cons (a + 1) (dec n j) := by
      rw [pt, Fin.cons_succ, Fin.cons_zero, Fin.update_cons_zero, ← Fin.cons_update, dec]
      congr 1
      omega
    rw [h2] at h1
    have h3 := ih (a + 1) (dec n j) m h1 (fun i ↦ ?_) (by have := deg_dec hj1; omega)
    · rwa [show a + (k + 1) = a + 1 + k by ring]
    · by_cases hi : i = j
      · subst hi; simp only [dec, Function.update_self]; omega
      · simpa [dec, hi] using hle i

/-- **Macaulay's bound for monomials.** -/
theorem shad_cnt_le (r : ℕ) : ∀ O : Finset (Fin r → ℕ), IsLowerSet (O : Set (Fin r → ℕ)) →
    ∀ l, shad l (cnt O (l + 1)) ≤ cnt O l := by
  classical
  induction r with
  | zero =>
    intro O _ l
    have : cnt O (l + 1) = 0 := by
      rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m _
      simp [deg]
    rw [this, shad_zero]
    exact Nat.zero_le _
  | succ r ih =>
    intro O₀ hO₀ l
    obtain ⟨O, hO, hcnt, hst⟩ := exists_stable O₀ hO₀
    rw [← hcnt, ← hcnt]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rcases Nat.eq_zero_or_pos (cnt O (0 + 1)) with h | h
      · rw [h, shad_zero]; exact Nat.zero_le _
      · obtain ⟨m, hm⟩ := Finset.card_pos.1 h
        have h1 : (0 : Fin (r + 1) → ℕ) ∈ O :=
          hO (fun i ↦ Nat.zero_le _) (Finset.mem_filter.1 hm).1
        have h2 : 0 < cnt O 0 := Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨h1, by simp [deg]⟩⟩
        simp only [shad]
        omega
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [← le_growth_iff]
    let P : Finset (Fin r → ℕ) := {m ∈ O | m 0 = 0}.image Fin.tail
    have hP : ∀ m, m ∈ P ↔ (Fin.cons 0 m : Fin (r + 1) → ℕ) ∈ O := by
      intro m
      simp only [P, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
        rwa [← h0, Fin.cons_self_tail]
      · exact fun h ↦ ⟨_, ⟨h, Fin.cons_zero _ _⟩, Fin.tail_cons _ _⟩
    have hPl : IsLowerSet (P : Set (Fin r → ℕ)) := by
      intro m m' hle hm
      rw [Finset.mem_coe, hP] at hm ⊢
      refine hO (fun i ↦ ?_) hm
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using hle i
    have hsplit : ∀ d, cnt O (d + 1) ≤ cnt P (d + 1) + cnt O d := by
      intro d
      have h1 : cnt O (d + 1) = #{m ∈ {m ∈ O | deg m = d + 1} | m 0 = 0} +
          #{m ∈ {m ∈ O | deg m = d + 1} | ¬ m 0 = 0} :=
        (Finset.card_filter_add_card_filter_not _).symm
      rw [h1]
      refine Nat.add_le_add ?_ ?_
      · refine Finset.card_le_card_of_injOn Fin.tail (fun m hm ↦ ?_) fun m hm m' hm' h ↦ ?_
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hm ⊢
          obtain ⟨⟨h2, h3⟩, h4⟩ := hm
          have h5 : (Fin.cons 0 (Fin.tail m) : Fin (r + 1) → ℕ) = m := by
            rw [← h4, Fin.cons_self_tail]
          refine ⟨(hP _).2 (by rwa [h5]), ?_⟩
          have := deg_cons 0 (Fin.tail m)
          rw [h5] at this
          omega
        · have h2 := (Finset.mem_filter.1 hm).2
          have h3 := (Finset.mem_filter.1 hm').2
          rw [← Fin.cons_self_tail m, ← Fin.cons_self_tail m', h, h2, h3]
      · refine Finset.card_le_card_of_injOn (fun m ↦ dec m 0) (fun m hm ↦ ?_)
          fun m hm m' hm' h ↦ ?_
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hm ⊢
          have := deg_dec (m := m) (j := 0) (Nat.one_le_iff_ne_zero.2 hm.2)
          exact ⟨hO (dec_le m 0) hm.1.1, by omega⟩
        · have h2 := (Finset.mem_filter.1 hm).2
          have h3 := (Finset.mem_filter.1 hm').2
          funext i
          have h4 := congrFun h i
          by_cases hi : i = 0
          · subst hi
            simp only [dec, Function.update_self] at h4
            revert h2 h3 h4
            generalize m 0 = a
            generalize m' 0 = b
            omega
          · simpa [dec, hi] using h4
    let R : Finset (Fin r → ℕ) := {m ∈ P | ∃ n ∈ P, deg n = l + 1 ∧ m ≤ n}
    have hRl : IsLowerSet (R : Set (Fin r → ℕ)) := by
      intro m m' hle hm
      simp only [R, Finset.coe_filter, Set.mem_ofPred_eq] at hm ⊢
      obtain ⟨h1, n, h2, h3, h4⟩ := hm
      exact ⟨hPl hle h1, n, h2, h3, hle.trans h4⟩
    have hRc : cnt R (l + 1) = cnt P (l + 1) := by
      rw [cnt, cnt]
      congr 1
      ext m
      simp only [R, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, m, h.1, h.2, le_rfl⟩, h.2⟩⟩
    have hdivs : ∀ n d, divs d n (cnt R (d + n)) ≤ cnt R d := by
      intro n
      induction n with
      | zero => exact fun d ↦ le_rfl
      | succ n ihn => exact fun d ↦ (divs_mono _ _ (ih R hRl (d + n))).trans (ihn d)
    have hall : allDivs (l + 1) (cnt P (l + 1)) ≤ cnt O (l + 1) := by
      have h1 : allDivs (l + 1) (cnt P (l + 1)) ≤ ∑ j ∈ Finset.range (l + 1 + 1), cnt R j := by
        rw [← hRc]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have := hdivs (l + 1 - j) j
        rwa [Nat.add_sub_cancel' (by omega)] at this
      refine h1.trans ?_
      have h2 : ∑ j ∈ Finset.range (l + 1 + 1), cnt R j = #R := by
        rw [Finset.card_eq_sum_card_fiberwise (f := deg) (t := Finset.range (l + 1 + 1))]
        · rfl
        · intro m hm
          simp only [R, Finset.coe_filter, Set.mem_ofPred_eq] at hm
          obtain ⟨-, n, -, h3, h4⟩ := hm
          have : deg m ≤ deg n := Finset.sum_le_sum fun i _ ↦ h4 i
          rw [Finset.mem_coe, Finset.mem_range]
          omega
      rw [h2]
      refine Finset.card_le_card_of_injOn (fun m ↦ Fin.cons (l + 1 - deg m) m) (fun m hm ↦ ?_)
        fun m _ m' _ h ↦ (Fin.cons_injective2 h).2
      simp only [R, Finset.coe_filter, Set.mem_ofPred_eq] at hm ⊢
      obtain ⟨-, n, h2, h3, h4⟩ := hm
      have h5 : deg m ≤ deg n := Finset.sum_le_sum fun i _ ↦ h4 i
      have h6 := cons_mem_of_stable hst (l + 1 - deg m) 0 n m ((hP n).1 h2) h4 (by omega)
      rw [zero_add] at h6
      exact ⟨h6, by rw [deg_cons]; omega⟩
    have h1 := hsplit (l + 1)
    have h2 := (le_growth_iff l _ _).2 (ih P hPl (l + 1))
    have h3 := add_growth_le hall
    omega

end GorensteinHilbertMinima
