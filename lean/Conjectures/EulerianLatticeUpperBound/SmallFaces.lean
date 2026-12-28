import Conjectures.EulerianLatticeUpperBound.Gale
import Conjectures.EulerianLatticeUpperBound.Merge
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Finset.Prod

/-!
# Cyclic polytopes of dimension at most five

The number of facets of `C(5, n)`, and the estimates for `d ≤ 4` that are used in Proposition 3.
-/

namespace EulerianLatticeUpperBound

open Finset

-- one `simp only` call serves several hypotheses of different shape
set_option linter.unusedSimpArgs false

/-- The pairs `a < b < m`. -/
def Pairs (m : ℕ) : Finset (ℕ × ℕ) := {p ∈ range m ×ˢ range m | p.1 < p.2}

lemma mem_Pairs {m : ℕ} {p : ℕ × ℕ} : p ∈ Pairs m ↔ p.1 < p.2 ∧ p.2 < m := by
  simp only [Pairs, mem_filter, mem_product, mem_range]; omega

lemma card_Pairs (m : ℕ) : 2 * #(Pairs m) + m = m * m := by
  rw [← card_lt_pairs m]
  congr 2
  symm
  refine card_bij (fun e _ => (e.1.val, e.2.val)) ?_ ?_ ?_
  · intro e he
    have := (mem_filter.1 he).2
    exact mem_Pairs.2 ⟨this, e.2.2⟩
  · intro e _ e' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_Pairs.1 hp
    exact ⟨(⟨p.1, h1.trans h2⟩, ⟨p.2, h2⟩), mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩

/-! ### Explicit faces -/

lemma faceN_mk {d n : ℕ} {A : Finset ℕ} (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (g : ℕ → ℤ)
    (he : ∀ x : ℕ, p.eval (x : ℝ) = (g x : ℝ)) (h1 : ∀ x < n, 0 ≤ g x)
    (h2 : ∀ x < n, g x = 0 ↔ x ∈ A) : FaceN d n A :=
  ⟨p, hp, fun x hx => ⟨by rw [he]; exact_mod_cast h1 x hx, by
    rw [he, ← h2 x hx]; exact_mod_cast Iff.rfl⟩⟩

lemma consec (x i : ℕ) : 0 ≤ ((x : ℤ) - i) * (x - i - 1) := by
  rcases le_or_gt (x : ℤ) i with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

open Polynomial in
lemma face2 (n i : ℕ) : FaceN 2 n {i, i + 1} := by
  refine faceN_mk ((X - C (i : ℝ)) * (X - C (i : ℝ) - 1)) (by compute_degree)
    (fun x => ((x : ℤ) - i) * (x - i - 1)) (fun x => by simp) (fun x _ => consec x i) fun x _ => ?_
  simp only [mul_eq_zero, mem_insert, mem_singleton]; omega

open Polynomial in
lemma face2' (m : ℕ) : FaceN 2 (m + 1) {0, m} := by
  refine faceN_mk (X * (C (m : ℝ) - X)) (by compute_degree)
    (fun x => (x : ℤ) * (m - x)) (fun x => by simp) (fun x hx => ?_) fun x _ => ?_
  · exact mul_nonneg (by omega) (by omega)
  · simp only [mul_eq_zero, mem_insert, mem_singleton]; omega

open Polynomial in
lemma face3 (n i : ℕ) : FaceN 3 n {0, i, i + 1} := by
  refine faceN_mk (X * ((X - C (i : ℝ)) * (X - C (i : ℝ) - 1))) (by compute_degree)
    (fun x => (x : ℤ) * (((x : ℤ) - i) * (x - i - 1))) (fun x => by simp)
    (fun x _ => mul_nonneg (by omega) (consec x i)) fun x _ => ?_
  simp only [mul_eq_zero, mem_insert, mem_singleton]; omega

open Polynomial in
lemma face3' (m i : ℕ) : FaceN 3 (m + 1) {i, i + 1, m} := by
  refine faceN_mk ((C (m : ℝ) - X) * ((X - C (i : ℝ)) * (X - C (i : ℝ) - 1))) (by compute_degree)
    (fun x => ((m : ℤ) - x) * (((x : ℤ) - i) * (x - i - 1))) (fun x => by simp)
    (fun x _ => mul_nonneg (by omega) (consec x i)) fun x _ => ?_
  simp only [mul_eq_zero, mem_insert, mem_singleton]; omega

open Polynomial in
lemma face4 (n i j : ℕ) : FaceN 4 n {i, i + 1, j, j + 1} := by
  refine faceN_mk (((X - C (i : ℝ)) * (X - C (i : ℝ) - 1)) * ((X - C (j : ℝ)) * (X - C (j : ℝ) - 1)))
    (by compute_degree)
    (fun x => (((x : ℤ) - i) * (x - i - 1)) * (((x : ℤ) - j) * (x - j - 1))) (fun x => by simp)
    (fun x _ => mul_nonneg (consec x i) (consec x j)) fun x _ => ?_
  simp only [mul_eq_zero, mem_insert, mem_singleton]; omega

open Polynomial in
lemma face4' (m i : ℕ) : FaceN 4 (m + 1) {0, i, i + 1, m} := by
  refine faceN_mk ((X * (C (m : ℝ) - X)) * ((X - C (i : ℝ)) * (X - C (i : ℝ) - 1)))
    (by compute_degree)
    (fun x => ((x : ℤ) * (m - x)) * (((x : ℤ) - i) * (x - i - 1))) (fun x => by simp)
    (fun x _ => mul_nonneg (mul_nonneg (by omega) (by omega)) (consec x i)) fun x _ => ?_
  simp only [mul_eq_zero, mem_insert, mem_singleton]; omega

open Polynomial in
lemma face5 (n i j : ℕ) : FaceN 5 n {0, i, i + 1, j, j + 1} := by
  refine faceN_mk (X * (((X - C (i : ℝ)) * (X - C (i : ℝ) - 1)) *
      ((X - C (j : ℝ)) * (X - C (j : ℝ) - 1)))) (by compute_degree)
    (fun x => (x : ℤ) * ((((x : ℤ) - i) * (x - i - 1)) * (((x : ℤ) - j) * (x - j - 1))))
    (fun x => by simp)
    (fun x _ => mul_nonneg (by omega) (mul_nonneg (consec x i) (consec x j))) fun x _ => ?_
  simp only [mul_eq_zero, mem_insert, mem_singleton]; omega

open Polynomial in
lemma face5' (m i j : ℕ) : FaceN 5 (m + 1) {i, i + 1, j, j + 1, m} := by
  refine faceN_mk ((C (m : ℝ) - X) * (((X - C (i : ℝ)) * (X - C (i : ℝ) - 1)) *
      ((X - C (j : ℝ)) * (X - C (j : ℝ) - 1)))) (by compute_degree)
    (fun x => ((m : ℤ) - x) * ((((x : ℤ) - i) * (x - i - 1)) * (((x : ℤ) - j) * (x - j - 1))))
    (fun x => by simp)
    (fun x _ => mul_nonneg (by omega) (mul_nonneg (consec x i) (consec x j))) fun x _ => ?_
  simp only [mul_eq_zero, mem_insert, mem_singleton]; omega

/-! ### Lower bounds for the numbers of facets -/

lemma card_two_images {α β : Type} (P : Finset α) (Q : Finset β) (F : Finset (Finset ℕ))
    (g : α → Finset ℕ) (h : β → Finset ℕ) (hg : ∀ p ∈ P, g p ∈ F) (hh : ∀ q ∈ Q, h q ∈ F)
    (ig : Set.InjOn g P) (ih : Set.InjOn h Q) (hd : ∀ p ∈ P, ∀ q ∈ Q, g p ≠ h q) :
    #P + #Q ≤ #F := by
  classical
  rw [← card_image_of_injOn ig, ← card_image_of_injOn ih, ← card_union_of_disjoint]
  · refine card_le_card (union_subset ?_ ?_)
    · intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hg p hp
    · intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hh p hp
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨q, hq, e⟩ := mem_image.1 hx'
    exact hd p hp q hq e.symm

/-- `C(2, n)` has at least `n` edges. -/
lemma facets2 (n : ℕ) (hn : 3 ≤ n) : n ≤ cyclicF 2 n 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [cyclicF_card 2 _ 1 (by omega), show 1 + 1 = 2 from rfl]
  have := card_two_images (range m) {()} (Faces 2 (m + 1) 2) (fun i => {i, i + 1}) (fun _ => {0, m})
    (fun i hi => by
      rw [mem_range] at hi
      refine mem_Faces.2 ⟨fun x hx => ?_, card_pair (by omega), face2 _ i⟩
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at hx; rw [mem_range]; omega)
    (fun _ _ => by
      refine mem_Faces.2 ⟨fun x hx => ?_, card_pair (by omega), face2' m⟩
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at hx; rw [mem_range]; omega)
    (fun i _ j _ h => by
      have h1 := Finset.ext_iff.1 h i
      have h2 := Finset.ext_iff.1 h j
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2; omega)
    (fun _ _ _ _ _ => rfl)
    (fun i _ _ _ h => by
      have h1 := Finset.ext_iff.1 h 0
      have h2 := Finset.ext_iff.1 h m
      have h3 := Finset.ext_iff.1 h i
      have h4 := Finset.ext_iff.1 h (i + 1)
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2 h3 h4; omega)
  simpa using this

lemma card_three {a b c : ℕ} (h1 : a < b) (h2 : b < c) : #({a, b, c} : Finset ℕ) = 3 := by
  rw [card_insert_of_notMem, card_pair] <;> simp <;> omega

lemma card_four {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    #({a, b, c, d} : Finset ℕ) = 4 := by
  rw [card_insert_of_notMem, card_three h2 h3]; simp; omega

lemma card_five {a b c d e : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e) :
    #({a, b, c, d, e} : Finset ℕ) = 5 := by
  rw [card_insert_of_notMem, card_four h2 h3 h4]; simp; omega

/-- `C(3, n)` has at least `2 n - 4` facets. -/
lemma facets3 (n : ℕ) (hn : 4 ≤ n) : 2 * n - 4 ≤ cyclicF 3 n 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [cyclicF_card 3 _ 2 (by omega), show 2 + 1 = 3 from rfl]
  have := card_two_images (range (m - 1)) (range (m - 1)) (Faces 3 (m + 1) 3)
    (fun i => {0, i + 1, i + 1 + 1}) (fun i => {i, i + 1, m})
    (fun i hi => by
      rw [mem_range] at hi
      refine mem_Faces.2 ⟨fun x hx => ?_, card_three (by omega) (by omega), face3 _ _⟩
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at hx; rw [mem_range]; omega)
    (fun i hi => by
      rw [mem_range] at hi
      refine mem_Faces.2 ⟨fun x hx => ?_, card_three (by omega) (by omega), face3' _ _⟩
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at hx; rw [mem_range]; omega)
    (fun i _ j _ h => by
      have h1 := Finset.ext_iff.1 h (i + 1)
      have h2 := Finset.ext_iff.1 h (j + 1)
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2; omega)
    (fun i hi j hj h => by
      have h1 := Finset.ext_iff.1 h i
      have h2 := Finset.ext_iff.1 h j
      rw [mem_coe, mem_range] at hi hj
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2; omega)
    (fun i hi j hj h => by
      have h1 := Finset.ext_iff.1 h 0
      have h2 := Finset.ext_iff.1 h m
      have h3 := Finset.ext_iff.1 h j
      have h4 := Finset.ext_iff.1 h (j + 1)
      rw [mem_range] at hi hj
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2 h3 h4; omega)
  simp only [card_range] at this
  omega

/-- `C(4, n)` has at least `n (n - 3) / 2` facets. -/
lemma facets4 (n : ℕ) (hn : 5 ≤ n) : n * (n - 3) ≤ 2 * cyclicF 4 n 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [cyclicF_card 4 _ 3 (by omega), show 3 + 1 = 4 from rfl]
  have := card_two_images (Pairs (m + 2)) (range (m + 1)) (Faces 4 (m + 3 + 1) 4)
    (fun p => {p.1, p.1 + 1, p.2 + 1, p.2 + 1 + 1}) (fun i => {0, i + 1, i + 1 + 1, m + 3})
    (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_Pairs.1 hp
      refine mem_Faces.2 ⟨fun x hx => ?_, card_four (by omega) (by omega) (by omega), face4 _ _ _⟩
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at hx; rw [mem_range]; omega)
    (fun i hi => by
      rw [mem_range] at hi
      refine mem_Faces.2 ⟨fun x hx => ?_, card_four (by omega) (by omega) (by omega), face4' _ _⟩
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at hx; rw [mem_range]; omega)
    (fun p hp q hq h => by
      obtain ⟨p1, p2⟩ := mem_Pairs.1 hp
      obtain ⟨q1, q2⟩ := mem_Pairs.1 hq
      have h1 := Finset.ext_iff.1 h p.1
      have h2 := Finset.ext_iff.1 h q.1
      have h3 := Finset.ext_iff.1 h (p.2 + 1 + 1)
      have h4 := Finset.ext_iff.1 h (q.2 + 1 + 1)
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2 h3 h4
      exact Prod.ext (by omega) (by omega))
    (fun i hi j hj h => by
      have h1 := Finset.ext_iff.1 h (i + 1)
      have h2 := Finset.ext_iff.1 h (j + 1)
      rw [mem_coe, mem_range] at hi hj
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2; omega)
    (fun p hp j hj h => by
      obtain ⟨p1, p2⟩ := mem_Pairs.1 hp
      have h1 := Finset.ext_iff.1 h 0
      have h2 := Finset.ext_iff.1 h (m + 3)
      have h3 := Finset.ext_iff.1 h 1
      have h4 := Finset.ext_iff.1 h (m + 2)
      rw [mem_range] at hj
      simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2 h3 h4; omega)
  have hp := card_Pairs (m + 2)
  rw [card_range] at this
  have e : (m + 4) * (m + 4 - 3) + (m + 2) = (m + 2) * (m + 2) + 2 * (m + 1) := by
    rw [show m + 4 - 3 = m + 1 by omega]; ring
  have e2 : m + 3 + 1 = m + 4 := rfl
  rw [e2] at this
  omega

/-! ### Upper bounds in dimensions three and four -/

/-- The linear factor left after the zeros of `A` are removed. -/
lemma linear_factor {d n : ℕ} {A : Finset ℕ} (hA : A ∈ Faces d n (d - 1)) (hd : 1 ≤ d) :
    ∃ α β : ℝ, ∀ x < n, x ∉ A → 0 < (∏ a ∈ A, ((x : ℝ) - a)) * (α * x + β) := by
  obtain ⟨h1, h2, p, h3, h4⟩ := mem_Faces.1 hA
  obtain ⟨r, hr, he⟩ := factor A d p h3 (by omega) fun a ha => (h4 a (mem_range.1 (h1 ha))).2.2 ha
  obtain ⟨α, β, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    (by omega : r.natDegree ≤ 1)
  refine ⟨α, β, fun x hx hxA => ?_⟩
  have h5 : 0 < p.eval (x : ℝ) :=
    lt_of_le_of_ne (h4 x hx).1 fun h => hxA ((h4 x hx).2.1 h.symm)
  rw [he] at h5
  simpa using h5

/-- An affine function does not change its sign twice. -/
lemma no_two_changes {α β : ℝ} {a b c : ℕ} (h1 : a < b) (h2 : b < c)
    (ha : 0 < α * a + β) (hb : α * b + β < 0) (hc : 0 < α * c + β) : False := by
  have h1' : (a : ℝ) < b := by exact_mod_cast h1
  have h2' : (b : ℝ) < c := by exact_mod_cast h2
  nlinarith [mul_pos (sub_pos.2 h2') ha, mul_pos (sub_pos.2 h1') hc,
    mul_pos_of_neg_of_neg hb (by linarith : (a : ℝ) - c < 0)]

lemma sorted_two {A : Finset ℕ} (h : #A = 2) : ∃ i j, i < j ∧ A = {i, j} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, pair_comm _ _⟩

lemma sorted_three {A : Finset ℕ} (h : #A = 3) : ∃ i j k, i < j ∧ j < k ∧ A = {i, j, k} := by
  have hne : A.Nonempty := card_pos.1 (by omega)
  have hm := A.min'_mem hne
  have h2 : #(A.erase (A.min' hne)) = 2 := by rw [card_erase_of_mem hm, h]
  obtain ⟨j, k, hjk, e⟩ := sorted_two h2
  refine ⟨A.min' hne, j, k, ?_, hjk, ?_⟩
  · have hj : j ∈ A.erase (A.min' hne) := by rw [e]; simp
    exact A.min'_lt_of_mem_erase_min' hne hj
  · rw [← e, insert_erase hm]

/-- `C(3, n)` has at most `3 n - 6` edges. -/
lemma edges3 (n : ℕ) (hn : 4 ≤ n) : cyclicF 3 n 1 ≤ 3 * n - 6 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [cyclicF_card 3 _ 1 (by omega), show 1 + 1 = 2 from rfl]
  have hsub : Faces 3 (m + 3) 2 ⊆ ((range (m + 2)).image fun j => ({0, j + 1} : Finset ℕ)) ∪
      (((range (m + 1)).image fun i => ({i + 1, m + 2} : Finset ℕ)) ∪
        ((range m).image fun i => ({i + 1, i + 2} : Finset ℕ))) := by
    intro A hA
    obtain ⟨α, β, hl⟩ := linear_factor hA (by omega)
    obtain ⟨h1, h2, -⟩ := mem_Faces.1 hA
    obtain ⟨i, j, hij, rfl⟩ := sorted_two h2
    have hj : j < m + 3 := mem_range.1 (h1 (by simp))
    have hc : i = 0 ∨ j = m + 2 ∨ j = i + 1 := by
      by_contra hcon
      push Not at hcon
      have hij' : (i : ℝ) < j := by exact_mod_cast hij
      have hi1 : (i : ℝ) + 1 < j := by exact_mod_cast (by omega : i + 1 < j)
      have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      have hjm : (j : ℝ) < (m + 2 : ℕ) := by exact_mod_cast (by omega : j < m + 2)
      have a0 := hl 0 (by omega) (by simp; omega)
      have a1 := hl (i + 1) (by omega) (by simp; omega)
      have a2 := hl (m + 2) (by omega) (by simp; omega)
      rw [prod_pair hij.ne] at a0 a1 a2
      refine no_two_changes (α := α) (β := β) (a := 0) (b := i + 1) (c := m + 2) (by omega)
        (by omega) ?_ ?_ ?_
      · refine (mul_pos_iff_of_pos_left ?_).1 a0
        push_cast; nlinarith
      · have : ((i + 1 : ℕ) - (i : ℝ)) * ((i + 1 : ℕ) - (j : ℝ)) < 0 := by push_cast; nlinarith
        by_contra h; push Not at h
        exact absurd a1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg this.le h))
      · refine (mul_pos_iff_of_pos_left ?_).1 a2
        exact mul_pos (by linarith) (by linarith)
    simp only [mem_union, mem_image, mem_range]
    by_cases hi0 : i = 0
    · exact Or.inl ⟨j - 1, by omega, by rw [hi0, show j - 1 + 1 = j by omega]⟩
    · by_cases hjm : j = m + 2
      · exact Or.inr (Or.inl ⟨i - 1, by omega, by rw [hjm, show i - 1 + 1 = i by omega]⟩)
      · have hji : j = i + 1 := by omega
        exact Or.inr (Or.inr ⟨i - 1, by omega, by
          rw [hji, show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega]⟩)
  have c1 := card_le_card hsub
  have c2 := card_union_le ((range (m + 2)).image fun j => ({0, j + 1} : Finset ℕ))
    (((range (m + 1)).image fun i => ({i + 1, m + 2} : Finset ℕ)) ∪
        ((range m).image fun i => ({i + 1, i + 2} : Finset ℕ)))
  have c3 := card_union_le ((range (m + 1)).image fun i => ({i + 1, m + 2} : Finset ℕ))
        ((range m).image fun i => ({i + 1, i + 2} : Finset ℕ))
  have c4 := card_image_le (s := range (m + 2)) (f := fun j => ({0, j + 1} : Finset ℕ))
  have c5 := card_image_le (s := range (m + 1)) (f := fun i => ({i + 1, m + 2} : Finset ℕ))
  have c6 := card_image_le (s := range m) (f := fun i => ({i + 1, i + 2} : Finset ℕ))
  rw [card_range] at c4 c5 c6
  omega

/-- `C(4, n)` has at most `n (n - 3)` faces of dimension two. -/
lemma ridges4 (n : ℕ) (hn : 5 ≤ n) : cyclicF 4 n 2 ≤ n * (n - 3) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [cyclicF_card 4 _ 2 (by omega), show 2 + 1 = 3 from rfl]
  have hsub : Faces 4 (m + 4) 3 ⊆
      ((Pairs (m + 3)).image fun p => ({p.1, p.1 + 1, p.2 + 1} : Finset ℕ)) ∪
      (((Pairs (m + 2)).image fun p => ({p.1, p.2 + 1, p.2 + 2} : Finset ℕ)) ∪
        ((range m).image fun i => ({0, i + 2, m + 3} : Finset ℕ))) := by
    intro A hA
    obtain ⟨α, β, hl⟩ := linear_factor hA (by omega)
    obtain ⟨h1, h2, -⟩ := mem_Faces.1 hA
    obtain ⟨i, j, k, hij, hjk, rfl⟩ := sorted_three h2
    have hk : k < m + 4 := mem_range.1 (h1 (by simp))
    have hprod : ∀ x : ℕ, ∏ a ∈ ({i, j, k} : Finset ℕ), ((x : ℝ) - a) =
        ((x : ℝ) - i) * (((x : ℝ) - j) * ((x : ℝ) - k)) := by
      intro x
      rw [prod_insert (by simp; omega), prod_pair hjk.ne]
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
    have sgn_of_neg : ∀ x : ℕ, x < m + 4 → x ∉ ({i, j, k} : Finset ℕ) →
        ((x : ℝ) - i) * (((x : ℝ) - j) * ((x : ℝ) - k)) < 0 → α * x + β < 0 := by
      intro x hx hxA hneg
      have := hl x hx hxA
      rw [hprod] at this
      by_contra h; push Not at h
      exact absurd this (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hneg.le h))
    have sgn_of_pos : ∀ x : ℕ, x < m + 4 → x ∉ ({i, j, k} : Finset ℕ) →
        0 < ((x : ℝ) - i) * (((x : ℝ) - j) * ((x : ℝ) - k)) → 0 < α * x + β := by
      intro x hx hxA hpos
      have := hl x hx hxA
      rw [hprod] at this
      exact (mul_pos_iff_of_pos_left hpos).1 this
    have hc : j = i + 1 ∨ k = j + 1 ∨ (i = 0 ∧ k = m + 3) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      have hi1 : (i : ℝ) + 1 < j := by exact_mod_cast (by omega : i + 1 < j)
      have hj1 : (j : ℝ) + 1 < k := by exact_mod_cast (by omega : j + 1 < k)
      have b1 := sgn_of_pos (i + 1) (by omega) (by simp; omega) (by
        push_cast
        exact mul_pos (by linarith) (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
      have b2 := sgn_of_neg (j + 1) (by omega) (by simp; omega) (by
        push_cast
        exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_pos_of_neg (by linarith) (by linarith)))
      by_cases hi0 : i = 0
      · have hkm : k < m + 3 := by have := c3 hi0; omega
        have hkm' : (k : ℝ) < (m + 3 : ℕ) := by exact_mod_cast hkm
        have b3 := sgn_of_pos (m + 3) (by omega) (by simp; omega)
          (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))
        exact no_two_changes (by omega) (by omega) b1 b2 b3
      · have hi0' : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
        have b3 := sgn_of_neg 0 (by omega) (by simp; omega) (by
          push_cast
          exact mul_neg_of_neg_of_pos (by linarith)
            (mul_pos_of_neg_of_neg (by linarith) (by linarith)))
        refine no_two_changes (α := -α) (β := -β) (a := 0) (b := i + 1) (c := j + 1) (by omega)
          (by omega) ?_ ?_ ?_ <;> linarith
    simp only [mem_union, mem_image, mem_range]
    by_cases hji : j = i + 1
    · exact Or.inl ⟨(i, k - 1), mem_Pairs.2 ⟨by simp only; omega, by simp only; omega⟩, by
        simp only [hji, show k - 1 + 1 = k by omega]⟩
    · by_cases hkj : k = j + 1
      · exact Or.inr (Or.inl ⟨(i, j - 1), mem_Pairs.2 ⟨by simp only; omega, by simp only; omega⟩, by
          simp only [hkj, show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]⟩)
      · obtain ⟨hi0, hkm⟩ : i = 0 ∧ k = m + 3 := by tauto
        exact Or.inr (Or.inr ⟨j - 2, by omega, by
          rw [hi0, hkm, show j - 2 + 2 = j by omega]⟩)
  have c1 := card_le_card hsub
  have c2 := card_union_le ((Pairs (m + 3)).image fun p => ({p.1, p.1 + 1, p.2 + 1} : Finset ℕ))
      (((Pairs (m + 2)).image fun p => ({p.1, p.2 + 1, p.2 + 2} : Finset ℕ)) ∪
        ((range m).image fun i => ({0, i + 2, m + 3} : Finset ℕ)))
  have c3 := card_union_le ((Pairs (m + 2)).image fun p => ({p.1, p.2 + 1, p.2 + 2} : Finset ℕ))
        ((range m).image fun i => ({0, i + 2, m + 3} : Finset ℕ))
  have c4 := card_image_le (s := Pairs (m + 3)) (f := fun p => ({p.1, p.1 + 1, p.2 + 1} : Finset ℕ))
  have c5 := card_image_le (s := Pairs (m + 2)) (f := fun p => ({p.1, p.2 + 1, p.2 + 2} : Finset ℕ))
  have c6 := card_image_le (s := range m) (f := fun i => ({0, i + 2, m + 3} : Finset ℕ))
  rw [card_range] at c6
  have p1 := card_Pairs (m + 3)
  have p2 := card_Pairs (m + 2)
  have e : 2 * ((m + 4) * (m + 4 - 3)) + (m + 3) + (m + 2) =
      (m + 3) * (m + 3) + (m + 2) * (m + 2) + 2 * m := by
    rw [show m + 4 - 3 = m + 1 by omega]; ring
  omega

/-! ### Facets in dimension five -/

/-- `C(5, n)` has `(n - 3) (n - 4)` facets. -/
theorem facets5 (n : ℕ) (hn : 6 ≤ n) : cyclicF 5 n 4 = (n - 3) * (n - 4) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [cyclicF_card 5 _ 4 (by omega), show 4 + 1 = 5 from rfl]
  have hP := card_Pairs (m + 1)
  have e : (m + 4 - 3) * (m + 4 - 4) + (m + 1) = (m + 1) * (m + 1) := by
    rw [show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]; ring
  refine le_antisymm ?_ ?_
  · have hsub : Faces 5 (m + 4) 5 ⊆
        ((Pairs (m + 1)).image fun p => ({0, p.1 + 1, p.1 + 2, p.2 + 2, p.2 + 3} : Finset ℕ)) ∪
        ((Pairs (m + 1)).image fun p => ({p.1, p.1 + 1, p.2 + 1, p.2 + 2, m + 3} : Finset ℕ)) := by
      intro A hA
      obtain ⟨h1, h2, -⟩ := mem_Faces.1 hA
      obtain ⟨ε, hε, hg⟩ := gale hA
      obtain ⟨i, j, hij, hodd⟩ := sorted_two (A := odds A) (by rw [card_odds, h2])
      have hj : j + 1 < m + 4 :=
        lt_of_above h1 (mem_filter.1 (by rw [hodd]; simp : j ∈ odds A)).2
      have hc : ε = 0 ∨ ε = 1 := by omega
      rw [mem_union, mem_image, mem_image]
      rcases hc with rfl | rfl
      · left
        have hA' : A = {0, i, i + 1, j, j + 1} := by
          ext t
          by_cases ht : t < m + 4
          · rw [recon0 hg t ht, hodd, h2]
            simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, and_true]
            omega
          · refine ⟨fun h => absurd (mem_range.1 (h1 h)) ht, fun h => ?_⟩
            simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h; omega
        have hi0 : i ≠ 0 := by
          rintro rfl
          have : A ⊆ {0, 1, j, j + 1} := by
            rw [hA']; intro x; simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff]; omega
          have := (card_le_card this).trans card_le_four; omega
        have hji : j ≠ i + 1 := by
          rintro rfl
          have : A ⊆ {0, i, i + 1, i + 1 + 1} := by
            rw [hA']; intro x; simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff]; omega
          have := (card_le_card this).trans card_le_four; omega
        refine ⟨(i - 1, j - 2), mem_Pairs.2 ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
        rw [hA']; ext x; simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff]; omega
      · right
        have hA' : ∀ x, x ∈ A ↔ x = i ∨ x + 1 = i ∨ x = j ∨ x + 1 = j ∨ x = m + 3 := by
          intro t
          by_cases ht : t < m + 4
          · rw [recon1 h1 hg t ht, hodd]
            simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff]
            omega
          · exact ⟨fun h => absurd (mem_range.1 (h1 h)) ht, fun h => by omega⟩
        have hi0 : i ≠ 0 := by
          rintro rfl
          have : A ⊆ {0, j - 1, j, m + 3} := by
            intro x; rw [hA']; simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff]; omega
          have := (card_le_card this).trans card_le_four; omega
        have hji : j ≠ i + 1 := by
          rintro rfl
          have : A ⊆ {i - 1, i, i + 1, m + 3} := by
            intro x; rw [hA']; simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff]; omega
          have := (card_le_card this).trans card_le_four; omega
        refine ⟨(i - 1, j - 2), mem_Pairs.2 ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
        ext x; rw [hA']; simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff]; omega
    have c1 := card_le_card hsub
    have c2 := card_union_le
      ((Pairs (m + 1)).image fun p => ({0, p.1 + 1, p.1 + 2, p.2 + 2, p.2 + 3} : Finset ℕ))
      ((Pairs (m + 1)).image fun p => ({p.1, p.1 + 1, p.2 + 1, p.2 + 2, m + 3} : Finset ℕ))
    have c3 := card_image_le (s := Pairs (m + 1))
      (f := fun p => ({0, p.1 + 1, p.1 + 2, p.2 + 2, p.2 + 3} : Finset ℕ))
    have c4 := card_image_le (s := Pairs (m + 1))
      (f := fun p => ({p.1, p.1 + 1, p.2 + 1, p.2 + 2, m + 3} : Finset ℕ))
    omega
  · have := card_two_images (Pairs (m + 1)) (Pairs (m + 1)) (Faces 5 (m + 3 + 1) 5)
      (fun p => {0, p.1 + 1, p.1 + 1 + 1, p.2 + 2, p.2 + 2 + 1})
      (fun p => {p.1, p.1 + 1, p.2 + 1, p.2 + 1 + 1, m + 3})
      (fun p hp => by
        obtain ⟨h1, h2⟩ := mem_Pairs.1 hp
        refine mem_Faces.2 ⟨fun x hx => ?_,
          card_five (by omega) (by omega) (by omega) (by omega), face5 _ _ _⟩
        simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at hx; rw [mem_range]; omega)
      (fun p hp => by
        obtain ⟨h1, h2⟩ := mem_Pairs.1 hp
        refine mem_Faces.2 ⟨fun x hx => ?_,
          card_five (by omega) (by omega) (by omega) (by omega), face5' _ _ _⟩
        simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at hx; rw [mem_range]; omega)
      (fun p hp q hq h => by
        obtain ⟨p1, p2⟩ := mem_Pairs.1 hp
        obtain ⟨q1, q2⟩ := mem_Pairs.1 hq
        have h1 := Finset.ext_iff.1 h (p.1 + 1)
        have h2 := Finset.ext_iff.1 h (q.1 + 1)
        have h3 := Finset.ext_iff.1 h (p.2 + 2 + 1)
        have h4 := Finset.ext_iff.1 h (q.2 + 2 + 1)
        simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2 h3 h4
        exact Prod.ext (by omega) (by omega))
      (fun p hp q hq h => by
        obtain ⟨p1, p2⟩ := mem_Pairs.1 hp
        obtain ⟨q1, q2⟩ := mem_Pairs.1 hq
        have h1 := Finset.ext_iff.1 h p.1
        have h2 := Finset.ext_iff.1 h q.1
        have h3 := Finset.ext_iff.1 h (p.2 + 1 + 1)
        have h4 := Finset.ext_iff.1 h (q.2 + 1 + 1)
        simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2 h3 h4
        exact Prod.ext (by omega) (by omega))
      (fun p hp q hq h => by
        obtain ⟨p1, p2⟩ := mem_Pairs.1 hp
        obtain ⟨q1, q2⟩ := mem_Pairs.1 hq
        have h1 := Finset.ext_iff.1 h 0
        have h2 := Finset.ext_iff.1 h (m + 3)
        have h3 := Finset.ext_iff.1 h 1
        have h4 := Finset.ext_iff.1 h (p.1 + 1 + 1)
        have h5 := Finset.ext_iff.1 h (p.2 + 2)
        have h6 := Finset.ext_iff.1 h (q.2 + 1)
        have h7 := Finset.ext_iff.1 h (q.2 + 1 + 1)
        simp only [mem_insert, mem_singleton, true_or, or_true, iff_true, true_iff] at h1 h2 h3 h4 h5 h6 h7
        omega)
    have e2 : m + 3 + 1 = m + 4 := rfl
    rw [e2] at this
    omega

end EulerianLatticeUpperBound
