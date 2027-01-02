import Conjectures.Erdos132RareDistances.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Finset.Sort

/-!
# Common values of two translated cosine families

A sequence of points on the curve `cos y = A + B cos x` whose coordinates lie, after all
translations by two sets `U`, `V`, in two small sets, is short.  The proof compares consecutive
points and uses no incidence theorem.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- Elements of `S` in a half-open interval. -/
def gap (S : Finset ℝ) (a b : ℝ) : ℕ := (S.filter fun s => a ≤ s ∧ s < b).card

theorem gap_add (S : Finset ℝ) {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    gap S a b + gap S b c = gap S a c := by
  unfold gap
  rw [← card_union_of_disjoint]
  · congr 1; ext s; simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩)
      · exact ⟨h, h3, h4.trans_le h2⟩
      · exact ⟨h, h1.trans h3, h4⟩
    · rintro ⟨h, h3, h4⟩
      rcases lt_or_ge s b with h5 | h5
      · exact Or.inl ⟨h, h3, h5⟩
      · exact Or.inr ⟨h, h5, h4⟩
  · rw [disjoint_left]; intro s hs hs'
    exact absurd (mem_filter.1 hs).2.2 (not_lt.2 (mem_filter.1 hs').2.1)

theorem sum_gap (S : Finset ℝ) (x : ℕ → ℝ) (m : ℕ) (hx : ∀ i < m, x i < x (i + 1)) :
    x 0 ≤ x m ∧ ∑ i ∈ range m, gap S (x i) (x (i + 1)) = gap S (x 0) (x m) := by
  induction m with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    rw [range_zero, sum_empty, gap, eq_comm, card_eq_zero, filter_eq_empty_iff]
    exact fun s _ h => absurd h.2 (not_lt.2 h.1)
  | succ m ih =>
    have ih := ih fun i hi => hx i (by omega)
    have h := hx m (by omega)
    exact ⟨ih.1.trans h.le, by rw [sum_range_succ, ih.2, gap_add S ih.1 h.le]⟩

/-- Few consecutive intervals contain many elements. -/
theorem card_wide (S : Finset ℝ) (x : ℕ → ℝ) (m w : ℕ) (hx : ∀ i < m, x i < x (i + 1)) :
    ((range m).filter fun i => w < gap S (x i) (x (i + 1))).card * (w + 1) ≤ S.card := by
  rw [← smul_eq_mul, ← sum_const]
  calc _ ≤ ∑ i ∈ (range m).filter fun i => w < gap S (x i) (x (i + 1)), gap S (x i) (x (i + 1)) :=
        sum_le_sum fun i hi => (mem_filter.1 hi).2
    _ ≤ ∑ i ∈ range m, gap S (x i) (x (i + 1)) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := (sum_gap S x m hx).2
    _ ≤ _ := card_le_card (filter_subset _ _)

/-- Pairs of elements of `S` with at most `w` elements between them. -/
def near (S : Finset ℝ) (w : ℕ) : Finset (ℝ × ℝ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ gap S p.1 p.2 ≤ w

theorem card_near (S : Finset ℝ) (w : ℕ) : (near S w).card ≤ S.card * w := by
  have : near S w ⊆ S.biUnion fun s =>
      ((S.filter fun t => s < t ∧ gap S s t ≤ w).image fun t => (s, t)) := by
    rintro ⟨s, t⟩ h
    simp only [near, mem_filter, mem_product] at h
    simp only [mem_biUnion, mem_image, mem_filter, Prod.mk.injEq]
    exact ⟨s, h.1.1, t, ⟨h.1.2, h.2⟩, rfl, rfl⟩
  refine (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun s hs => card_image_le.trans ?_)
  have h : (S.filter fun t => s < t ∧ gap S s t ≤ w).card ≤ (Icc 1 w).card := by
    refine card_le_card_of_injOn (gap S s) ?_ ?_
    · intro t ht
      have ht := mem_filter.1 ht
      refine mem_coe.2 (mem_Icc.2 ⟨card_pos.2 ⟨s, mem_filter.2 ⟨hs, le_rfl, ht.2.1⟩⟩, ht.2.2⟩)
    · have key : ∀ t ∈ S, ∀ t' ∈ S, s < t → t < t' → gap S s t < gap S s t' := by
        intro t ht t' _ h1 h2
        rw [← gap_add S h1.le h2.le]
        exact Nat.lt_add_of_pos_right (card_pos.2 ⟨t, mem_filter.2 ⟨ht, le_rfl, h2⟩⟩)
      intro t ht t' ht' he
      have ht := mem_filter.1 ht; have ht' := mem_filter.1 ht'
      rcases lt_trichotomy t t' with h | h | h
      · exact absurd he (key t ht.1 t' ht'.1 ht.2.1 h).ne
      · exact h
      · exact absurd he (key t' ht'.1 t ht.1 ht'.2.1 h).ne'
  simpa using h

/-- The squeezing estimate. -/
theorem squeeze (m N : ℕ) (x y : ℕ → ℝ) (U V S S' : Finset ℝ)
    (hx : ∀ i < m, x i < x (i + 1)) (hy : ∀ i < m, y i < y (i + 1))
    (hU : ∀ i ≤ m, ∀ u ∈ U, x i - u ∈ S) (hV : ∀ i ≤ m, ∀ v ∈ V, y i - v ∈ S')
    (hS : S.card ≤ N) (hS' : S'.card ≤ N)
    (hmult : ∀ h k : ℝ, ((range m).filter fun i => x (i + 1) - x i = h ∧ y (i + 1) - y i = k).card ≤ 4) :
    m ^ 3 * (U.card * V.card) ≤ 108 * N ^ 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set w := 3 * N / m with hw
  have hw1 : m * w ≤ 3 * N := Nat.mul_div_le _ _
  have hw2 : 3 * N < m * (w + 1) := Nat.lt_mul_div_succ _ hm
  have wide : ∀ (T : Finset ℝ) (z : ℕ → ℝ), T.card ≤ N → (∀ i < m, z i < z (i + 1)) →
      3 * ((range m).filter fun i => w < gap T (z i) (z (i + 1))).card ≤ m := by
    intro T z hT hz
    have h := card_wide T z m w hz
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_right (w + 1) hc.le
    nlinarith
  -- good triples
  let Z : Finset (ℕ × ℝ × ℝ) := ((range m) ×ˢ U ×ˢ V).filter fun t =>
    gap S (x t.1 - t.2.1) (x (t.1 + 1) - t.2.1) ≤ w ∧
    gap S' (y t.1 - t.2.2) (y (t.1 + 1) - t.2.2) ≤ w
  have hZ : m * (U.card * V.card) ≤ 3 * Z.card := by
    have h1 : Z.card = ∑ p ∈ U ×ˢ V, ((range m).filter fun i =>
        gap S (x i - p.1) (x (i + 1) - p.1) ≤ w ∧ gap S' (y i - p.2) (y (i + 1) - p.2) ≤ w).card := by
      simp only [Z, card_filter]
      rw [sum_product_right]
    rw [h1, mul_sum, ← card_product, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun p hp => ?_
    have a1 := wide S (fun i => x i - p.1) hS fun i hi => by simpa using hx i hi
    have a2 := wide S' (fun i => y i - p.2) hS' fun i hi => by simpa using hy i hi
    have h2 : range m ⊆ ((range m).filter fun i =>
        gap S (x i - p.1) (x (i + 1) - p.1) ≤ w ∧ gap S' (y i - p.2) (y (i + 1) - p.2) ≤ w) ∪
        (((range m).filter fun i => w < gap S (x i - p.1) (x (i + 1) - p.1)) ∪
         ((range m).filter fun i => w < gap S' (y i - p.2) (y (i + 1) - p.2))) := by
      intro i hi
      simp only [mem_union, mem_filter, hi, true_and, ← not_le]
      tauto
    have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    rw [card_range] at h3
    omega
  have hZ2 : Z.card ≤ 4 * (near S w ×ˢ near S' w).card := by
    refine card_le_mul_card_image_of_maps_to
      (f := fun t => ((x t.1 - t.2.1, x (t.1 + 1) - t.2.1), (y t.1 - t.2.2, y (t.1 + 1) - t.2.2)))
      ?_ 4 ?_
    · intro t ht
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 ht
      simp only [mem_product, mem_range] at h1
      obtain ⟨hi, hu, hv⟩ := h1
      refine (mem_product.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hU _ hi.le _ hu, hU _ hi _ hu⟩, ?_, h2⟩,
        mem_filter.2 ⟨mem_product.2 ⟨hV _ hi.le _ hv, hV _ hi _ hv⟩, ?_, h3⟩⟩)
      · simpa using hx _ hi
      · simpa using hy _ hi
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
      refine (card_le_card_of_injOn (fun t => t.1) ?_ ?_).trans (hmult (b - a) (d - c))
      · intro t ht
        obtain ⟨h1, h2⟩ := mem_filter.1 ht
        simp only [Prod.mk.injEq] at h2
        refine mem_coe.2 (mem_filter.2 ⟨(mem_product.1 (mem_filter.1 h1).1).1, ?_, ?_⟩)
        · linarith [h2.1.1, h2.1.2]
        · linarith [h2.2.1, h2.2.2]
      · rintro ⟨i, u, v⟩ ht ⟨i', u', v'⟩ ht' he
        have h2 := (mem_filter.1 ht).2; have h2' := (mem_filter.1 ht').2
        simp only [Prod.mk.injEq] at h2 h2' he ⊢
        subst he
        exact ⟨rfl, by linarith [h2.1.1, h2'.1.1], by linarith [h2.2.1, h2'.2.1]⟩
  have n1 := card_near S w; have n2 := card_near S' w
  rw [card_product] at hZ2
  have n3 : m * (near S w).card ≤ 3 * N ^ 2 := by
    calc m * (near S w).card ≤ m * (S.card * w) := Nat.mul_le_mul_left _ n1
      _ = S.card * (m * w) := by ring
      _ ≤ N * (3 * N) := Nat.mul_le_mul hS hw1
      _ = _ := by ring
  have n4 : m * (near S' w).card ≤ 3 * N ^ 2 := by
    calc m * (near S' w).card ≤ m * (S'.card * w) := Nat.mul_le_mul_left _ n2
      _ = S'.card * (m * w) := by ring
      _ ≤ N * (3 * N) := Nat.mul_le_mul hS' hw1
      _ = _ := by ring
  calc m ^ 3 * (U.card * V.card) = m ^ 2 * (m * (U.card * V.card)) := by ring
    _ ≤ m ^ 2 * (3 * (4 * ((near S w).card * (near S' w).card))) :=
        Nat.mul_le_mul_left _ (hZ.trans (Nat.mul_le_mul_left _ hZ2))
    _ = 12 * ((m * (near S w).card) * (m * (near S' w).card)) := by ring
    _ ≤ 12 * ((3 * N ^ 2) * (3 * N ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul n3 n4)
    _ = _ := by ring

/-- The squeezing estimate for sequences that are monotone in either direction. -/
theorem squeeze_signed (m N : ℕ) (x y : ℕ → ℝ) (U V S S' : Finset ℝ)
    (hx : (∀ i < m, x i < x (i + 1)) ∨ (∀ i < m, x (i + 1) < x i))
    (hy : (∀ i < m, y i < y (i + 1)) ∨ (∀ i < m, y (i + 1) < y i))
    (hU : ∀ i ≤ m, ∀ u ∈ U, x i - u ∈ S) (hV : ∀ i ≤ m, ∀ v ∈ V, y i - v ∈ S')
    (hS : S.card ≤ N) (hS' : S'.card ≤ N)
    (hmult : ∀ h k : ℝ, ((range m).filter fun i => x (i + 1) - x i = h ∧ y (i + 1) - y i = k).card ≤ 4) :
    m ^ 3 * (U.card * V.card) ≤ 108 * N ^ 4 := by
  have red : ∀ (z : ℕ → ℝ) (W T : Finset ℝ),
      ((∀ i < m, z i < z (i + 1)) ∨ (∀ i < m, z (i + 1) < z i)) → (∀ i ≤ m, ∀ u ∈ W, z i - u ∈ T) →
      T.card ≤ N → ∃ (e : ℝ) (W' T' : Finset ℝ), e * e = 1 ∧ (∀ i < m, e * z i < e * z (i + 1)) ∧
        (∀ i ≤ m, ∀ u ∈ W', e * z i - u ∈ T') ∧ T'.card ≤ N ∧ W'.card = W.card := by
    rintro z W T (h | h) hW hT
    · exact ⟨1, W, T, by norm_num, by simpa using h, by simpa using hW, hT, rfl⟩
    · refine ⟨-1, W.image Neg.neg, T.image Neg.neg, by norm_num, by simpa using h, ?_,
        card_image_le.trans hT, card_image_of_injective _ neg_injective⟩
      intro i hi u hu
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
      exact mem_image.2 ⟨_, hW i hi v hv, by ring⟩
  obtain ⟨e, U', T, he, h1, h2, h3, h4⟩ := red x U S hx hU hS
  obtain ⟨f, V', T', hf, g1, g2, g3, g4⟩ := red y V S' hy hV hS'
  rw [← h4, ← g4]
  refine squeeze m N _ _ U' V' T T' h1 g1 h2 g2 h3 g3 fun h k => ?_
  refine (card_le_card fun i hi => ?_).trans (hmult (e * h) (f * k))
  simp only [mem_filter] at hi ⊢
  refine ⟨hi.1, ?_, ?_⟩
  · rw [← hi.2.1]; linear_combination (-(x (i + 1) - x i)) * he
  · rw [← hi.2.2]; linear_combination (-(y (i + 1) - y i)) * hf

/-! ### The cosine curve -/

private theorem root_aux {M e G t : ℝ} (he : e ≠ 0) (ht : t ^ 2 = 4)
    (h : M ^ 2 - 4 * e ^ 2 * (1 - t ^ 2) * G ^ 2 = 0) : G = 0 := by
  rw [ht] at h
  have h1 : (e * G) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg M]) (sq_nonneg _)
  exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)).resolve_left he

open Polynomial in
/-- A chord of the curve `cos y = A + B cos x` has boundedly many translates on the curve. -/
theorem trig_poly (A B h k : ℝ) (hB : 0 < B) (hAB : ¬ (A = 0 ∧ B = 1)) (hh : Real.sin h ≠ 0)
    (hk : Real.sin k ≠ 0) : ∃ R : ℝ[X], R ≠ 0 ∧ R.natDegree ≤ 4 ∧ ∀ x y : ℝ,
      Real.cos y = A + B * Real.cos x → Real.cos (y + k) = A + B * Real.cos (x + h) →
      R.eval (Real.cos x) = 0 := by
  set ch := Real.cos h
  set sh := Real.sin h
  set ck := Real.cos k
  set sk := Real.sin k
  have h1 : ch ^ 2 + sh ^ 2 = 1 := Real.cos_sq_add_sin_sq h
  have h2 : ck ^ 2 + sk ^ 2 = 1 := Real.cos_sq_add_sin_sq k
  set g := A * (ck - 1)
  set a := B * (ck - ch)
  set e := B * sh
  have he : e ≠ 0 := mul_ne_zero hB.ne' hh
  let M : ℝ[X] := C (-sk ^ 2 * B ^ 2 - a ^ 2 + e ^ 2) * X ^ 2 + C (-2 * sk ^ 2 * A * B - 2 * g * a) * X
    + C (sk ^ 2 * (1 - A ^ 2) - g ^ 2 - e ^ 2)
  let R : ℝ[X] := M ^ 2 - C (4 * e ^ 2) * (1 - X ^ 2) * (C g + C a * X) ^ 2
  have hR : ∀ t, R.eval t = (sk ^ 2 * (1 - (A + B * t) ^ 2) - (g + a * t) ^ 2 - e ^ 2 * (1 - t ^ 2)) ^ 2
      - 4 * e ^ 2 * (1 - t ^ 2) * (g + a * t) ^ 2 := by
    intro t; simp only [R, M, eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_one]; ring
  refine ⟨R, ?_, ?_, ?_⟩
  · intro h0
    have H : ∀ t, (sk ^ 2 * (1 - (A + B * t) ^ 2) - (g + a * t) ^ 2 - e ^ 2 * (1 - t ^ 2)) ^ 2
      - 4 * e ^ 2 * (1 - t ^ 2) * (g + a * t) ^ 2 = 0 := fun t => by rw [← hR, h0, eval_zero]
    have p1 : sk ^ 2 * (1 - (A + B * 1) ^ 2) - (g + a * 1) ^ 2 - e ^ 2 * (1 - 1 ^ 2) = 0 := by
      have := H 1; exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have p2 : sk ^ 2 * (1 - (A + B * (-1)) ^ 2) - (g + a * (-1)) ^ 2 - e ^ 2 * (1 - (-1) ^ 2) = 0 := by
      have := H (-1); exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have p3 : g + a * 2 = 0 := root_aux he (by norm_num) (H 2)
    have p4 : g + a * (-2) = 0 := root_aux he (by norm_num) (H (-2))
    have ga : g = 0 := by linarith
    have aa : a = 0 := by linarith
    have cc : ck = ch := by
      have := (mul_eq_zero.1 aa).resolve_left hB.ne'; linarith
    rw [ga, aa] at p1 p2
    have hsk : 0 < sk ^ 2 := by positivity
    have q1 : (A + B) ^ 2 = 1 := by
      have : sk ^ 2 * (1 - (A + B) ^ 2) = 0 := by linear_combination p1
      have := (mul_eq_zero.1 this).resolve_left hsk.ne'; linarith
    have q2 : (A - B) ^ 2 = 1 := by
      have : sk ^ 2 * (1 - (A - B) ^ 2) = 0 := by linear_combination p2
      have := (mul_eq_zero.1 this).resolve_left hsk.ne'; linarith
    have q3 : A = 0 := by
      have : A * B = 0 := by nlinarith
      exact (mul_eq_zero.1 this).resolve_right hB.ne'
    refine hAB ⟨q3, ?_⟩
    rw [q3] at q1
    nlinarith
  · simp only [R, M]; compute_degree
  · intro x y e1 e2
    rw [hR]
    rw [Real.cos_add, Real.cos_add] at e2
    have s1 := Real.cos_sq_add_sin_sq x
    have s2 := Real.cos_sq_add_sin_sq y
    have l : Real.sin y * sk = (g + a * Real.cos x) + e * Real.sin x := by
      rw [e1] at e2; simp only [g, a, e]; linear_combination -e2
    have l2 : sk ^ 2 * (1 - (A + B * Real.cos x) ^ 2) - (g + a * Real.cos x) ^ 2
        - e ^ 2 * (1 - Real.cos x ^ 2) = 2 * e * Real.sin x * (g + a * Real.cos x) := by
      have : (Real.sin y * sk) ^ 2 = ((g + a * Real.cos x) + e * Real.sin x) ^ 2 := by rw [l]
      rw [← e1]
      linear_combination this - sk ^ 2 * s2 + e ^ 2 * s1
    rw [l2]
    linear_combination 4 * e ^ 2 * (g + a * Real.cos x) ^ 2 * s1

/-- On each interval `[kπ, (k+1)π)` the cosine is strictly monotone in one direction. -/
theorem cos_piece (k : ℤ) : (∀ x y : ℝ, ⌊x / Real.pi⌋ = k → ⌊y / Real.pi⌋ = k → Real.cos x < Real.cos y → x < y) ∨
    (∀ x y : ℝ, ⌊x / Real.pi⌋ = k → ⌊y / Real.pi⌋ = k → Real.cos x < Real.cos y → y < x) := by
  have pp := Real.pi_pos
  have key : ∀ x : ℝ, ⌊x / Real.pi⌋ = k → x - k * Real.pi ∈ Set.Icc 0 Real.pi := by
    intro x hx
    obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 hx
    rw [le_div_iff₀ pp] at h1; rw [div_lt_iff₀ pp] at h2
    constructor <;> nlinarith
  rcases Int.even_or_odd k with he | ho
  · right; intro x y hx hy hc
    have hx := key x hx; have hy := key y hy
    have e1 := Real.cos_sub_int_mul_pi x k; have e2 := Real.cos_sub_int_mul_pi y k
    rw [he.neg_one_zpow, one_mul] at e1 e2
    rw [← e1, ← e2] at hc
    have := (Real.strictAntiOn_cos.lt_iff_gt hx hy).1 hc
    linarith
  · left; intro x y hx hy hc
    have hx := key x hx; have hy := key y hy
    have e1 := Real.cos_sub_int_mul_pi x k; have e2 := Real.cos_sub_int_mul_pi y k
    rw [ho.neg_one_zpow] at e1 e2
    have hc : Real.cos (y - k * Real.pi) < Real.cos (x - k * Real.pi) := by rw [e1, e2]; linarith
    have := (Real.strictAntiOn_cos.lt_iff_gt hy hx).1 hc
    linarith

theorem sin_ne_of_piece {k : ℤ} {x y : ℝ} (hx : ⌊x / Real.pi⌋ = k) (hy : ⌊y / Real.pi⌋ = k)
    (hne : x ≠ y) : Real.sin (y - x) ≠ 0 := by
  have pp := Real.pi_pos
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (hy.trans hx.symm)
  rw [← sub_div, abs_div, abs_of_pos pp, div_lt_one pp, abs_lt] at h1
  intro h0
  rw [Real.sin_eq_zero_iff_of_lt_of_lt h1.1 h1.2] at h0
  exact hne (by linarith)

end

end Erdos132RareDistances
