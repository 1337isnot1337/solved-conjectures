import Conjectures.LetacUnfairDice.Partners

/-!
# The rectangle lemma

Indicator polynomials of weight classes.  If `DE = UH` as sum multisets, where all the relevant
products have coefficients zero or one, then `U` and `D` are translates.
-/

namespace LetacUnfairDice

open Finset Polynomial

/-- Representation count of `m` in `X + Y`. -/
def r2 (X Y : Finset ℤ) (m : ℤ) : ℕ := rr (X ×ˢ Y) m

/-- The normalized indicator polynomial of a nonempty finite set of integers. -/
noncomputable def npoly (A : Finset ℤ) (hA : A.Nonempty) : ℤ[X] :=
  ∑ x ∈ A, (X : ℤ[X]) ^ (x - A.min' hA).toNat

lemma npoly_coeff (A : Finset ℤ) (hA : A.Nonempty) (k : ℕ) :
    (npoly A hA).coeff k = ((A.filter (fun x => (x - A.min' hA).toNat = k)).card : ℤ) := by
  simp only [npoly, finsetSum_coeff, coeff_X_pow]
  rw [card_filter]; push_cast
  apply sum_congr rfl; intro x _
  split_ifs <;> simp_all [eq_comm]

lemma npoly_mul_coeff (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) (k : ℕ) :
    (npoly A hA * npoly B hB).coeff k = (r2 A B (k + A.min' hA + B.min' hB) : ℤ) := by
  simp only [npoly, sum_mul_sum, finsetSum_coeff, ← pow_add, coeff_X_pow]
  rw [r2, rr, card_filter, sum_product]
  push_cast
  apply sum_congr rfl; intro x hx
  apply sum_congr rfl; intro y hy
  have := A.min'_le _ hx; have := B.min'_le _ hy
  split_ifs with h1 h2 h2 <;> first | rfl | omega

lemma r2_pos {A B : Finset ℤ} {x y : ℤ} (hx : x ∈ A) (hy : y ∈ B) : 1 ≤ r2 A B (x + y) := by
  unfold r2 rr
  apply card_pos.mpr
  exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, rfl⟩⟩

lemma r2_pos_iff {A B : Finset ℤ} {m : ℤ} : 1 ≤ r2 A B m ↔ ∃ x ∈ A, ∃ y ∈ B, x + y = m := by
  unfold r2 rr
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    rw [mem_filter, mem_product] at h
    exact ⟨x, h.1.1, y, h.1.2, h.2⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, h⟩⟩

lemma coeff_mul_of_low (P w : ℤ[X]) (k : ℕ) (hw : ∀ j < k, w.coeff j = 0) :
    (P * w).coeff k = P.coeff 0 * w.coeff k := by
  rw [coeff_mul, sum_eq_single (0, k)]
  · intro x hx hne
    rw [mem_antidiagonal] at hx
    have : x.2 < k := by
      rcases x with ⟨i, j⟩
      simp only at hx ⊢
      by_contra h
      apply hne; ext <;> simp <;> omega
    rw [hw _ this, mul_zero]
  · intro h; exact absurd (mem_antidiagonal.mpr (by simp)) h

lemma coeff_mul_of_low2 (u v : ℤ[X]) (k : ℕ) (hk : 1 ≤ k) (hu : ∀ j < k, u.coeff j = 0)
    (hv : ∀ j < k, v.coeff j = 0) : (u * v).coeff k = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  intro x hx
  rw [mem_antidiagonal] at hx
  by_cases h : x.1 < k
  · rw [hu _ h, zero_mul]
  · rw [hv x.2 (by omega), mul_zero]

/-- If `AB = C²` for zero-one polynomials with constant term one, then `A = C`. -/
lemma first_diff (A B C : ℤ[X]) (hA : ∀ k, A.coeff k = 0 ∨ A.coeff k = 1)
    (hB : ∀ k, B.coeff k = 0 ∨ B.coeff k = 1) (hC : ∀ k, C.coeff k = 0 ∨ C.coeff k = 1)
    (hA0 : A.coeff 0 = 1) (hB0 : B.coeff 0 = 1) (hC0 : C.coeff 0 = 1) (h : A * B = C * C) :
    A = C := by
  classical
  by_contra hne
  have hex : ∃ k, (A - C).coeff k ≠ 0 ∨ (B - C).coeff k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext k
    have := (hcon k).1
    rw [coeff_sub, sub_eq_zero] at this
    exact this
  set k := Nat.find hex with hk
  have hspec : (A - C).coeff k ≠ 0 ∨ (B - C).coeff k ≠ 0 := Nat.find_spec hex
  have hmin : ∀ j < k, (A - C).coeff j = 0 ∧ (B - C).coeff j = 0 := by
    intro j hj
    have := Nat.find_min hex hj
    push Not at this
    exact this
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this] at hspec
    simp [coeff_sub, hA0, hB0, hC0] at hspec
  have heq : C * (A - C) + C * (B - C) + (A - C) * (B - C) = 0 := by
    linear_combination h
  have hc := congrArg (fun P => P.coeff k) heq
  simp only [coeff_add, coeff_zero] at hc
  rw [coeff_mul_of_low C (A - C) k (fun j hj => (hmin j hj).1),
    coeff_mul_of_low C (B - C) k (fun j hj => (hmin j hj).2),
    coeff_mul_of_low2 (A - C) (B - C) k hk1 (fun j hj => (hmin j hj).1)
      (fun j hj => (hmin j hj).2), hC0] at hc
  simp only [coeff_sub] at hc hspec
  have := hA k; have := hB k; have := hC k
  omega

/-- The generic rectangle lemma: `U` is a translate of `D`. -/
theorem rect_generic (D U E H : Finset ℤ) (hD : D.Nonempty) (hU : U.Nonempty) (hE : E.Nonempty)
    (hH : H.Nonempty) (heq : ∀ m, r2 D E m = r2 U H m) (hUE : ∀ m, r2 U E m ≤ 1)
    (hDH : ∀ m, r2 D H m ≤ 1) (hDE : ∀ m, r2 D E m ≤ 1) :
    ∀ x ∈ U, x - U.min' hU + D.min' hD ∈ D := by
  set mD := D.min' hD; set mU := U.min' hU; set mE := E.min' hE; set mH := H.min' hH
  have hmin : mD + mE = mU + mH := by
    have h1 := r2_pos (D.min'_mem hD) (E.min'_mem hE)
    have h2 := r2_pos (U.min'_mem hU) (H.min'_mem hH)
    rw [heq] at h1; rw [← heq] at h2
    obtain ⟨x, hx, y, hy, hxy⟩ := r2_pos_iff.mp h1
    obtain ⟨x', hx', y', hy', hxy'⟩ := r2_pos_iff.mp h2
    have := U.min'_le _ hx; have := H.min'_le _ hy
    have := D.min'_le _ hx'; have := E.min'_le _ hy'
    omega
  set A1 := npoly U hU * npoly E hE
  set B1 := npoly D hD * npoly H hH
  set C1 := npoly D hD * npoly E hE
  have hC2 : npoly U hU * npoly H hH = C1 := by
    ext k
    rw [npoly_mul_coeff, npoly_mul_coeff, heq]
    congr 2; omega
  have h01 : ∀ (X Y : Finset ℤ) (hX : X.Nonempty) (hY : Y.Nonempty), (∀ m, r2 X Y m ≤ 1) →
      (∀ k, (npoly X hX * npoly Y hY).coeff k = 0 ∨ (npoly X hX * npoly Y hY).coeff k = 1) ∧
      (npoly X hX * npoly Y hY).coeff 0 = 1 := by
    intro X Y hX hY h1
    refine ⟨fun k => ?_, ?_⟩
    · rw [npoly_mul_coeff]
      have := h1 (k + X.min' hX + Y.min' hY)
      interval_cases (r2 X Y (k + X.min' hX + Y.min' hY)) <;> simp
    · rw [npoly_mul_coeff]
      have := h1 (X.min' hX + Y.min' hY)
      have h2 := r2_pos (X.min'_mem hX) (Y.min'_mem hY)
      have : r2 X Y (X.min' hX + Y.min' hY) = 1 := by omega
      simp only [Nat.cast_zero, zero_add, this, Nat.cast_one]
  obtain ⟨hA01, hA0⟩ := h01 U E hU hE hUE
  obtain ⟨hB01, hB0⟩ := h01 D H hD hH hDH
  obtain ⟨hC01, hC0⟩ := h01 D E hD hE hDE
  have hprod : A1 * B1 = C1 * C1 := by
    have : A1 * B1 = C1 * (npoly U hU * npoly H hH) := by simp only [A1, B1, C1]; ring
    rw [this, hC2]
  have hAC := first_diff A1 B1 C1 hA01 hB01 hC01 hA0 hB0 hC0 hprod
  have hE0 : npoly E hE ≠ 0 := by
    intro h0
    have := congrArg (fun P => P.coeff 0) h0
    simp only [npoly_coeff, coeff_zero] at this
    have hmem : E.min' hE ∈ E.filter (fun x => (x - E.min' hE).toNat = 0) := by
      rw [mem_filter]; exact ⟨E.min'_mem hE, by simp⟩
    have := card_pos.mpr ⟨_, hmem⟩
    omega
  have hUD : npoly U hU = npoly D hD := mul_right_cancel₀ hE0 hAC
  intro x hx
  have hc := congrArg (fun P => P.coeff (x - mU).toNat) hUD
  simp only [npoly_coeff] at hc
  have hpos : 0 < (U.filter (fun y => (y - mU).toNat = (x - mU).toNat)).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hpos' : 0 < (D.filter (fun y => (y - mD).toNat = (x - mU).toNat)).card := by
    have : ((U.filter (fun y => (y - mU).toNat = (x - mU).toNat)).card : ℤ) > 0 := by
      exact_mod_cast hpos
    rw [hc] at this; exact_mod_cast this
  obtain ⟨y, hy⟩ := card_pos.mp hpos'
  rw [mem_filter] at hy
  have := U.min'_le _ hx; have := D.min'_le _ hy.1
  have hyx : y = x - mU + mD := by omega
  rw [← hyx]; exact hy.1

namespace Setup

variable (W : Setup)

lemma r2_class_le_one (s t : ℝ) (m : ℤ) : r2 (W.A s) (W.B t) m ≤ 1 := by
  unfold r2 rr
  apply card_le_one.mpr
  intro x hx y hy
  rw [mem_filter, mem_product, W.mem_A, W.mem_B] at hx hy
  have := W.class_sum hx.1.1.1 hx.1.2.1 hy.1.1.1 hy.1.2.1 (by rw [hx.1.1.2, hy.1.1.2])
    (by rw [hx.1.2.2, hy.1.2.2]) (by rw [hx.2, hy.2])
  exact Prod.ext this.1 this.2

/-- The rectangle lemma: `D E = U H` is impossible for a nonempty fractional class `D`. -/
theorem rect {s e h : ℝ} (hs : s < 1) (hD : (W.A s).Nonempty) (hE : (W.B e).Nonempty)
    (hH : (W.B h).Nonempty) (heq : ∀ m, r2 (W.A s) (W.B e) m = r2 (W.A 1) (W.B h) m) :
    False := by
  have hU : (W.A 1).Nonempty := ⟨W.S.max' W.hS, W.mem_A.mpr ⟨W.S.max'_mem W.hS, W.a_max.1⟩⟩
  have hmax : W.S.max' W.hS ∈ W.A 1 := W.mem_A.mpr ⟨W.S.max'_mem W.hS, W.a_max.1⟩
  have hminU : (W.A 1).min' hU = W.S.min' W.hS := by
    apply le_antisymm
    · exact (W.A 1).min'_le _ (W.mem_A.mpr ⟨W.S.min'_mem W.hS, W.a_min.1⟩)
    · exact W.S.min'_le _ (W.mem_A.mp ((W.A 1).min'_mem hU)).1
  have key := rect_generic (W.A s) (W.A 1) (W.B e) (W.B h) hD hU hE hH heq
    (W.r2_class_le_one 1 e) (W.r2_class_le_one s h) (W.r2_class_le_one s e) _ hmax
  rw [hminU] at key
  have hmD := (W.mem_A.mp ((W.A s).min'_mem hD))
  have := W.S.min'_le _ hmD.1
  have hk := W.mem_A.mp key
  have := W.S.le_max' _ hk.1
  have hmeq : (W.A s).min' hD = W.S.min' W.hS := by omega
  rw [hmeq] at hmD
  rw [W.a_min.1] at hmD
  linarith [hmD.2]

end Setup

end LetacUnfairDice
