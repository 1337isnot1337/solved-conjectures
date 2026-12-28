import Conjectures.ErdosPurdyIsoscelesTriangles.CircleCenter
import Conjectures.ErdosPurdyIsoscelesTriangles.Replace

/-!
# Extremal circular sets

Regular polygons, regular polygons with a vertex deleted, and regular polygons with the antipode
of a vertex added.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The number of points of `X` whose antipode lies in `X`. -/
noncomputable def ap (X : Finset Circle) : ℕ := #{x ∈ X | -x ∈ X}

lemma neg_one_ne_one : (-1 : Circle) ≠ 1 := neg_ne 1

lemma neg_one_pow_odd {n : ℕ} (hn : Odd n) : (-1 : Circle) ^ n = -1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_succ, pow_mul, neg_one_sq_circle, one_pow, one_mul]

lemma neg_pow_odd {n : ℕ} (hn : Odd n) (x : Circle) : (-x) ^ n = -x ^ n := by
  rw [circle_neg, mul_pow, neg_one_pow_odd hn, ← circle_neg]

lemma gon_sq {n : ℕ} (hn : Odd n) {x y : Circle} (hx : x ∈ gon n) (hy : y ∈ gon n) (h : y ≠ x) :
    y ^ 2 ≠ x ^ 2 := by
  intro h2
  have h0 : n ≠ 0 := by rintro rfl; simp at hn
  rcases sq_eq_sq_circle.1 h2 with h3 | h3
  · exact h h3
  · rw [mem_gon h0] at hx hy
    rw [h3, neg_pow_odd hn, hx] at hy
    exact neg_one_ne_one hy

lemma gon_mul {n : ℕ} (hn : n ≠ 0) {x y : Circle} (hx : x ∈ gon n) (hy : y ∈ gon n) :
    x * y ∈ gon n := by
  rw [mem_gon hn] at *; rw [mul_pow, hx, hy, one_mul]

lemma gon_inv {n : ℕ} (hn : n ≠ 0) {x : Circle} (hx : x ∈ gon n) : x⁻¹ ∈ gon n := by
  rw [mem_gon hn] at *; rw [inv_pow, hx, inv_one]

lemma gon_refl {n : ℕ} (hn : n ≠ 0) {x y : Circle} (hx : x ∈ gon n) (hy : y ∈ gon n) :
    x ^ 2 * y⁻¹ ∈ gon n := by
  rw [sq]; exact gon_mul hn (gon_mul hn hx hx) (gon_inv hn hy)

/-- Without elements of order three there are no equilateral triangles. -/
lemma EE_zero {X : Finset Circle} {n : ℕ} (h3 : ¬ 3 ∣ n)
    (h : ∀ x ∈ X, ∀ y ∈ X, x ^ 3 = y ^ 3 → x ^ n = y ^ n) : EE X = 0 := by
  rw [EE, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨x, y⟩ hxy ⟨hne, h1, _⟩
  obtain ⟨hx, hy⟩ := mem_product.1 hxy
  dsimp only at hx hy hne h1
  have h2 := h x hx y hy h1
  have e1 : (x * y⁻¹) ^ 3 = 1 := by rw [mul_pow, inv_pow, h1, mul_inv_cancel]
  have e2 : (x * y⁻¹) ^ n = 1 := by rw [mul_pow, inv_pow, h2, mul_inv_cancel]
  have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one e1) (orderOf_dvd_of_pow_eq_one e2)
  rw [(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3, Nat.dvd_one, orderOf_eq_one_iff] at h4
  exact hne (mul_inv_eq_one.1 h4)

lemma EE_le (X : Finset Circle) : EE X ≤ 2 * #X := by
  have key : ∀ x ∈ X, #{y ∈ X | x ≠ y ∧ x ^ 3 = y ^ 3 ∧ x ^ 2 * y⁻¹ ∈ X} ≤ 2 := by
    intro x _
    -- the solutions of `y ^ 3 = x ^ 3` other than `x`
    have h3 := card_gon (n := 3) (by norm_num)
    have h1 : #((gon 3).erase 1) = 2 := by
      rw [card_erase_of_mem ((mem_gon (by norm_num)).2 (one_pow 3)), h3]
    rw [← h1]
    refine card_le_card_of_injOn (fun y => y * x⁻¹) (fun y hy => ?_) fun a _ b _ h =>
      mul_right_cancel h
    obtain ⟨_, h4, h5, _⟩ := mem_filter.1 (mem_coe.1 hy)
    refine mem_coe.2 (mem_erase.2 ⟨fun h => h4 (mul_inv_eq_one.1 h).symm, ?_⟩)
    rw [mem_gon (by norm_num), mul_pow, inv_pow, ← h5, mul_inv_cancel]
  convert card_filter_prod_le X X (fun x y => x ≠ y ∧ x ^ 3 = y ^ 3 ∧ x ^ 2 * y⁻¹ ∈ X)
    (k := 2) (fun x hx => by convert key x hx) using 2
  rw [EE]; congr

lemma sum_rr_ge {X : Finset Circle} {k : ℕ} (h : ∀ x ∈ X, k ≤ rr X x) :
    #X * k ≤ ∑ x ∈ X, rr X x := by
  rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ h

/-- Sets attaining the circle bound; the antipodal pairs cost at most one, and only for
`c ≡ 2 mod 6`. -/
theorem exists_circular (c : ℕ) : ∃ X : Finset Circle, #X = c ∧
    6 * T c ≤ 3 * ((∑ x ∈ X, rr X x : ℕ) : ℤ) - 2 * (EE X : ℤ) ∧
    (ap X : ℤ) ≤ if c % 6 = 2 then 2 else 0 := by
  rcases Nat.even_or_odd c with hev | hodd
  · have hT : 6 * T c = 3 * ((c * (c - 2) : ℕ) : ℤ) := by
      obtain ⟨k, hk⟩ := hev
      unfold T
      rw [ite_eq_right (by omega)]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; subst hk; norm_num
      · have e1 : ((c : ℤ) - 1) / 2 = k - 1 := by rw [hk]; push_cast; omega
        have e2 : c - 2 = 2 * (k - 1) := by omega
        rw [e1, e2, hk]
        push_cast [Nat.cast_sub h0]; ring
    by_cases h2 : c % 6 = 2
    · -- a regular polygon and the antipode of a vertex
      obtain ⟨n, hn⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
      have hno : Odd n := Nat.odd_iff.2 (by omega)
      have hn0 : n ≠ 0 := by rintro rfl; simp at hno
      have hneg : ∀ x ∈ gon n, -x ∉ gon n := by
        intro x hx h
        rw [mem_gon hn0] at hx h
        rw [neg_pow_odd hno, hx] at h
        exact neg_one_ne_one h
      have h1 : (1 : Circle) ∈ gon n := (mem_gon hn0).2 (one_pow n)
      have hm1 : (-1 : Circle) ∉ gon n := hneg 1 h1
      refine ⟨insert (-1) (gon n), ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hm1, card_gon hn0, hn]
      · have hE : EE (insert (-1) (gon n)) = 0 := by
          refine EE_zero (n := n) (by omega) fun x hx y hy hxy => ?_
          have hp : ∀ z ∈ insert (-1) (gon n), (z = -1 ∧ z ^ n = -1) ∨ z ^ n = 1 := by
            intro z hz
            rcases mem_insert.1 hz with rfl | hz
            · exact Or.inl ⟨rfl, neg_one_pow_odd hno⟩
            · exact Or.inr ((mem_gon hn0).1 hz)
          have key : ∀ z : Circle, z ^ n = 1 → (-1 : Circle) ^ 3 = z ^ 3 → False := by
            intro z hz h
            have h4 : ((-1 : Circle) ^ 3) ^ n = (z ^ 3) ^ n := by rw [h]
            rw [neg_one_pow_odd (by decide), neg_one_pow_odd hno, ← pow_mul, mul_comm, pow_mul,
              hz, one_pow] at h4
            exact neg_one_ne_one h4
          rcases hp x hx with ⟨rfl, h4⟩ | h4 <;> rcases hp y hy with ⟨rfl, h5⟩ | h5
          · rfl
          · exact (key y h5 hxy).elim
          · exact (key x h4 hxy.symm).elim
          · rw [h4, h5]
        have hr : ∀ x ∈ insert (-1) (gon n), c - 2 ≤ rr (insert (-1) (gon n)) x := by
          intro x hx
          have hcard : ∀ z ∈ gon n, #((gon n).erase z) = c - 2 := fun z hz => by
            rw [card_erase_of_mem hz, card_gon hn0]; omega
          rcases mem_insert.1 hx with rfl | hx
          · rw [← hcard 1 h1]
            refine card_le_card fun y hy => ?_
            obtain ⟨h4, h5⟩ := mem_erase.1 hy
            refine mem_filter.2 ⟨mem_insert_of_mem h5, ?_, ?_⟩
            · rw [neg_one_sq_circle, one_mul]; exact mem_insert_of_mem (gon_inv hn0 h5)
            · have := gon_sq hno h1 h5 h4
              rwa [neg_one_sq_circle, ← one_pow (M := Circle) 2]
          · rw [← hcard x hx]
            refine card_le_card fun y hy => ?_
            obtain ⟨h4, h5⟩ := mem_erase.1 hy
            exact mem_filter.2 ⟨mem_insert_of_mem h5, mem_insert_of_mem (gon_refl hn0 hx h5),
              gon_sq hno hx h5 h4⟩
        have h4 := sum_rr_ge hr
        rw [card_insert_of_notMem hm1, card_gon hn0, ← hn] at h4
        have h5 : ((c * (c - 2) : ℕ) : ℤ) ≤ _ := Nat.cast_le.2 h4
        rw [hT, hE]; push_cast at h5 ⊢; linarith
      · rw [ite_eq_left h2]
        have : ap (insert (-1) (gon n)) ≤ #({1, -1} : Finset Circle) := by
          refine card_le_card fun x hx => ?_
          obtain ⟨h4, h5⟩ := mem_filter.1 hx
          rcases mem_insert.1 h4 with rfl | h4
          · simp
          · rcases mem_insert.1 h5 with h5 | h5
            · have : x = 1 := neg_injective h5
              simp [this]
            · exact absurd h5 (hneg x h4)
        have h4 := this.trans card_le_two
        exact_mod_cast h4
    · -- a regular polygon without a vertex
      set n := c + 1 with hn
      have hno : Odd n := Nat.odd_iff.2 (by have := Nat.even_iff.1 hev; omega)
      have hn0 : n ≠ 0 := by omega
      have h1 : (1 : Circle) ∈ gon n := (mem_gon hn0).2 (one_pow n)
      have hcard : #((gon n).erase 1) = c := by rw [card_erase_of_mem h1, card_gon hn0]; omega
      refine ⟨(gon n).erase 1, hcard, ?_, ?_⟩
      · have hE : EE ((gon n).erase 1) = 0 := by
          have := Nat.even_iff.1 hev
          refine EE_zero (n := n) (by omega) fun x hx y hy _ => ?_
          rw [(mem_gon hn0).1 (mem_of_mem_erase hx), (mem_gon hn0).1 (mem_of_mem_erase hy)]
        have hr : ∀ x ∈ (gon n).erase 1, c - 2 ≤ rr ((gon n).erase 1) x := by
          intro x hx
          obtain ⟨hx1, hx⟩ := mem_erase.1 hx
          have h4 : #((gon n) \ {1, x, x ^ 2}) ≤ rr ((gon n).erase 1) x := by
            refine card_le_card fun y hy => ?_
            obtain ⟨h5, h6⟩ := mem_sdiff.1 hy
            simp only [mem_insert, mem_singleton, not_or] at h6
            refine mem_filter.2 ⟨mem_erase.2 ⟨h6.1, h5⟩, mem_erase.2 ⟨fun h => h6.2.2 ?_,
              gon_refl hn0 hx h5⟩, gon_sq hno hx h5 h6.2.1⟩
            exact (mul_inv_eq_one.1 h).symm
          have h5 := le_card_sdiff ({1, x, x ^ 2} : Finset Circle) (gon n)
          have h6 : #({1, x, x ^ 2} : Finset Circle) ≤ 3 := card_le_three
          rw [card_gon hn0] at h5
          omega
        have h4 := sum_rr_ge hr
        rw [hcard] at h4
        have h5 : ((c * (c - 2) : ℕ) : ℤ) ≤ _ := Nat.cast_le.2 h4
        rw [hT, hE]; push_cast at h5 ⊢; linarith
      · rw [ite_eq_right h2]
        have : ap ((gon n).erase 1) = 0 := by
          rw [ap, card_eq_zero, filter_eq_empty_iff]
          intro x hx h
          have h4 := (mem_gon hn0).1 (mem_of_mem_erase hx)
          have h5 := (mem_gon hn0).1 (mem_of_mem_erase h)
          rw [neg_pow_odd hno, h4] at h5
          exact neg_one_ne_one h5
        rw [this]; simp
  · -- a regular polygon
    have hn0 : c ≠ 0 := by rintro rfl; simp at hodd
    have ho := Nat.odd_iff.1 hodd
    refine ⟨gon c, card_gon hn0, ?_, ?_⟩
    · have hr : ∀ x ∈ gon c, c - 1 ≤ rr (gon c) x := by
        intro x hx
        have h1 : #((gon c).erase x) = c - 1 := by rw [card_erase_of_mem hx, card_gon hn0]
        rw [← h1]
        refine card_le_card fun y hy => ?_
        obtain ⟨h4, h5⟩ := mem_erase.1 hy
        exact mem_filter.2 ⟨h5, gon_refl hn0 hx h5, gon_sq hodd hx h5 h4⟩
      have h4 := sum_rr_ge hr
      rw [card_gon hn0] at h4
      have h5 : ((c * (c - 1) : ℕ) : ℤ) ≤ _ := Nat.cast_le.2 h4
      obtain ⟨k, hk⟩ : ∃ k, c = 2 * k + 1 := hodd
      have e0 : c - 1 = 2 * k := by omega
      have e1 : ((c : ℤ) - 1) / 2 = k := by rw [hk]; push_cast; omega
      rw [e0] at h5
      push_cast at h5 ⊢
      unfold T
      rw [e1]
      split_ifs with h6
      · have h7 : (EE (gon c) : ℤ) ≤ 2 * c := by
          have := EE_le (gon c); rw [card_gon hn0] at this; exact_mod_cast this
        obtain ⟨j, hj⟩ : ∃ j, c = 3 * j := ⟨c / 3, by omega⟩
        have e2 : 2 * (c : ℤ) / 3 = 2 * j := by rw [hj]; push_cast; omega
        have e3 : (c : ℤ) = 3 * j := by exact_mod_cast hj
        rw [e2]
        linarith
      · have hE : EE (gon c) = 0 := by
          refine EE_zero (n := c) (by omega) fun x hx y hy _ => ?_
          rw [(mem_gon hn0).1 hx, (mem_gon hn0).1 hy]
        rw [hE]; push_cast; linarith
    · rw [ite_eq_right (by omega)]
      have : ap (gon c) = 0 := by
        rw [ap, card_eq_zero, filter_eq_empty_iff]
        intro x hx h
        have h4 := (mem_gon hn0).1 hx
        have h5 := (mem_gon hn0).1 h
        rw [neg_pow_odd hodd, h4] at h5
        exact neg_one_ne_one h5
      rw [this]; simp

end ErdosPurdyIsoscelesTriangles
