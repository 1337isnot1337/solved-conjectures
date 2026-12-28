import Conjectures.ErdosPurdyIsoscelesTriangles.Embed
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Isosceles triples on a circle

For a finite subset `X` of the unit circle, `rr X x` counts the points of `X` other than `±x`
whose reflection in the diameter through `x` lies in `X`, and `EE X` counts ordered pairs of
vertices of equilateral triangles.  Six times the number of isosceles triples is `3 Σ rr - 2 EE`.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- Points of `X` other than `± x` whose reflection through `x` lies in `X`. -/
noncomputable def rr (X : Finset Circle) (x : Circle) : ℕ :=
  #{y ∈ X | x ^ 2 * y⁻¹ ∈ X ∧ y ^ 2 ≠ x ^ 2}

/-- Ordered pairs of distinct vertices of equilateral triangles in `X`. -/
noncomputable def EE (X : Finset Circle) : ℕ :=
  #{t ∈ X ×ˢ X | t.1 ≠ t.2 ∧ t.1 ^ 3 = t.2 ^ 3 ∧ t.1 ^ 2 * t.2⁻¹ ∈ X}

lemma neg_one_sq_circle : (-1 : Circle) ^ 2 = 1 := Circle.coe_injective (by simp)

lemma circle_neg (x : Circle) : -x = -1 * x := Circle.coe_injective (by simp)

lemma neg_ne (x : Circle) : -x ≠ x := Circle.neg_ne_self x

lemma sq_eq_sq_circle {x y : Circle} : y ^ 2 = x ^ 2 ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    have h1 : (y : ℂ) ^ 2 = (x : ℂ) ^ 2 := by rw [← Circle.coe_pow, h, Circle.coe_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact Or.inl (Circle.coe_injective h2)
    · exact Or.inr (Circle.coe_injective (by rw [h2, Circle.coe_neg]))
  · rintro (rfl | rfl)
    · rfl
    · exact Circle.coe_injective (by simp)

lemma rr_even (X : Finset Circle) (x : Circle) : Even (rr X x) := by
  have h : ∑ _y ∈ {y ∈ X | x ^ 2 * y⁻¹ ∈ X ∧ y ^ 2 ≠ x ^ 2}, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun y _ => x ^ 2 * y⁻¹) (fun _ _ => by decide) ?_ ?_ ?_
    · intro y hy _ h
      have h1 := (mem_filter.1 hy).2.2
      apply h1
      rw [mul_inv_eq_iff_eq_mul] at h
      rw [h, sq]
    · intro y hy
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨h2, by simpa using h1, fun h4 => h3 ?_⟩
      have h5 : (x ^ 2) ^ 2 = x ^ 2 * y ^ 2 := by
        rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul] at h4; exact h4
      rw [sq (x ^ 2)] at h5
      exact (mul_left_cancel h5).symm
    · intro y _; simp
  rw [sum_const, nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

lemma rr_subset (X : Finset Circle) (x : Circle) :
    {y ∈ X | x ^ 2 * y⁻¹ ∈ X ∧ y ^ 2 ≠ x ^ 2} ⊆ X.erase x := fun y hy =>
  mem_erase.2 ⟨by rintro rfl; exact (mem_filter.1 hy).2.2 rfl, (mem_filter.1 hy).1⟩

lemma rr_le {X : Finset Circle} {x : Circle} (hx : x ∈ X) : rr X x ≤ #X - 1 := by
  rw [← card_erase_of_mem hx]
  exact card_le_card (rr_subset X x)

lemma sum_rr_le (X : Finset Circle) : ∑ x ∈ X, rr X x ≤ #X * (2 * ((#X - 1) / 2)) := by
  rw [← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  have h1 := rr_le hx
  obtain ⟨k, hk⟩ := rr_even X x
  omega

/-- The translations preserving `X`. -/
def stb (X : Finset Circle) : Subgroup Circle where
  carrier := {t | ∀ y ∈ X, t * y ∈ X ∧ t⁻¹ * y ∈ X}
  one_mem' := fun y hy => by simp [hy]
  mul_mem' := by
    intro a b ha hb y hy
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]; exact (ha _ (hb y hy).1).1
    · rw [mul_inv, mul_assoc]
      have := (hb _ (ha y hy).2).2
      rwa [← mul_assoc, mul_comm b⁻¹, mul_assoc] at this
  inv_mem' := by
    intro a ha y hy
    rw [inv_inv]; exact (ha y hy).symm

lemma finite_of_translate {H : Subgroup Circle} {X : Finset Circle} (hX : X.Nonempty)
    (h : ∀ t ∈ H, ∀ y ∈ X, t * y ∈ X) : Finite H := by
  obtain ⟨x0, hx0⟩ := hX
  refine Finite.of_injective (β := X) (fun t => ⟨t * x0, h t t.2 x0 hx0⟩) ?_
  intro a b hab
  simp only [Subtype.mk.injEq, mul_left_inj] at hab
  exact Subtype.ext hab

lemma card_dvd_of_translate {H : Subgroup Circle} [Finite H] {X : Finset Circle}
    (h : ∀ t ∈ H, ∀ y ∈ X, t * y ∈ X) : Nat.card H ∣ #X := by
  have := Fintype.ofFinite H
  rw [card_eq_sum_card_image (fun x : Circle => (x : Circle ⧸ H)) X]
  refine dvd_sum fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
  refine dvd_of_eq ?_
  rw [Nat.card_eq_fintype_card, ← card_univ]
  refine card_bij (fun t _ => (t : Circle) * x) ?_ ?_ ?_
  · intro t _
    refine mem_filter.2 ⟨h t t.2 x hx, ?_⟩
    rw [QuotientGroup.eq]
    have : ((t : Circle) * x)⁻¹ * x = (t : Circle)⁻¹ := by rw [mul_inv, inv_mul_cancel_right]
    rw [this]; exact H.inv_mem t.2
  · intro a _ b _ hab
    exact Subtype.ext (mul_right_cancel hab)
  · intro y hy
    have h1 := (mem_filter.1 hy).2
    rw [eq_comm, QuotientGroup.eq, mul_comm] at h1
    exact ⟨⟨y * x⁻¹, h1⟩, mem_univ _, by simp⟩

lemma exists_order (H : Subgroup Circle) [Finite H] {p : ℕ} (hp : p.Prime)
    (h : p ∣ Nat.card H) : ∃ t ∈ H, t ^ p = 1 ∧ t ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' p h
  refine ⟨t, t.2, ?_, fun h1 => ?_⟩
  · have := pow_orderOf_eq_one t
    rw [ht] at this; exact_mod_cast this
  · have h2 : t = 1 := Subtype.ext h1
    rw [h2, orderOf_one] at ht
    exact hp.one_lt.ne ht

/-- Translation by an element of order three produces equilateral triangles. -/
lemma EE_ge {X Y : Finset Circle} (hYX : Y ⊆ X) {u : Circle} (h3 : u ^ 3 = 1) (h1 : u ≠ 1)
    (hu : ∀ y ∈ Y, u * y ∈ X ∧ u⁻¹ * y ∈ X) : 2 * #Y ≤ EE X := by
  have hne : u ≠ u⁻¹ := by
    intro h
    have h2 : u ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [h]; exact mul_inv_cancel u
    apply h1
    calc u = u ^ 3 * (u ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3, h2]; simp
  have hc : #(Y ×ˢ ({u, u⁻¹} : Finset Circle)) = 2 * #Y := by
    rw [card_product, card_pair hne, mul_comm]
  rw [← hc]
  refine card_le_card_of_injOn (fun t => (t.1, t.2 * t.1)) ?_ ?_
  · rintro ⟨x, v⟩ ht
    obtain ⟨hx, hv⟩ := mem_product.1 (mem_coe.1 ht)
    simp only [mem_insert, mem_singleton] at hx hv
    refine mem_coe.2 (mem_filter.2 ?_)
    dsimp only
    have key : ∀ v : Circle, v ^ 3 = 1 → v ≠ 1 → v * x ∈ X → v⁻¹ * x ∈ X →
        (x, v * x) ∈ X ×ˢ X ∧ x ≠ v * x ∧ x ^ 3 = (v * x) ^ 3 ∧ x ^ 2 * (v * x)⁻¹ ∈ X := by
      intro v hv3 hv1 a1 a2
      refine ⟨mem_product.2 ⟨hYX hx, a1⟩, fun h => hv1 ?_, ?_, ?_⟩
      · exact (mul_eq_right.1 h.symm)
      · rw [mul_pow, hv3, one_mul]
      · have : x ^ 2 * (v * x)⁻¹ = v⁻¹ * x := by
          rw [mul_inv, sq, mul_comm v⁻¹, ← mul_assoc, mul_inv_cancel_right, mul_comm]
        rw [this]; exact a2
    rcases hv with rfl | rfl
    · exact key _ h3 h1 (hu x hx).1 (hu x hx).2
    · exact key _ (by rw [inv_pow, h3, inv_one]) (inv_ne_one.2 h1) (hu x hx).2
        (by rw [inv_inv]; exact (hu x hx).1)
  · rintro ⟨x, v⟩ - ⟨x', v'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, mul_right_cancel h⟩

/-- If `rr X x` is maximal, all reflections through `x` stay in `X`. -/
lemma full_reflection {X : Finset Circle} {x : Circle} (hx : x ∈ X) (h : rr X x = #X - 1) :
    ∀ y ∈ X, x ^ 2 * y⁻¹ ∈ X ∧ (y ≠ x → y ^ 2 ≠ x ^ 2) := by
  have h1 := eq_of_subset_of_card_le (rr_subset X x) (by
    rw [card_erase_of_mem hx]; exact h.ge)
  intro y hy
  by_cases hyx : y = x
  · subst hyx
    refine ⟨by rw [sq, mul_inv_cancel_right]; exact hy, fun h => absurd rfl h⟩
  · have : y ∈ X.erase x := mem_erase.2 ⟨hyx, hy⟩
    rw [← h1] at this
    exact ⟨(mem_filter.1 this).2.1, fun _ => (mem_filter.1 this).2.2⟩

theorem circle_case_three {X : Finset Circle} (h6 : #X % 6 = 3) :
    3 * ∑ x ∈ X, rr X x + 4 * #X ≤ 3 * (#X * (#X - 1)) + 2 * EE X := by
  by_contra hcon
  push Not at hcon
  set c := #X with hc
  have hsum := sum_rr_le X
  have e0 : 2 * ((c - 1) / 2) = c - 1 := by omega
  rw [← hc, e0] at hsum
  set Z := {x ∈ X | rr X x = c - 1} with hZ
  have h1 : ∑ x ∈ X, rr X x ≤ c * (c - 3) + 2 * #Z := by
    calc ∑ x ∈ X, rr X x ≤ ∑ x ∈ X, ((c - 3) + if rr X x = c - 1 then 2 else 0) := by
          refine sum_le_sum fun x hx => ?_
          have h1 := rr_le hx
          obtain ⟨k, hk⟩ := rr_even X x
          split_ifs <;> omega
      _ = _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
          ring
  have hZc : c < 3 * #Z := by
    obtain ⟨d, hd⟩ : ∃ d, c = d + 3 := ⟨c - 3, by omega⟩
    have e1 : c - 3 = d := by omega
    have e2 : c - 1 = d + 2 := by omega
    rw [e1] at h1
    rw [e2] at hcon
    have e3 : c * (d + 2) = c * d + 2 * c := by ring
    omega
  have hZne : Z.Nonempty := card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hZne
  have hfull : ∀ x ∈ Z, x ∈ X ∧ ∀ y ∈ X, x ^ 2 * y⁻¹ ∈ X ∧ (y ≠ x → y ^ 2 ≠ x ^ 2) := by
    intro x hx
    obtain ⟨h2, h3⟩ := mem_filter.1 hx
    exact ⟨h2, full_reflection h2 h3⟩
  obtain ⟨hx0X, hx0f⟩ := hfull x0 hx0
  have hstb : ∀ t ∈ stb X, ∀ y ∈ X, t * y ∈ X := fun t ht y hy => (ht y hy).1
  have := finite_of_translate ⟨x0, hx0X⟩ hstb
  have hle : #Z ≤ Nat.card (stb X) := by
    have := Fintype.ofFinite (stb X)
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun x : Z => (⟨x.1 ^ 2 * (x0 ^ 2)⁻¹, ?_⟩ : stb X)) ?_
    · intro y hy
      obtain ⟨hxX, hxf⟩ := hfull x.1 x.2
      constructor
      · have := (hxf _ (hx0f y hy).1).1
        rwa [mul_inv, inv_inv, ← mul_assoc] at this
      · have := (hx0f _ (hxf y hy).1).1
        rwa [mul_inv, inv_inv, ← mul_assoc, mul_comm (x0 ^ 2), ← inv_inv (x0 ^ 2),
          ← mul_inv] at this
    · intro a b hab
      replace hab := mul_right_cancel (congrArg Subtype.val hab)
      by_contra hne
      exact ((hfull b.1 b.2).2 a.1 (hfull a.1 a.2).1).2 (fun h => hne (Subtype.ext h)) hab
  obtain ⟨k, hk⟩ := card_dvd_of_translate hstb
  have hk1 : k = 1 := by
    rw [← hc] at hk
    have h2 : k < 3 := by
      by_contra hk3
      push Not at hk3
      have := Nat.mul_le_mul_left (Nat.card (stb X)) hk3
      omega
    interval_cases k
    · omega
    · rfl
    · omega
  rw [hk1, mul_one, ← hc] at hk
  obtain ⟨u, huH, hu3, hu1⟩ := exists_order (stb X) Nat.prime_three (by rw [← hk]; omega)
  have hE := EE_ge (Y := X) Subset.rfl hu3 hu1 fun y hy => huH y hy
  rw [← hc] at hE
  omega

/-- The circle lemma, in terms of ordered triples. -/
theorem circle_upper (X : Finset Circle) :
    3 * ((∑ x ∈ X, rr X x : ℕ) : ℤ) - 2 * (EE X : ℤ) ≤ 6 * T #X := by
  unfold T
  split_ifs with h6
  · have h1 := circle_case_three h6
    obtain ⟨k, hk⟩ : ∃ k, #X = 6 * k + 3 := ⟨#X / 6, by omega⟩
    rw [hk] at h1 ⊢
    have e1 : (((6 * k + 3 : ℕ) : ℤ) - 1) / 2 = 3 * k + 1 := by push_cast; omega
    have e2 : 2 * ((6 * k + 3 : ℕ) : ℤ) / 3 = 4 * k + 2 := by push_cast; omega
    have e3 : 6 * k + 3 - 1 = 6 * k + 2 := by omega
    rw [e1, e2]
    rw [e3] at h1
    zify at h1
    push_cast at h1 ⊢
    nlinarith
  · have h1 := sum_rr_le X
    have e1 : ((#X * (2 * ((#X - 1) / 2)) : ℕ) : ℤ) = 2 * ((#X : ℤ) * (((#X : ℤ) - 1) / 2)) := by
      rcases Nat.eq_zero_or_pos #X with h0 | h0
      · rw [h0]; simp
      · obtain ⟨n, hn⟩ : ∃ n, #X = n + 1 := ⟨#X - 1, by omega⟩
        rw [hn]; push_cast; simp; ring
    have h2 : ((∑ x ∈ X, rr X x : ℕ) : ℤ) ≤ _ := Nat.cast_le.2 h1
    rw [e1] at h2
    have : (0 : ℤ) ≤ EE X := Nat.cast_nonneg _
    linarith

end ErdosPurdyIsoscelesTriangles
