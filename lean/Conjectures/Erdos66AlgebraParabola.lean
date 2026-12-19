module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraParabola.lean
-- Import paths adapted for the shared package.

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
Section 4.1. Ordered pairs on two complete parabolas with a common
sum of slope parameters. The origin is still allowed in this file.
-/

@[expose] public section

open Finset

namespace Erdos66

variable {F : Type*} [Field F] {u v H a b : F}

/-- Completing the square is reversible, including the double-root case. -/
theorem parabola_discriminant (hu : u ≠ 0) (hv : v ≠ 0) (hH : H ≠ 0)
    (hs : u + v = H) (a b x : F) :
    x ^ 2 / u + (a - x) ^ 2 / v = b ↔
      (H * x / u - a) ^ 2 = (v / u) * (H * b - a ^ 2) := by
  have he : (H * x / u - a) ^ 2 - (v / u) * (H * b - a ^ 2) =
      H * v / u * (x ^ 2 / u + (a - x) ^ 2 / v - b) := by
    subst H
    field_simp
    ring
  rw [← sub_eq_zero (a := (H * x / u - a) ^ 2), he,
    mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero hH hv) hu), sub_eq_zero]

theorem parabola_normalized_square (hu : u ≠ 0) (hv : v ≠ 0) (hH : H ≠ 0)
    (hs : u + v = H) (a b x : F) :
    x ^ 2 / u + (a - x) ^ 2 / v = b ↔
      (x / u - a / H) ^ 2 = (v / u) * (H * b - a ^ 2) / H ^ 2 := by
  have he : x / u - a / H = (H * x / u - a) / H := by field_simp
  rw [he, div_pow, div_left_inj' (pow_ne_zero 2 hH)]
  exact parabola_discriminant hu hv hH hs a b x

theorem parabola_pair_symmetric (hu : u ≠ 0) (hv : v ≠ 0) (hH : H ≠ 0)
    (hs : u + v = H) {x y : F} (hxy : x ≠ y)
    (hx : x ^ 2 / u + (a - x) ^ 2 / v = b)
    (hy : y ^ 2 / u + (a - y) ^ 2 / v = b) :
    y / u - a / H = -(x / u - a / H) ∧ x / u - a / H ≠ 0 := by
  have he := ((parabola_normalized_square hu hv hH hs a b y).mp hy).trans
    ((parabola_normalized_square hu hv hH hs a b x).mp hx).symm
  have hne : y / u - a / H ≠ x / u - a / H :=
    fun h ↦ hxy ((div_left_inj' hu).mp (sub_left_inj.mp h)).symm
  have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne
  refine ⟨hneg, fun h ↦ hne ?_⟩
  rw [hneg, h, neg_zero]

section Counting

variable [DecidableEq F] [Fintype F]

theorem quadratic_char_div (v : F) (hu : u ≠ 0) :
    quadraticChar F (v / u) = quadraticChar F u * quadraticChar F v := by
  have h := quadraticChar_sq_one hu
  calc
    _ = quadraticChar F u ^ 2 * quadraticChar F (v / u) := by rw [h, one_mul]
    _ = _ := by rw [pow_two, mul_assoc, ← map_mul, mul_div_cancel₀ _ hu]

/-- The cardinality is that of first abscissae. The other abscissa is uniquely a-x. -/
theorem parabola_card (hF : ringChar F ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hH : H ≠ 0) (hs : u + v = H) (a b : F) :
    ((univ.filter fun x : F ↦ x ^ 2 / u + (a - x) ^ 2 / v = b).card : ℤ) =
      1 + quadraticChar F u * quadraticChar F v * quadraticChar F (H * b - a ^ 2) := by
  let D := (v / u) * (H * b - a ^ 2)
  let f := fun x : F ↦ H * x / u - a
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ ?_, fun z ↦ ⟨(z + a) * u / H, ?_⟩⟩
    · exact mul_left_cancel₀ hH ((div_left_inj' hu).mp (sub_left_inj.mp h))
    · unfold f
      field_simp
      ring
  have hc : (univ.filter fun x : F ↦ x ^ 2 / u + (a - x) ^ 2 / v = b).card =
      {x : F | x ^ 2 = D}.toFinset.card := by
    apply card_bijective f hf
    intro x
    simpa only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq] using
      parabola_discriminant hu hv hH hs a b x
  rw [hc, quadraticChar_card_sqrts hF, add_comm]
  unfold D
  rw [map_mul, quadratic_char_div _ hu]

theorem parabola_fixed_sum {ι : Type*} (hF : ringChar F ≠ 2)
    (s : Finset ι) (u v : ι → F) (hH : H ≠ 0)
    (h : ∀ i ∈ s, u i ≠ 0 ∧ v i ≠ 0 ∧ u i + v i = H) (a b : F) :
    (∑ i ∈ s, ((univ.filter fun x : F ↦
      x ^ 2 / u i + (a - x) ^ 2 / v i = b).card : ℤ)) =
      (s.card : ℤ) + (∑ i ∈ s, quadraticChar F (u i) * quadraticChar F (v i)) *
        quadraticChar F (H * b - a ^ 2) := by
  calc
    _ = ∑ i ∈ s, (1 + quadraticChar F (u i) * quadraticChar F (v i) *
        quadraticChar F (H * b - a ^ 2)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hu, hv, hs⟩ := h i hi
      exact parabola_card hF hu hv hH hs _ _
    _ = _ := by rw [sum_add_distrib, ← sum_mul]; simp

/-- Distinct first abscissae on fixed slopes cannot have multiplicity above two. -/
theorem parabola_card_le_two (hF : ringChar F ≠ 2) (hu : u ≠ 0) (hv : v ≠ 0)
    (hH : H ≠ 0) (hs : u + v = H) (a b : F) :
    (univ.filter fun x : F ↦ x ^ 2 / u + (a - x) ^ 2 / v = b).card ≤ 2 := by
  have he := parabola_card hF hu hv hH hs a b
  rw [← quadratic_char_div _ hu, ← map_mul] at he
  by_cases h : v / u * (H * b - a ^ 2) = 0
  · rw [h, quadraticChar_zero] at he
    omega
  rcases quadraticChar_dichotomy h with hχ | hχ <;> omega

end Counting

/-- Given a sign class and a square-root list, every pair of distinct roots
with matching first labels produces a collision in one common symmetric test.
No independence of the labels or of different slope pairs enters. -/
theorem parabola_group_collisions {ι Color : Type*} {k : ℕ} (hk : 0 < k)
    (C : F → Color) (u v r : ι → F) (ρ a b : F) (s : Finset ι) (hH : H ≠ 0)
    (h : ∀ i ∈ s, u i ≠ 0 ∧ v i ≠ 0 ∧ u i + v i = H ∧ r i ≠ 0 ∧ v i / u i = r i ^ 2 * ρ)
    (hsep : ∀ t z : F, z ≠ 0 → ∀ w ⊆ s,
      (∀ i ∈ w, C (t + r i * z) = C (t - r i * z)) → w.card < k)
    (w : Finset ι) (hw : w ⊆ s)
    (hits : ∀ i ∈ w, ∃ x y : F, x ≠ y ∧
      x ^ 2 / u i + (a - x) ^ 2 / v i = b ∧ y ^ 2 / u i + (a - y) ^ 2 / v i = b ∧
      C (x / u i) = C (y / u i)) :
    w.card < k := by
  rcases w.eq_empty_or_nonempty with hem | ⟨i, hi⟩
  · rw [hem, card_empty]
    exact hk
  obtain ⟨x, y, hxy, hx, hy, _⟩ := hits i hi
  obtain ⟨hu, hv, hs, hr, hρ⟩ := h i (hw hi)
  let z := (x / u i - a / H) / r i
  have hz : z ≠ 0 := div_ne_zero (parabola_pair_symmetric hu hv hH hs hxy hx hy).2 hr
  have hz2 : z ^ 2 = ρ * (H * b - a ^ 2) / H ^ 2 := by
    unfold z
    rw [div_pow, (parabola_normalized_square hu hv hH hs a b x).mp hx, hρ]
    field_simp
  apply hsep (a / H) z hz w hw
  intro j hj
  obtain ⟨x', y', hxy', hx', hy', hc⟩ := hits j hj
  obtain ⟨hu', hv', hs', _, hρ'⟩ := h j (hw hj)
  have hneg := (parabola_pair_symmetric hu' hv' hH hs' hxy' hx' hy').1
  have hsq : (x' / u j - a / H) ^ 2 = (r j * z) ^ 2 := by
    rw [(parabola_normalized_square hu' hv' hH hs' a b x').mp hx', hρ', mul_pow, hz2]
    ring
  have hyx : y' / u j = a / H - (x' / u j - a / H) := by
    rw [eq_sub_iff_add_eq]
    rw [sub_eq_iff_eq_add.mp hneg]
    ring
  rw [hyx] at hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · rw [he, sub_eq_iff_eq_add.mp he, add_comm (r j * z)] at hc
    exact hc
  · rw [he, sub_neg_eq_add, sub_eq_iff_eq_add.mp he, add_comm (-(r j * z)),
      ← sub_eq_add_neg] at hc
    exact hc.symm

end Erdos66
