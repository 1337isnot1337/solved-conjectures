import Conjectures.ErdosPurdySphericalTriangles.Labels
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Triangles with two sites on latitudes about one axis

If `x` and `y` have prescribed heights about an axis, the scale of the triangle solves a cubic
equation with leading coefficient `-2kl` once `z` is known. This gives `O(n)` strict triangles for
each pair of latitudes, as in Section 8.1.
-/

namespace ErdosPurdySphericalTriangles

open Finset

/-- Three vectors perpendicular to a nonzero vector are dependent. -/
theorem det3_eq_zero_of_perp {e x y z : Site} (he : dot e e ≠ 0) (h1 : dot e x = 0)
    (h2 : dot e y = 0) (h3 : dot e z = 0) : det3 x y z = 0 := by
  have h : det3 x y z * dot e e = dot e x * dot e (cross y z) + dot e y * dot e (cross z x)
      + dot e z * dot e (cross x y) := by
    simp only [dot, det3, cross_0, cross_1, cross_2]; ring
  rw [h1, h2, h3, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right he

/-- The cubic equation for the scale `u = 1 - x·y`. The heights of `x, y, z` about the axis `e`
are `a, b, c`. -/
theorem Tri.cubic {k l : ℝ} {x y z e : Site} (h : Tri k l x y z) (he : OnSphere e) {a b c : ℝ}
    (ha : dot e x = a) (hb : dot e y = b) (hc : dot e z = c) :
    -2 * (k * l) * (1 - dot x y) ^ 3
      + (2 * (k + l + k * l) - 1 - k ^ 2 - l ^ 2 + a ^ 2 * l ^ 2 + b ^ 2 * k ^ 2 + c ^ 2
        - 2 * a * b * (k * l) - 2 * a * c * l - 2 * b * c * k) * (1 - dot x y) ^ 2
      - (2 * a ^ 2 * l + 2 * b ^ 2 * k + 2 * c ^ 2 + 2 * a * b * (1 - k - l)
        + 2 * a * c * (k - 1 - l) + 2 * b * c * (l - 1 - k)) * (1 - dot x y) = 0 := by
  have hd : det3 (x - a • e) (y - b • e) (z - c • e) = 0 := by
    apply det3_eq_zero_of_perp (e := e) (by rw [he]; exact one_ne_zero) <;>
      rw [dot_sub, dot_smul, he] <;> linarith
  have hs := det3_sq (x - a • e) (y - b • e) (z - c • e)
  have gen : ∀ (p q : Site) (s t : ℝ), dot e p = s → dot e q = t →
      dot (p - s • e) (q - t • e) = dot p q - s * t := by
    intro p q s t hp hq
    simp only [dot_sub, sub_dot, dot_smul, smul_dot, dot_comm p e, hp, hq]
    rw [he]; ring
  rw [hd, gen x x a a ha ha, gen y y b b hb hb, gen z z c c hc hc, gen x y a b ha hb,
    gen x z a c ha hc, gen y z b c hb hc, h.hx, h.hy, h.hz, h.xz, h.yz] at hs
  linear_combination -hs

/-- A cubic polynomial with nonzero leading coefficient has at most three zeros. -/
theorem cubic_zeros {α β γ δ : ℝ} (h : α ≠ 0) (U : Finset ℝ)
    (hU : ∀ u ∈ U, α * u ^ 3 + β * u ^ 2 + γ * u + δ = 0) : U.card ≤ 3 := by
  classical
  let p : Polynomial ℝ := Polynomial.C α * Polynomial.X ^ 3 + Polynomial.C β * Polynomial.X ^ 2
    + Polynomial.C γ * Polynomial.X + Polynomial.C δ
  have hd : p.natDegree = 3 := Polynomial.natDegree_cubic h
  have hp : p ≠ 0 := by intro h0; rw [h0] at hd; simp at hd
  have : U ⊆ p.roots.toFinset := by
    intro u hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    simpa [p] using hU u hu
  calc U.card ≤ p.roots.toFinset.card := card_le_card this
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ = 3 := hd

/-- At most `8n` strict triangles have `x` and `y` on two given latitudes about one axis. -/
theorem latitude_cost {k l s : ℝ} (hS : Shape k l) {e : Site} (he : OnSphere e) (a b : ℝ)
    (P : Finset Site) (T : Finset (Site × Site × Site))
    (hT : ∀ x y z, (x, y, z) ∈ T → x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ Strict k l s x y z ∧
      dot e x = a ∧ dot e y = b) : T.card ≤ 8 * P.card := by
  classical
  let g : Site → ℕ := fun z => (T.filter fun t => t.2.2 = z).card
  have hsum : T.card = ∑ z ∈ P, g z := card_eq_sum_card_fiberwise fun t ht => by
    obtain ⟨x, y, z⟩ := t; exact (hT x y z ht).2.2.1
  have hpol : ∀ z, g z ≤ P.card := by
    intro z
    refine card_le_card_of_injOn (fun t => t.2.1) ?_ ?_
    · rintro ⟨x, y, w⟩ h; exact (hT _ _ _ (mem_filter.mp h).1).2.1
    · rintro ⟨x, y, w⟩ h ⟨x', y', w'⟩ h' hy
      obtain ⟨h, hz⟩ := mem_filter.mp h
      obtain ⟨h', hz'⟩ := mem_filter.mp h'
      have e1 := (hT _ _ _ h).2.2.2.1
      have e2 := (hT _ _ _ h').2.2.2.1
      dsimp only at hy hz hz'
      subst hy; subst hz; subst hz'
      rw [e1.unique_x hS.l_pos e2]
  have hgen : ∀ z ∈ P, OnSphere z → dot e z ≠ 1 → dot e z ≠ -1 → g z ≤ 6 := by
    intro z _ hz h1 h2
    have hG := gram_ne he hz h1 h2
    set X := (T.filter fun t => t.2.2 = z) with hX
    have hXm : ∀ t ∈ X, Strict k l s t.1 t.2.1 z ∧ dot e t.1 = a ∧ dot e t.2.1 = b := by
      rintro ⟨x, y, w⟩ ht
      obtain ⟨ht1, hw⟩ := mem_filter.mp ht
      change w = z at hw
      subst hw
      exact (hT _ _ _ ht1).2.2.2
    have h3 : (X.image fun t => 1 - dot t.1 t.2.1).card ≤ 3 := by
      refine cubic_zeros (α := -2 * (k * l)) (β := ?_) (γ := ?_) (δ := 0) ?_ _ ?_
      · exact 2 * (k + l + k * l) - 1 - k ^ 2 - l ^ 2 + a ^ 2 * l ^ 2 + b ^ 2 * k ^ 2
          + (dot e z) ^ 2 - 2 * a * b * (k * l) - 2 * a * (dot e z) * l - 2 * b * (dot e z) * k
      · exact -(2 * a ^ 2 * l + 2 * b ^ 2 * k + 2 * (dot e z) ^ 2 + 2 * a * b * (1 - k - l)
          + 2 * a * (dot e z) * (k - 1 - l) + 2 * b * (dot e z) * (l - 1 - k))
      · have := mul_pos hS.k_pos hS.l_pos; intro h; linarith
      · intro u hu
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
        obtain ⟨q1, q2, q3⟩ := hXm t ht
        have := q1.1.cubic he q2 q3 rfl
        linarith
    have h4 := card_le_mul_card_image X (f := fun t => 1 - dot t.1 t.2.1) 2 (by
      intro u _
      rw [← card_image_of_injOn (f := fun t : Site × Site × Site => t.1)]
      · refine card_two_planes hG a (1 - k * u) _ ?_
        intro x hx
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
        obtain ⟨ht, hu⟩ := mem_filter.mp ht
        obtain ⟨q1, q2, q3⟩ := hXm t ht
        exact ⟨q1.1.hx, q2, by rw [dot_comm, q1.1.xz, hu]⟩
      · rintro ⟨x, y, w⟩ h ⟨x', y', w'⟩ h' hx
        obtain ⟨h, -⟩ := mem_filter.mp h
        obtain ⟨h', -⟩ := mem_filter.mp h'
        have e1 := (hXm _ h).1
        have e2 := (hXm _ h').1
        have w1 := (mem_filter.mp h).2
        have w2 := (mem_filter.mp h').2
        dsimp only at hx e1 e2 w1 w2
        subst hx; subst w1; subst w2
        rw [e1.unique_y hS.k_pos e2])
    change X.card ≤ 6
    omega
  set Q := P.filter fun z => OnSphere z ∧ (dot e z = 1 ∨ dot e z = -1) with hQ
  have hQc : Q.card ≤ 2 := by
    have : Q ⊆ {e, -e} := by
      intro z hz
      obtain ⟨-, hz, h⟩ := mem_filter.mp hz
      rw [mem_insert, mem_singleton]
      rcases h with h | h
      · left
        by_contra hne
        exact (dot_lt_one he hz (Ne.symm hne)).ne h
      · right
        have : dot (e + z) (e + z) = 0 := by
          rw [dot_add, add_dot, add_dot, he, hz, dot_comm z e, h]; norm_num
        exact (neg_eq_of_add_eq_zero_right (dot_self_eq_zero this)).symm
    exact (card_le_card this).trans card_le_two
  have hle : ∀ z ∈ P, g z ≤ 6 + if z ∈ Q then P.card else 0 := by
    intro z hz
    by_cases h : z ∈ Q
    · rw [ite_eq_left h]; exact (hpol z).trans (Nat.le_add_left _ _)
    · rw [ite_eq_right h, add_zero]
      by_cases hg : g z = 0
      · rw [hg]; norm_num
      obtain ⟨⟨x, y, w⟩, ht⟩ := card_pos.mp (Nat.pos_of_ne_zero hg)
      obtain ⟨ht1, hw⟩ := mem_filter.mp ht
      change w = z at hw
      subst hw
      have hzs := (hT _ _ _ ht1).2.2.2.1.1.hz
      have hn : ¬ (dot e w = 1 ∨ dot e w = -1) := fun h' => h (mem_filter.mpr ⟨hz, hzs, h'⟩)
      push Not at hn
      exact hgen w hz hzs hn.1 hn.2
  rw [hsum]
  refine (sum_le_sum hle).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
  have : (P.filter fun z => z ∈ Q).card ≤ 2 :=
    (card_le_card fun z hz => (mem_filter.mp hz).2).trans hQc
  nlinarith [Nat.mul_le_mul_right P.card this]

end ErdosPurdySphericalTriangles
